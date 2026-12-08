#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Mükellef Takip
==============
Muhasebe ofisleri için basit ve şık mükellef takip programı.

* Mükellef bilgileri (TC / VKN, iletişim, mükellefiyet açık-kapalı, açılış / kapanış tarihi)
* e-Fatura / e-Arşiv mükellefiyeti ve başlangıç tarihleri
* Kurum bazlı kullanıcı kodu / parola kayıtları (şifreli saklanır)
* Mükellef bazında borç takibi (vade, ödendi / ödenmedi, toplam kalan borç)

Gereksinim: sadece Python 3.8+ (Tkinter ve SQLite Python ile birlikte gelir).
Çalıştırmak için:  python mukellef_takip.py

Veriler, bu dosyanın yanındaki "mukellef.db" dosyasında tutulur.
TC / VKN ve tüm giriş bilgileri, ana parolanızdan türetilen anahtarla şifrelenir.
"""

import base64
import csv
import hashlib
import hmac
import io
import os
import re
import sqlite3
import sys
from datetime import date, datetime
from decimal import Decimal, InvalidOperation
from pathlib import Path

try:
    import tkinter as tk
    from tkinter import ttk, messagebox, filedialog, simpledialog
except ImportError:  # arayüz olmadan (ör. test) içe aktarılabilsin
    tk = ttk = messagebox = filedialog = simpledialog = None

APP_NAME = "MukellefTakip"
DB_NAME = "mukellef.db"


def app_dir():
    """Programın bulunduğu klasör.
    .exe (PyInstaller) iken __file__ KULLANILMAZ: --onefile her çalışmada geçici bir klasöre açılır ve
    kapanınca silinir; veritabanı orada olursa her açılışta sıfırlanır."""
    if getattr(sys, "frozen", False):
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent


def _writable(folder):
    try:
        folder.mkdir(parents=True, exist_ok=True)
        probe = folder / ".yazma_testi"
        probe.write_text("ok")
        probe.unlink()
        return True
    except OSError:
        return False


def resolve_db_path():
    """Önce programın yanı (taşınabilir). Orası yazılamıyorsa (ör. Program Files) kullanıcı klasörü."""
    here = app_dir()
    if _writable(here):
        return here / DB_NAME
    base = os.environ.get("APPDATA") or str(Path.home() / ".local" / "share")
    folder = Path(base) / APP_NAME
    folder.mkdir(parents=True, exist_ok=True)
    return folder / DB_NAME


DB_PATH = resolve_db_path()

# ----------------------------------------------------------------------------
#  Yardımcılar: Türkçe metin, tarih, para, TC doğrulama
# ----------------------------------------------------------------------------
_ALPHA = "abcçdefgğhıijklmnoöpqrsştuüvwxyz"


def tr_lower(s):
    return (s or "").replace("İ", "i").replace("I", "ı").lower()


def tr_key(s):
    """Türkçe alfabe sırasına göre sıralama anahtarı."""
    return [(_ALPHA.index(c) if c in _ALPHA else 100 + ord(c)) for c in tr_lower(s)]


def tr_fold(s):
    """Arama için: büyük/küçük ve Türkçe karakter farkını yok sayar."""
    return tr_lower(s).translate(str.maketrans("ıçğöşü", "icgosu"))


def parse_date(text):
    """'gg.aa.yyyy' (veya / - ayraçlı) -> 'yyyy-mm-dd'. Boşsa None."""
    t = (text or "").strip()
    if not t:
        return None
    t = t.replace("/", ".").replace("-", ".")
    if re.fullmatch(r"\d{8}", t):
        t = f"{t[:2]}.{t[2:4]}.{t[4:]}"
    return datetime.strptime(t, "%d.%m.%Y").strftime("%Y-%m-%d")


def fmt_date(iso):
    if not iso:
        return ""
    return datetime.strptime(iso, "%Y-%m-%d").strftime("%d.%m.%Y")


def parse_tl(text):
    """'1.234,56' / '1234.5' / '1234' -> kuruş (int)."""
    t = (text or "").replace("₺", "").replace("TL", "").replace(" ", "").strip()
    if not t:
        raise ValueError("boş tutar")
    if "," in t and "." in t:
        if t.rfind(",") > t.rfind("."):      # 1.250,75
            t = t.replace(".", "").replace(",", ".")
        else:                                # 1,250.75
            t = t.replace(",", "")
    elif "," in t:
        t = t.replace(",", ".")
    elif t.count(".") > 1 or re.fullmatch(r"\d{1,3}\.\d{3}", t):
        t = t.replace(".", "")  # 1.234 -> 1234 (binlik ayracı)
    try:
        val = Decimal(t)
    except InvalidOperation:
        raise ValueError("geçersiz tutar")
    if val < 0:
        raise ValueError("negatif tutar")
    return int((val * 100).quantize(Decimal("1")))


def fmt_tl(kurus):
    kurus = int(kurus or 0)
    return f"{kurus // 100:,}".replace(",", ".") + f",{kurus % 100:02d} ₺"


def valid_tc(tc):
    """T.C. kimlik numarası algoritma kontrolü."""
    if not re.fullmatch(r"\d{11}", tc or "") or tc[0] == "0":
        return False
    d = [int(x) for x in tc]
    if ((sum(d[0:9:2]) * 7) - sum(d[1:8:2])) % 10 != d[9]:
        return False
    return sum(d[:10]) % 10 == d[10]


def valid_vkn(vkn):
    """10 haneli Vergi Kimlik No algoritma kontrolü."""
    if not re.fullmatch(r"\d{10}", vkn or ""):
        return False
    d = [int(x) for x in vkn]
    total = 0
    for i in range(9):
        t = (d[i] + 9 - i) % 10
        t2 = (t * (2 ** (9 - i))) % 9
        if t != 0 and t2 == 0:
            t2 = 9
        total += t2
    return (10 - total % 10) % 10 == d[9]


PARTIAL_DATE = re.compile(r"\d{1,2}[./]\d{1,2}")  # yılı yazılmamış tarih, ör. 31.03


def read_import_file(path):
    """CSV (; veya , ayraçlı; UTF-8 veya Excel'in Türkçe ANSI kaydı) dosyasını satır sözlükleri olarak okur."""
    data = Path(path).read_bytes()
    text = None
    for enc in ("utf-8-sig", "cp1254", "latin-1"):
        try:
            text = data.decode(enc)
            break
        except UnicodeDecodeError:
            continue
    sample = text[:4096]
    delim = ";" if sample.count(";") >= sample.count(",") else ","
    rows = []
    for raw in csv.DictReader(io.StringIO(text, newline=""), delimiter=delim):
        # başlıktan fazla sütunu olan satırlarda anahtar None ve değer liste olur; onları at
        rows.append({k.strip().lower(): (v or "").strip() for k, v in raw.items()
                     if k is not None and (v is None or isinstance(v, str))})
    return rows


# ----------------------------------------------------------------------------
#  Şifreleme (sadece standart kütüphane)
#  PBKDF2-HMAC-SHA256 ile anahtar türetme + HMAC-SHA256 tabanlı CTR akış şifresi
#  + encrypt-then-MAC (HMAC-SHA256) ile bütünlük doğrulama.
# ----------------------------------------------------------------------------
class Vault:
    ITER = 300_000
    CHECK = "MUKELLEF-TAKIP-OK"

    def __init__(self, password, salt):
        km = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, self.ITER, dklen=64)
        self._ek, self._mk = km[:32], km[32:]

    def _stream(self, nonce, n):
        out, c = bytearray(), 0
        while len(out) < n:
            out += hmac.new(self._ek, nonce + c.to_bytes(8, "big"), hashlib.sha256).digest()
            c += 1
        return bytes(out[:n])

    def encrypt(self, text):
        if not text:
            return ""
        data, nonce = text.encode("utf-8"), os.urandom(16)
        ct = bytes(a ^ b for a, b in zip(data, self._stream(nonce, len(data))))
        tag = hmac.new(self._mk, nonce + ct, hashlib.sha256).digest()
        return base64.urlsafe_b64encode(nonce + ct + tag).decode("ascii")

    def decrypt(self, token):
        if not token:
            return ""
        raw = base64.urlsafe_b64decode(token.encode("ascii"))
        if len(raw) < 48:
            raise ValueError("bozuk veri")
        nonce, ct, tag = raw[:16], raw[16:-32], raw[-32:]
        if not hmac.compare_digest(tag, hmac.new(self._mk, nonce + ct, hashlib.sha256).digest()):
            raise ValueError("doğrulama başarısız")
        pt = bytes(a ^ b for a, b in zip(ct, self._stream(nonce, len(ct))))
        return pt.decode("utf-8")


# ----------------------------------------------------------------------------
#  Veritabanı
# ----------------------------------------------------------------------------
SCHEMA = """
CREATE TABLE IF NOT EXISTS meta(k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE IF NOT EXISTS mukellef(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    unvan TEXT NOT NULL,
    tur TEXT DEFAULT 'Şahıs',
    tc TEXT DEFAULT '',                -- şifreli
    vkn TEXT DEFAULT '',               -- şifreli
    vergi_dairesi TEXT DEFAULT '',
    telefon TEXT DEFAULT '',
    eposta TEXT DEFAULT '',
    durum TEXT DEFAULT 'Açık',
    acilis TEXT, kapanis TEXT,
    efatura INTEGER DEFAULT 0, efatura_tarih TEXT,
    earsiv INTEGER DEFAULT 0, earsiv_tarih TEXT,
    notlar TEXT DEFAULT '',
    olusturma TEXT DEFAULT CURRENT_TIMESTAMP
);
CREATE TABLE IF NOT EXISTS giris(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    mukellef_id INTEGER NOT NULL REFERENCES mukellef(id) ON DELETE CASCADE,
    kurum TEXT NOT NULL,
    kullanici TEXT DEFAULT '',         -- şifreli
    parola TEXT DEFAULT '',            -- şifreli
    ek TEXT DEFAULT ''                 -- şifreli (ek şifre / not)
);
CREATE TABLE IF NOT EXISTS borc(
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    mukellef_id INTEGER NOT NULL REFERENCES mukellef(id) ON DELETE CASCADE,
    tur TEXT NOT NULL,
    tutar INTEGER NOT NULL,            -- kuruş
    vade TEXT,
    aciklama TEXT DEFAULT '',
    odendi INTEGER DEFAULT 0,
    odeme_tarih TEXT
);
"""

MUKELLEF_COLS = ("unvan", "tur", "tc", "vkn", "vergi_dairesi", "telefon", "eposta", "durum",
                 "acilis", "kapanis", "efatura", "efatura_tarih", "earsiv", "earsiv_tarih", "notlar")
ENC_TABLES = {"mukellef": ("tc", "vkn"), "giris": ("kullanici", "parola", "ek")}


class DB:
    def __init__(self, path):
        self.con = sqlite3.connect(str(path))
        self.con.row_factory = sqlite3.Row
        self.con.execute("PRAGMA foreign_keys=ON")
        self.con.executescript(SCHEMA)
        cols = [r["name"] for r in self.con.execute("PRAGMA table_info(mukellef)")]
        if "tc_vkn" in cols:  # eski sürümden geçiş
            self.con.execute("ALTER TABLE mukellef RENAME COLUMN tc_vkn TO tc")
        if "vkn" not in cols:
            self.con.execute("ALTER TABLE mukellef ADD COLUMN vkn TEXT DEFAULT ''")
        self.con.commit()
        self.vault = None

    # -- ana parola ---------------------------------------------------------
    def _meta(self, k):
        r = self.con.execute("SELECT v FROM meta WHERE k=?", (k,)).fetchone()
        return r["v"] if r else None

    def has_password(self):
        return self._meta("salt") is not None

    def setup(self, password):
        salt = os.urandom(16)
        v = Vault(password, salt)
        with self.con:
            self.con.execute("INSERT OR REPLACE INTO meta VALUES('salt',?)", (base64.b64encode(salt).decode(),))
            self.con.execute("INSERT OR REPLACE INTO meta VALUES('check',?)", (v.encrypt(Vault.CHECK),))
        self.vault = v

    def unlock(self, password):
        salt = base64.b64decode(self._meta("salt"))
        v = Vault(password, salt)
        try:
            ok = v.decrypt(self._meta("check")) == Vault.CHECK
        except ValueError:
            ok = False
        if ok:
            self.vault = v
        return ok

    def lock(self):
        self.vault = None

    def change_password(self, new_password):
        old, salt = self.vault, os.urandom(16)
        new = Vault(new_password, salt)
        with self.con:
            for table, cols in ENC_TABLES.items():
                for r in self.con.execute(f"SELECT id, {', '.join(cols)} FROM {table}").fetchall():
                    vals = [new.encrypt(old.decrypt(r[c])) for c in cols]
                    sets = ", ".join(f"{c}=?" for c in cols)
                    self.con.execute(f"UPDATE {table} SET {sets} WHERE id=?", (*vals, r["id"]))
            self.con.execute("INSERT OR REPLACE INTO meta VALUES('salt',?)", (base64.b64encode(salt).decode(),))
            self.con.execute("INSERT OR REPLACE INTO meta VALUES('check',?)", (new.encrypt(Vault.CHECK),))
        self.vault = new

    def _dec(self, token):
        try:
            return self.vault.decrypt(token)
        except ValueError:
            return "⚠ çözülemedi"

    # -- mükellef -----------------------------------------------------------
    def list_mukellef(self):
        q = """SELECT m.*,
                 COALESCE((SELECT SUM(tutar) FROM borc b WHERE b.mukellef_id=m.id AND b.odendi=0), 0) AS borc
               FROM mukellef m"""
        rows = []
        for r in self.con.execute(q):
            d = dict(r)
            d["tc"] = self._dec(d["tc"])
            d["vkn"] = self._dec(d["vkn"])
            rows.append(d)
        rows.sort(key=lambda d: tr_key(d["unvan"]))
        return rows

    def save_mukellef(self, data, mid=None):
        vals = dict(data)
        vals["tc"] = self.vault.encrypt(vals.get("tc", ""))
        vals["vkn"] = self.vault.encrypt(vals.get("vkn", ""))
        with self.con:
            if mid is None:
                cur = self.con.execute(
                    f"INSERT INTO mukellef({', '.join(MUKELLEF_COLS)}) VALUES({', '.join('?' * len(MUKELLEF_COLS))})",
                    [vals.get(c) for c in MUKELLEF_COLS])
                return cur.lastrowid
            sets = ", ".join(f"{c}=?" for c in MUKELLEF_COLS)
            self.con.execute(f"UPDATE mukellef SET {sets} WHERE id=?", [vals.get(c) for c in MUKELLEF_COLS] + [mid])
            return mid

    def delete_mukellef(self, mid):
        with self.con:
            self.con.execute("DELETE FROM mukellef WHERE id=?", (mid,))

    def import_rows(self, rows, year=None):
        """CSV satırlarını ekler; aynı VKN veya TC zaten varsa atlar. (eklenen, atlanan) döner.
        Kapanış tarihinde yıl yoksa (ör. 31.03) verilen 'year' kullanılır."""
        have = self.list_mukellef()
        known_v = {r["vkn"] for r in have if r["vkn"]}
        known_t = {r["tc"] for r in have if r["tc"]}
        added = skipped = 0
        for raw in rows:
            r = {(k or "").strip().lower(): (v or "").strip() for k, v in raw.items()}
            unvan = r.get("unvan", "")
            if not unvan:
                continue
            vkn, tc = re.sub(r"\D", "", r.get("vkn", "")), re.sub(r"\D", "", r.get("tc", ""))
            if (vkn and vkn in known_v) or (tc and tc in known_t):
                skipped += 1
                continue
            notlar, kap, kap_iso = r.get("notlar", ""), r.get("kapanis", ""), None
            if kap:
                if PARTIAL_DATE.fullmatch(kap) and year:
                    kap = f"{kap}.{year}"
                try:
                    kap_iso = parse_date(kap)
                except ValueError:
                    notlar = (notlar + f" Kapanış tarihi okunamadı: {kap}.").strip()
            kapali = tr_lower(r.get("durum", "")) in ("kapalı", "kapali") or kap_iso is not None
            self.save_mukellef(dict(
                unvan=unvan, tur=r.get("tur") or "Şahıs", tc=tc, vkn=vkn, vergi_dairesi=r.get("vergi_dairesi", ""),
                telefon=r.get("telefon", ""), eposta=r.get("eposta", ""), durum="Kapalı" if kapali else "Açık",
                acilis=None, kapanis=kap_iso, efatura=0, efatura_tarih=None, earsiv=0, earsiv_tarih=None,
                notlar=notlar))
            known_v.add(vkn)
            known_t.add(tc)
            added += 1
        return added, skipped

    # -- giriş bilgileri ----------------------------------------------------
    def list_giris(self, mid):
        out = []
        for r in self.con.execute("SELECT * FROM giris WHERE mukellef_id=? ORDER BY kurum COLLATE NOCASE, id", (mid,)):
            d = dict(r)
            for c in ENC_TABLES["giris"]:
                d[c] = self._dec(d[c])
            out.append(d)
        return out

    def save_giris(self, mid, data, gid=None):
        e = self.vault.encrypt
        args = (data["kurum"], e(data.get("kullanici", "")), e(data.get("parola", "")), e(data.get("ek", "")))
        with self.con:
            if gid is None:
                return self.con.execute(
                    "INSERT INTO giris(mukellef_id,kurum,kullanici,parola,ek) VALUES(?,?,?,?,?)", (mid, *args)).lastrowid
            self.con.execute("UPDATE giris SET kurum=?,kullanici=?,parola=?,ek=? WHERE id=?", (*args, gid))
            return gid

    def delete_giris(self, gid):
        with self.con:
            self.con.execute("DELETE FROM giris WHERE id=?", (gid,))

    # -- borç ---------------------------------------------------------------
    def list_borc(self, mid):
        q = "SELECT * FROM borc WHERE mukellef_id=? ORDER BY odendi, COALESCE(vade,'9999-12-31'), id"
        return [dict(r) for r in self.con.execute(q, (mid,))]

    def save_borc(self, mid, data, bid=None):
        args = (data["tur"], data["tutar"], data.get("vade"), data.get("aciklama", ""))
        with self.con:
            if bid is None:
                return self.con.execute(
                    "INSERT INTO borc(mukellef_id,tur,tutar,vade,aciklama) VALUES(?,?,?,?,?)", (mid, *args)).lastrowid
            self.con.execute("UPDATE borc SET tur=?,tutar=?,vade=?,aciklama=? WHERE id=?", (*args, bid))
            return bid

    def set_odendi(self, bid, odendi):
        with self.con:
            self.con.execute("UPDATE borc SET odendi=?, odeme_tarih=? WHERE id=?",
                             (int(odendi), date.today().isoformat() if odendi else None, bid))

    def delete_borc(self, bid):
        with self.con:
            self.con.execute("DELETE FROM borc WHERE id=?", (bid,))

    # -- yedek --------------------------------------------------------------
    def backup(self, path):
        dst = sqlite3.connect(str(path))
        try:
            self.con.backup(dst)
        finally:
            dst.close()


# ----------------------------------------------------------------------------
#  Arayüz
# ----------------------------------------------------------------------------
FONT = "Segoe UI" if sys.platform.startswith("win") else "Helvetica"
PAL = dict(bg="#FBF5EF", card="#FFFFFF", ink="#3B3552", muted="#8A839C", primary="#8E7CC3",
           primary_d="#7766B0", peach="#FFE1D3", mint="#D3F2E3", mint_ink="#2F7D5B", rose="#FFE3E6",
           rose_ink="#C2415B", line="#EADFD6", sel="#E8E1F8", amber="#FFF1CC", amber_ink="#9A6A00")

KURUMLAR = ["Dijital Vergi Dairesi (GİB)", "e-Fatura / e-Arşiv Portalı", "e-Devlet", "SGK İşveren Sistemi",
            "e-Defter", "Özel Entegratör", "Banka", "Diğer"]
BORC_TURLERI = ["KDV", "Muhtasar / Prim Hizmet", "Gelir Vergisi", "Kurumlar Vergisi", "SGK Primi", "Bağ-Kur",
                "Muhasebe Ücreti", "Ceza / Gecikme Zammı", "Diğer"]
FILTRELER = ["Tümü", "Açık", "Kapalı", "Borcu olanlar", "e-Fatura mükellefi", "e-Arşiv mükellefi"]
SORT_KEYS = {
    "unvan": lambda r: tr_key(r["unvan"]), "vkn": lambda r: r["vkn"], "tc": lambda r: r["tc"],
    "durum": lambda r: r["durum"], "ebelge": lambda r: (r["efatura"], r["earsiv"]), "borc": lambda r: r["borc"],
}


class ScrollFrame:
    """Kaydırma çubuğu ve fare tekerleğiyle aşağı/yukarı kayan alan. Çocuk widget'lar .inner içine konur."""
    registry = []
    installed = False

    def __init__(self, parent):
        self.outer = ttk.Frame(parent, style="Card.TFrame")
        self.canvas = tk.Canvas(self.outer, bg=PAL["card"], highlightthickness=0, borderwidth=0,
                                height=100, yscrollincrement=20)
        self.bar = ttk.Scrollbar(self.outer, orient="vertical", command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=self.bar.set)
        self.bar.pack(side="right", fill="y")
        self.canvas.pack(side="left", fill="both", expand=True)
        self.inner = ttk.Frame(self.canvas, style="Card.TFrame")
        win = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
        self.inner.bind("<Configure>", lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<Configure>", lambda e: self.canvas.itemconfigure(win, width=e.width))
        ScrollFrame.registry.append(self)
        if not ScrollFrame.installed:
            root = parent.winfo_toplevel()
            for seq in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
                root.bind_all(seq, ScrollFrame.dispatch, add="+")
            # Açılır kutunun kendi tekerlek davranışı yerine sayfayı kaydır
            root.bind_class("TCombobox", "<MouseWheel>", lambda e: (ScrollFrame.dispatch(e), "break")[1])
            ScrollFrame.installed = True

    def pack(self, **kw):
        self.outer.pack(**kw)

    def to_top(self):
        self.canvas.yview_moveto(0)

    @staticmethod
    def dispatch(event):
        try:
            w = event.widget.winfo_containing(event.x_root, event.y_root)
        except Exception:
            return
        if w is None or w.winfo_class() in ("Text", "Treeview"):
            return  # bunlar kendi içinde kayar
        s = str(w)
        for sf in list(ScrollFrame.registry):
            if not sf.outer.winfo_exists():
                ScrollFrame.registry.remove(sf)
                continue
            o = str(sf.outer)
            if s == o or s.startswith(o + "."):
                if sf.canvas.yview() != (0.0, 1.0):
                    up = event.num == 4 or (isinstance(event.delta, int) and event.delta > 0)
                    sf.canvas.yview_scroll(-3 if up else 3, "units")
                return


class App:
    def __init__(self, root, db):
        self.root, self.db = root, db
        self.container = None
        self.cur_id = self.cur_gid = self.cur_bid = None
        self.rows, self.giris_rows, self.borc_rows = [], {}, {}
        self.sort_col, self.sort_rev = "unvan", False
        self._quiet = False
        root.title("Mükellef Takip")
        sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
        root.geometry(f"{min(1280, sw - 40)}x{min(780, sh - 90)}+20+10")  # küçük ekrana sığsın
        root.minsize(1000, 540)
        root.configure(bg=PAL["bg"])
        self.setup_style()
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.build_lock()

    # -- stil ---------------------------------------------------------------
    def setup_style(self):
        P = PAL
        st = ttk.Style()
        st.theme_use("clam")
        st.configure(".", background=P["bg"], foreground=P["ink"], font=(FONT, 10), bordercolor=P["line"],
                     lightcolor=P["bg"], darkcolor=P["bg"], focuscolor=P["bg"])
        st.configure("TFrame", background=P["bg"])
        st.configure("Card.TFrame", background=P["card"])
        st.configure("TLabel", background=P["bg"], foreground=P["ink"])
        st.configure("Card.TLabel", background=P["card"])
        st.configure("Muted.TLabel", foreground=P["muted"])
        st.configure("Muted.Card.TLabel", background=P["card"], foreground=P["muted"], font=(FONT, 9))
        st.configure("Title.TLabel", font=(FONT, 20, "bold"))
        st.configure("H2.Card.TLabel", background=P["card"], font=(FONT, 15, "bold"))
        st.configure("TButton", background=P["line"], foreground=P["ink"], padding=(12, 6), borderwidth=0)
        st.map("TButton", background=[("active", P["peach"])])
        st.configure("Primary.TButton", background=P["primary"], foreground="white", font=(FONT, 10, "bold"))
        st.map("Primary.TButton", background=[("active", P["primary_d"])])
        st.configure("Danger.TButton", background=P["rose"], foreground=P["rose_ink"])
        st.map("Danger.TButton", background=[("active", "#FFCBD2")])
        st.configure("Treeview", rowheight=30, background=P["card"], fieldbackground=P["card"],
                     foreground=P["ink"], borderwidth=0)
        st.configure("Treeview.Heading", background=P["peach"], foreground=P["ink"], font=(FONT, 10, "bold"),
                     relief="flat", padding=(6, 6))
        st.map("Treeview", background=[("selected", P["sel"])], foreground=[("selected", P["ink"])])
        st.map("Treeview.Heading", background=[("active", "#FFD3BF")])
        st.configure("TNotebook", background=P["card"], borderwidth=0, tabmargins=(0, 0, 0, 0))
        st.configure("TNotebook.Tab", padding=(18, 9), background=P["bg"], foreground=P["muted"], borderwidth=0)
        st.map("TNotebook.Tab", background=[("selected", P["card"])], foreground=[("selected", P["primary_d"])])
        st.configure("TEntry", fieldbackground="white", padding=6, bordercolor=P["line"])
        st.configure("TCombobox", fieldbackground="white", padding=6, bordercolor=P["line"], arrowcolor=P["primary"])
        st.map("TCombobox", fieldbackground=[("readonly", "white")])
        st.configure("TCheckbutton", background=P["card"])
        st.configure("TPanedwindow", background=P["bg"])
        self.root.option_add("*TCombobox*Listbox.font", (FONT, 10))

    # -- ortak yardımcılar --------------------------------------------------
    def clear_root(self):
        if self.container is not None:
            self.container.destroy()
            self.container = None

    def flash(self, text, bad=False):
        if not hasattr(self, "status") or not self.status.winfo_exists():
            return
        self.status.configure(text=text, foreground=PAL["rose_ink"] if bad else PAL["mint_ink"])
        self.root.after(5000, lambda: self.status.winfo_exists() and self.status.configure(text=""))

    def make_tree(self, parent, cols, height=8):
        fr = ttk.Frame(parent, style="Card.TFrame")
        tv = ttk.Treeview(fr, columns=[c[0] for c in cols], show="headings", selectmode="browse", height=height)
        for i, (key, title, w, anc) in enumerate(cols):
            tv.heading(key, text=title)
            tv.column(key, width=w, anchor=anc, stretch=(i == 0))
        sb = ttk.Scrollbar(fr, orient="vertical", command=tv.yview)
        tv.configure(yscrollcommand=sb.set)
        tv.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        tv.tag_configure("borclu", background=PAL["rose"])
        tv.tag_configure("kapali", foreground=PAL["muted"])
        tv.tag_configure("odendi", foreground=PAL["muted"])
        tv.tag_configure("gecikti", background=PAL["rose"], foreground=PAL["rose_ink"])
        return fr, tv

    def field(self, parent, text, r, c, span=1, var=None, values=None, readonly=False, show=None):
        ttk.Label(parent, text=text, style="Muted.Card.TLabel").grid(
            row=r, column=c, columnspan=span, sticky="w", padx=6, pady=(10, 0))
        if values is not None:
            w = ttk.Combobox(parent, textvariable=var, values=values, state="readonly" if readonly else "normal")
        else:
            w = ttk.Entry(parent, textvariable=var, show=show) if show else ttk.Entry(parent, textvariable=var)
        w.grid(row=r + 1, column=c, columnspan=span, sticky="ew", padx=6, pady=(2, 0))
        return w

    def need_sel(self):
        if self.cur_id is None:
            messagebox.showinfo("Önce kaydedin", "Bu işlem için önce mükellefi 'Genel Bilgiler' sekmesinden kaydedin "
                                                 "veya listeden bir mükellef seçin.")
            return False
        return True

    # -- kilit ekranı -------------------------------------------------------
    def build_lock(self):
        self.clear_root()
        self.root.unbind("<Control-l>")
        f = ttk.Frame(self.root)
        f.place(relx=0.5, rely=0.5, anchor="center")
        self.container = f
        first = not self.db.has_password()
        ttk.Label(f, text="🔐", font=(FONT, 46)).pack()
        ttk.Label(f, text="Mükellef Takip", style="Title.TLabel").pack(pady=(0, 2))
        info = ("İlk kurulum: bir ana parola belirleyin.\nBu parolayı unutursanız kayıtlı şifreler geri getirilemez!"
                if first else "Devam etmek için ana parolanızı girin")
        ttk.Label(f, text=info, style="Muted.TLabel", justify="center").pack(pady=(0, 14))
        p1 = ttk.Entry(f, show="•", width=30, font=(FONT, 12))
        p1.pack(pady=4)
        p2 = None
        if first:
            ttk.Label(f, text="Parola (tekrar)", style="Muted.TLabel").pack(pady=(8, 0))
            p2 = ttk.Entry(f, show="•", width=30, font=(FONT, 12))
            p2.pack(pady=4)
        msg = ttk.Label(f, text="", foreground=PAL["rose_ink"])
        msg.pack(pady=4)
        ttk.Label(f, text=f"Veri dosyası: {DB_PATH}", style="Muted.TLabel", wraplength=420,
                  justify="center", font=(FONT, 8)).pack(side="bottom", pady=(10, 0))

        def go(_=None):
            pw = p1.get()
            if first:
                if len(pw) < 6:
                    msg.configure(text="Parola en az 6 karakter olmalı.")
                    return
                if pw != p2.get():
                    msg.configure(text="Parolalar aynı değil.")
                    return
                self.db.setup(pw)
            else:
                msg.configure(text="Kontrol ediliyor…")
                self.root.update_idletasks()
                if not self.db.unlock(pw):
                    msg.configure(text="Parola yanlış.")
                    p1.delete(0, "end")
                    return
            self.build_main()

        ttk.Button(f, text="Parolayı Oluştur ve Başla" if first else "Kilidi Aç",
                   style="Primary.TButton", command=go).pack(pady=8, fill="x")
        p1.bind("<Return>", go)
        if p2:
            p2.bind("<Return>", go)
        p1.focus_set()

    def lock(self):
        self.db.lock()
        self.cur_id = self.cur_gid = self.cur_bid = None
        self.rows, self.giris_rows, self.borc_rows = [], {}, {}
        self.build_lock()

    # -- ana ekran ----------------------------------------------------------
    def build_main(self):
        self.clear_root()
        P = PAL
        main = ttk.Frame(self.root, padding=(18, 12, 18, 6))
        main.pack(fill="both", expand=True)
        self.container = main
        self.root.bind("<Control-l>", lambda e: self.lock())

        # üst bar
        top = ttk.Frame(main)
        top.pack(fill="x")
        ttk.Label(top, text="🧾 Mükellef Takip", style="Title.TLabel").pack(side="left")
        for text, cmd in (("🔒 Kilitle", self.lock), ("🔑 Ana Parolayı Değiştir", self.change_pw),
                          ("💾 Yedek Al", self.backup), ("📥 Liste İçe Aktar (CSV)", self.import_csv)):
            ttk.Button(top, text=text, command=cmd).pack(side="right", padx=(6, 0))

        # özet kartları
        cards = ttk.Frame(main)
        cards.pack(fill="x", pady=(12, 10))
        self.stat = {}
        for i, (key, title, bg, fg) in enumerate((
                ("toplam", "Toplam Mükellef", P["card"], P["ink"]), ("acik", "Açık", P["mint"], P["mint_ink"]),
                ("kapali", "Kapalı", P["line"], P["muted"]), ("borclu", "Borcu Olan", P["rose"], P["rose_ink"]),
                ("borc", "Toplam Kalan Borç", P["amber"], P["amber_ink"]))):
            cards.columnconfigure(i, weight=1, uniform="c")
            card = tk.Frame(cards, bg=bg, highlightthickness=1, highlightbackground=P["line"])
            card.grid(row=0, column=i, sticky="nsew", padx=(0 if i == 0 else 8, 0))
            lbl = tk.Label(card, text="0", bg=bg, fg=fg, font=(FONT, 20, "bold"))
            lbl.pack(anchor="w", padx=14, pady=(8, 0))
            tk.Label(card, text=title, bg=bg, fg=fg, font=(FONT, 9)).pack(anchor="w", padx=14, pady=(0, 8))
            self.stat[key] = lbl

        # alt durum çubuğu (önce pack, böylece altta kalır)
        self.status = ttk.Label(main, text="", anchor="w")
        self.status.pack(side="bottom", fill="x", pady=(4, 0))

        pw = ttk.PanedWindow(main, orient="horizontal")
        pw.pack(fill="both", expand=True)
        left = ttk.Frame(pw, padding=(0, 0, 8, 0))
        right = ttk.Frame(pw, padding=(8, 0, 0, 0))
        pw.add(left, weight=1)
        pw.add(right, weight=1)
        self.build_left(left)
        self.build_right(right)
        self.refresh_list()
        self.new_mukellef()

    def build_left(self, parent):
        bar = ttk.Frame(parent)
        bar.pack(fill="x", pady=(0, 8))
        self.search = tk.StringVar()
        self.filt = tk.StringVar(value="Tümü")
        e = ttk.Entry(bar, textvariable=self.search)
        e.pack(side="left", fill="x", expand=True)
        cb = ttk.Combobox(bar, textvariable=self.filt, values=FILTRELER, state="readonly", width=18)
        cb.pack(side="left", padx=(8, 0))
        ttk.Button(bar, text="＋ Yeni", style="Primary.TButton", command=self.new_mukellef).pack(side="left", padx=(8, 0))
        self.search.trace_add("write", lambda *a: self.refresh_list())
        cb.bind("<<ComboboxSelected>>", lambda e: self.refresh_list())
        ttk.Label(parent, text="🔎 Ünvan, TC/VKN veya telefon ile arayın", style="Muted.TLabel").pack(anchor="w")

        cols = [("unvan", "Ünvan / Ad Soyad", 190, "w"), ("vkn", "Vergi No", 88, "center"),
                ("tc", "T.C. Kimlik No", 98, "center"), ("durum", "Durum", 56, "center"),
                ("ebelge", "e-Belge", 90, "center"), ("borc", "Borç", 92, "e")]
        fr, self.tree = self.make_tree(parent, cols, height=18)
        fr.pack(fill="both", expand=True, pady=(6, 0))
        for key, *_ in cols:
            self.tree.heading(key, command=lambda k=key: self.sort_by(k))
        self.tree.bind("<<TreeviewSelect>>", self.on_select)

    def build_right(self, parent):
        card = ttk.Frame(parent, style="Card.TFrame", padding=14)
        card.pack(fill="both", expand=True)
        head = ttk.Frame(card, style="Card.TFrame")
        head.pack(fill="x")
        self.lbl_title = ttk.Label(head, text="Yeni Mükellef", style="H2.Card.TLabel")
        self.lbl_title.pack(side="left")
        self.badge = tk.Label(head, text="", font=(FONT, 9, "bold"), padx=10, pady=2)
        self.badge.pack(side="left", padx=10)
        self.lbl_borc = tk.Label(head, text="", bg=PAL["card"], fg=PAL["rose_ink"], font=(FONT, 10, "bold"))
        self.lbl_borc.pack(side="right")

        nb = ttk.Notebook(card)
        nb.pack(fill="both", expand=True, pady=(10, 0))
        t1 = ttk.Frame(nb, style="Card.TFrame", padding=10)
        t2 = ttk.Frame(nb, style="Card.TFrame", padding=10)
        t3 = ttk.Frame(nb, style="Card.TFrame", padding=10)
        nb.add(t1, text="📋 Genel Bilgiler")
        nb.add(t2, text="🔑 Giriş Bilgileri")
        nb.add(t3, text="💰 Borç Durumu")
        self.build_general(t1)
        self.build_giris(t2)
        self.build_borc(t3)

    # -- Genel sekmesi ------------------------------------------------------
    def build_general(self, outer):
        # Düğmeler en altta sabit kalır; pencere küçülürse form kısalır, düğmeler kaybolmaz.
        btns = ttk.Frame(outer, style="Card.TFrame")
        btns.pack(side="bottom", fill="x", pady=(8, 0))
        self.sf_general = ScrollFrame(outer)
        self.sf_general.pack(side="top", fill="both", expand=True)
        tab = self.sf_general.inner
        for c in range(3):
            tab.columnconfigure(c, weight=1, uniform="g")
        self.v = {k: tk.StringVar() for k in ("unvan", "tur", "vkn", "tc", "vergi_dairesi", "telefon", "eposta",
                                              "durum", "acilis", "kapanis", "efatura_tarih", "earsiv_tarih")}
        self.v_efatura, self.v_earsiv = tk.BooleanVar(), tk.BooleanVar()
        v = self.v
        self.field(tab, "Ünvan / Ad Soyad *", 0, 0, 3, v["unvan"])
        self.field(tab, "Tür", 2, 0, 1, v["tur"], ["Şahıs", "Şirket", "Dernek / Vakıf", "Diğer"], readonly=True)
        self.field(tab, "Vergi Kimlik No (10 hane)", 2, 1, 1, v["vkn"])
        self.field(tab, "T.C. Kimlik No (11 hane)", 2, 2, 1, v["tc"])
        self.field(tab, "Vergi Dairesi", 4, 0, 1, v["vergi_dairesi"])
        self.field(tab, "Telefon", 4, 1, 1, v["telefon"])
        self.field(tab, "E-posta", 4, 2, 1, v["eposta"])
        self.field(tab, "Mükellefiyet Durumu", 6, 0, 1, v["durum"], ["Açık", "Kapalı"], readonly=True)
        self.field(tab, "Açılış Tarihi (gg.aa.yyyy)", 6, 1, 1, v["acilis"])
        self.e_kapanis = self.field(tab, "Kapanış Tarihi (gg.aa.yyyy)", 6, 2, 1, v["kapanis"])
        v["durum"].trace_add("write", lambda *a: self.sync_kapanis())

        ttk.Label(tab, text="e-Belge", style="Muted.Card.TLabel").grid(row=8, column=0, sticky="w", padx=6, pady=(14, 0))
        ttk.Checkbutton(tab, text="e-Fatura mükellefi", variable=self.v_efatura).grid(row=9, column=0, sticky="w", padx=6)
        self.field(tab, "e-Fatura başlangıç tarihi", 8, 1, 1, v["efatura_tarih"])
        ttk.Checkbutton(tab, text="e-Arşiv mükellefi", variable=self.v_earsiv).grid(row=11, column=0, sticky="w", padx=6)
        self.field(tab, "e-Arşiv başlangıç tarihi", 10, 1, 1, v["earsiv_tarih"])

        ttk.Label(tab, text="Notlar", style="Muted.Card.TLabel").grid(row=12, column=0, sticky="w", padx=6, pady=(12, 0))
        self.t_not = tk.Text(tab, height=4, font=(FONT, 10), relief="solid", borderwidth=1,
                             highlightthickness=0, wrap="word")
        self.t_not.grid(row=13, column=0, columnspan=3, sticky="ew", padx=6, pady=(2, 0))

        ttk.Button(btns, text="💾 Kaydet", style="Primary.TButton", command=self.save_mukellef).pack(side="left")
        ttk.Button(btns, text="Temizle / Yeni", command=self.new_mukellef).pack(side="left", padx=8)
        ttk.Button(btns, text="🗑 Mükellefi Sil", style="Danger.TButton", command=self.delete_mukellef).pack(side="right")

    def sync_kapanis(self):
        self.e_kapanis.configure(state="normal" if self.v["durum"].get() == "Kapalı" else "disabled")

    # -- Giriş sekmesi ------------------------------------------------------
    def build_giris(self, tab):
        cols = [("kurum", "Kurum / Sistem", 190, "w"), ("kullanici", "Kullanıcı Kodu", 150, "w"),
                ("parola", "Parola", 100, "center"), ("ek", "Ek Şifre / Not", 150, "w")]
        fr, self.tv_g = self.make_tree(tab, cols, height=4)
        self.tv_g.bind("<<TreeviewSelect>>", self.on_giris_select)
        self.g = {k: tk.StringVar() for k in ("kurum", "kullanici", "parola", "ek")}
        form = ttk.Frame(tab, style="Card.TFrame")
        form.columnconfigure(0, weight=1, uniform="f")
        form.columnconfigure(1, weight=1, uniform="f")
        self.field(form, "Kurum / Sistem", 0, 0, 1, self.g["kurum"], KURUMLAR)
        self.field(form, "Kullanıcı Kodu / Kullanıcı Adı", 0, 1, 1, self.g["kullanici"])
        self.e_parola = self.field(form, "Parola", 2, 0, 1, self.g["parola"], show="•")
        self.field(form, "Ek Şifre / Not (ör. işlem şifresi, parola)", 2, 1, 1, self.g["ek"])
        b = ttk.Frame(tab, style="Card.TFrame")
        b.pack(side="bottom", fill="x", pady=(10, 0))   # önce alttaki, en son liste: düğmeler hep görünür
        form.pack(side="bottom", fill="x", pady=(8, 0))
        fr.pack(side="top", fill="both", expand=True)
        ttk.Button(b, text="💾 Kaydet", style="Primary.TButton", command=self.giris_save).pack(side="left")
        ttk.Button(b, text="Yeni", command=self.giris_clear).pack(side="left", padx=6)
        ttk.Button(b, text="👁 Göster / Gizle", command=self.toggle_parola).pack(side="left")
        ttk.Button(b, text="Kodu Kopyala", command=lambda: self.copy_secret(self.g["kullanici"].get(), "Kullanıcı kodu")).pack(side="left", padx=6)
        ttk.Button(b, text="Parolayı Kopyala", command=lambda: self.copy_secret(self.g["parola"].get(), "Parola")).pack(side="left")
        ttk.Button(b, text="🗑 Sil", style="Danger.TButton", command=self.giris_delete).pack(side="right")

    def toggle_parola(self):
        self.e_parola.configure(show="" if self.e_parola.cget("show") else "•")

    def copy_secret(self, text, what):
        if not text:
            self.flash(f"{what} boş.", bad=True)
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(text)

        def wipe():
            try:
                if self.root.clipboard_get() == text:
                    self.root.clipboard_clear()
            except tk.TclError:
                pass
        self.root.after(20000, wipe)
        self.flash(f"{what} panoya kopyalandı (20 saniye sonra panodan silinir).")

    # -- Borç sekmesi -------------------------------------------------------
    def build_borc(self, tab):
        cols = [("tur", "Borç Türü", 140, "w"), ("tutar", "Tutar", 110, "e"), ("vade", "Vade", 90, "center"),
                ("aciklama", "Açıklama", 160, "w"), ("durum", "Durum", 80, "center")]
        fr, self.tv_b = self.make_tree(tab, cols, height=4)
        self.tv_b.bind("<<TreeviewSelect>>", self.on_borc_select)
        self.lbl_toplam = ttk.Label(tab, text="", style="Card.TLabel", font=(FONT, 11, "bold"))
        self.b = {k: tk.StringVar() for k in ("tur", "tutar", "vade", "aciklama")}
        form = ttk.Frame(tab, style="Card.TFrame")
        for c in range(2):
            form.columnconfigure(c, weight=1, uniform="f")
        self.field(form, "Borç Türü", 0, 0, 1, self.b["tur"], BORC_TURLERI)
        self.field(form, "Tutar (₺)  örn: 1.250,75", 0, 1, 1, self.b["tutar"])
        self.field(form, "Vade Tarihi (gg.aa.yyyy)", 2, 0, 1, self.b["vade"])
        self.field(form, "Açıklama (ör. 2026 Kasım KDV)", 2, 1, 1, self.b["aciklama"])
        bt = ttk.Frame(tab, style="Card.TFrame")
        bt.pack(side="bottom", fill="x", pady=(10, 0))   # önce alttakiler, en son liste: düğmeler hep görünür
        form.pack(side="bottom", fill="x")
        self.lbl_toplam.pack(side="bottom", anchor="e", pady=(6, 0))
        fr.pack(side="top", fill="both", expand=True)
        ttk.Button(bt, text="💾 Kaydet", style="Primary.TButton", command=self.borc_save).pack(side="left")
        ttk.Button(bt, text="Yeni", command=self.borc_clear).pack(side="left", padx=6)
        ttk.Button(bt, text="✔ Ödendi / Ödenmedi", command=self.borc_toggle).pack(side="left")
        ttk.Button(bt, text="🗑 Sil", style="Danger.TButton", command=self.borc_delete).pack(side="right")

    # ======================================================================
    #  Liste / seçim
    # ======================================================================
    def visible(self, r):
        q = tr_fold(self.search.get()).strip()
        if q and q not in " ".join((tr_fold(r["unvan"]), r["vkn"], r["tc"], tr_fold(r["telefon"]))):
            return False
        f = self.filt.get()
        return ((f == "Tümü") or (f == "Açık" and r["durum"] == "Açık") or (f == "Kapalı" and r["durum"] == "Kapalı")
                or (f == "Borcu olanlar" and r["borc"] > 0) or (f == "e-Fatura mükellefi" and r["efatura"])
                or (f == "e-Arşiv mükellefi" and r["earsiv"]))

    def sort_by(self, col):
        self.sort_rev = (not self.sort_rev) if self.sort_col == col else (col == "borc")
        self.sort_col = col
        self.refresh_list(select_id=self.cur_id)

    def refresh_list(self, select_id=None):
        self.rows = self.db.list_mukellef()
        rows = [r for r in self.rows if self.visible(r)]
        rows.sort(key=SORT_KEYS[self.sort_col], reverse=self.sort_rev)
        self._quiet = True
        try:
            self.tree.delete(*self.tree.get_children())
            for r in rows:
                tags = ("borclu",) if r["borc"] > 0 else (("kapali",) if r["durum"] == "Kapalı" else ())
                ebelge = "+".join(x for x, on in (("Fatura", r["efatura"]), ("Arşiv", r["earsiv"])) if on) or "—"
                self.tree.insert("", "end", iid=str(r["id"]), tags=tags, values=(
                    r["unvan"], r["vkn"], r["tc"], r["durum"], ebelge, fmt_tl(r["borc"]) if r["borc"] else "—"))
            if select_id is not None and self.tree.exists(str(select_id)):
                self.tree.selection_set(str(select_id))
                self.tree.see(str(select_id))
        finally:
            self._quiet = False
        allr = self.rows
        self.stat["toplam"].configure(text=str(len(allr)))
        self.stat["acik"].configure(text=str(sum(r["durum"] == "Açık" for r in allr)))
        self.stat["kapali"].configure(text=str(sum(r["durum"] == "Kapalı" for r in allr)))
        self.stat["borclu"].configure(text=str(sum(r["borc"] > 0 for r in allr)))
        self.stat["borc"].configure(text=fmt_tl(sum(r["borc"] for r in allr)))

    def on_select(self, _=None):
        if self._quiet:
            return
        sel = self.tree.selection()
        if sel:
            self.load_mukellef(int(sel[0]))

    def find_row(self, mid):
        return next((r for r in self.rows if r["id"] == mid), None)

    def update_header(self):
        r = self.find_row(self.cur_id) if self.cur_id else None
        if not r:
            self.lbl_title.configure(text="Yeni Mükellef")
            self.badge.configure(text="", bg=PAL["card"])
            self.lbl_borc.configure(text="")
            return
        self.lbl_title.configure(text=r["unvan"])
        if r["durum"] == "Açık":
            self.badge.configure(text="● AÇIK", bg=PAL["mint"], fg=PAL["mint_ink"])
        else:
            self.badge.configure(text="● KAPALI", bg=PAL["rose"], fg=PAL["rose_ink"])
        self.lbl_borc.configure(text=f"Kalan borç: {fmt_tl(r['borc'])}" if r["borc"] else "Borcu yok ✔",
                                fg=PAL["rose_ink"] if r["borc"] else PAL["mint_ink"])

    # ======================================================================
    #  Mükellef işlemleri
    # ======================================================================
    def new_mukellef(self):
        self.cur_id = None
        self.sf_general.to_top()
        for k, var in self.v.items():
            var.set("")
        self.v["tur"].set("Şahıs")
        self.v["durum"].set("Açık")
        self.v_efatura.set(False)
        self.v_earsiv.set(False)
        self.t_not.delete("1.0", "end")
        self.sync_kapanis()
        self.giris_clear()
        self.borc_clear()
        self.tv_g.delete(*self.tv_g.get_children())
        self.tv_b.delete(*self.tv_b.get_children())
        self.lbl_toplam.configure(text="")
        self._quiet = True
        self.tree.selection_set(())
        self._quiet = False
        self.update_header()

    def load_mukellef(self, mid):
        r = self.find_row(mid)
        if not r:
            return
        self.cur_id = mid
        self.sf_general.to_top()
        for k in ("unvan", "tur", "vkn", "tc", "vergi_dairesi", "telefon", "eposta", "durum"):
            self.v[k].set(r[k] or "")
        for k in ("acilis", "kapanis", "efatura_tarih", "earsiv_tarih"):
            self.v[k].set(fmt_date(r[k]))
        self.v_efatura.set(bool(r["efatura"]))
        self.v_earsiv.set(bool(r["earsiv"]))
        self.t_not.delete("1.0", "end")
        self.t_not.insert("1.0", r["notlar"] or "")
        self.sync_kapanis()
        self.update_header()
        self.giris_clear()
        self.borc_clear()
        self.load_giris()
        self.load_borc()

    def collect(self):
        v = {k: x.get().strip() for k, x in self.v.items()}
        if not v["unvan"]:
            messagebox.showwarning("Eksik bilgi", "Ünvan / Ad Soyad boş olamaz.")
            return None
        vkn, tc = re.sub(r"\s", "", v["vkn"]), re.sub(r"\s", "", v["tc"])
        if vkn and not (vkn.isdigit() and len(vkn) == 10):
            messagebox.showwarning("Hatalı numara", "Vergi Kimlik No 10 haneli rakamlardan oluşmalıdır.")
            return None
        if tc and not (tc.isdigit() and len(tc) == 11):
            messagebox.showwarning("Hatalı numara", "T.C. Kimlik No 11 haneli rakamlardan oluşmalıdır.")
            return None
        if vkn and not valid_vkn(vkn):
            if not messagebox.askyesno("Vergi No doğrulanamadı", "Bu Vergi Kimlik No algoritma kontrolünden geçmedi.\nYine de kaydedilsin mi?"):
                return None
        if tc and not valid_tc(tc):
            if not messagebox.askyesno("TC doğrulanamadı", "Bu TC Kimlik No algoritma kontrolünden geçmedi.\nYine de kaydedilsin mi?"):
                return None
        dates = {}
        for key, label in (("acilis", "Açılış"), ("kapanis", "Kapanış"), ("efatura_tarih", "e-Fatura başlangıç"),
                           ("earsiv_tarih", "e-Arşiv başlangıç")):
            try:
                dates[key] = parse_date(v[key])
            except ValueError:
                messagebox.showwarning("Hatalı tarih", f"{label} tarihi geçersiz. Örnek: 15.03.2024")
                return None
        if v["durum"] == "Açık":
            dates["kapanis"] = None
        elif not dates["kapanis"]:
            if not messagebox.askyesno("Kapanış tarihi yok", "Mükellefiyet 'Kapalı' ama kapanış tarihi girilmedi.\nYine de kaydedilsin mi?"):
                return None
        if dates["acilis"] and dates["kapanis"] and dates["kapanis"] < dates["acilis"]:
            messagebox.showwarning("Tarih hatası", "Kapanış tarihi, açılış tarihinden önce olamaz.")
            return None
        ef, ea = int(self.v_efatura.get()), int(self.v_earsiv.get())
        return dict(unvan=v["unvan"], tur=v["tur"], tc=tc, vkn=vkn, vergi_dairesi=v["vergi_dairesi"],
                    telefon=v["telefon"], eposta=v["eposta"], durum=v["durum"],
                    acilis=dates["acilis"], kapanis=dates["kapanis"],
                    efatura=ef, efatura_tarih=dates["efatura_tarih"] if ef else None,
                    earsiv=ea, earsiv_tarih=dates["earsiv_tarih"] if ea else None,
                    notlar=self.t_not.get("1.0", "end").strip())

    def save_mukellef(self):
        d = self.collect()
        if d is None:
            return
        new = self.cur_id is None
        self.cur_id = self.db.save_mukellef(d, self.cur_id)
        self.refresh_list(select_id=self.cur_id)
        self.load_mukellef(self.cur_id)
        self.flash("Mükellef eklendi ✔ Şimdi giriş bilgilerini ve borçlarını ekleyebilirsiniz." if new else "Kaydedildi ✔")

    def delete_mukellef(self):
        if not self.need_sel():
            return
        r = self.find_row(self.cur_id)
        if messagebox.askyesno("Silinsin mi?", f"'{r['unvan']}' ve ona ait tüm giriş bilgileri ile borç kayıtları silinecek.\nBu işlem geri alınamaz."):
            self.db.delete_mukellef(self.cur_id)
            self.refresh_list()
            self.new_mukellef()
            self.flash("Mükellef silindi.")

    # ======================================================================
    #  Giriş bilgileri
    # ======================================================================
    def load_giris(self):
        self.giris_rows = {r["id"]: r for r in self.db.list_giris(self.cur_id)}
        self.tv_g.delete(*self.tv_g.get_children())
        for gid, r in self.giris_rows.items():
            self.tv_g.insert("", "end", iid=str(gid), values=(r["kurum"], r["kullanici"], "••••••" if r["parola"] else "", r["ek"]))

    def on_giris_select(self, _=None):
        sel = self.tv_g.selection()
        if not sel:
            return
        self.cur_gid = int(sel[0])
        r = self.giris_rows[self.cur_gid]
        for k in self.g:
            self.g[k].set(r[k])
        self.e_parola.configure(show="•")

    def giris_clear(self):
        self.cur_gid = None
        for var in self.g.values():
            var.set("")
        self.e_parola.configure(show="•")
        if self.tv_g.selection():
            self.tv_g.selection_set(())

    def giris_save(self):
        if not self.need_sel():
            return
        data = {k: x.get().strip() for k, x in self.g.items()}
        if not data["kurum"]:
            messagebox.showwarning("Eksik bilgi", "Kurum / sistem adını yazın veya listeden seçin.")
            return
        data["parola"] = self.g["parola"].get()  # parolada boşluk korunur
        gid = self.db.save_giris(self.cur_id, data, self.cur_gid)
        self.load_giris()
        self.tv_g.selection_set(str(gid))
        self.flash("Giriş bilgisi kaydedildi ✔ (şifreli)")

    def giris_delete(self):
        if self.cur_gid is None:
            messagebox.showinfo("Seçim yok", "Silmek için listeden bir kayıt seçin.")
            return
        if messagebox.askyesno("Silinsin mi?", "Seçili giriş bilgisi silinecek."):
            self.db.delete_giris(self.cur_gid)
            self.giris_clear()
            self.load_giris()

    # ======================================================================
    #  Borçlar
    # ======================================================================
    def load_borc(self):
        self.borc_rows = {r["id"]: r for r in self.db.list_borc(self.cur_id)}
        self.tv_b.delete(*self.tv_b.get_children())
        bugun = date.today().isoformat()
        kalan = odenen = 0
        for bid, r in self.borc_rows.items():
            if r["odendi"]:
                tag, durum = "odendi", "Ödendi"
                odenen += r["tutar"]
            else:
                kalan += r["tutar"]
                gecikti = bool(r["vade"]) and r["vade"] < bugun
                tag, durum = ("gecikti", "Gecikti") if gecikti else ("", "Bekliyor")
            self.tv_b.insert("", "end", iid=str(bid), tags=(tag,) if tag else (), values=(
                r["tur"], fmt_tl(r["tutar"]), fmt_date(r["vade"]), r["aciklama"], durum))
        self.lbl_toplam.configure(text=f"Kalan borç: {fmt_tl(kalan)}     Ödenen: {fmt_tl(odenen)}")

    def after_borc_change(self):
        self.refresh_list(select_id=self.cur_id)
        self.update_header()
        self.load_borc()

    def on_borc_select(self, _=None):
        sel = self.tv_b.selection()
        if not sel:
            return
        self.cur_bid = int(sel[0])
        r = self.borc_rows[self.cur_bid]
        self.b["tur"].set(r["tur"])
        self.b["tutar"].set(fmt_tl(r["tutar"]).replace(" ₺", ""))
        self.b["vade"].set(fmt_date(r["vade"]))
        self.b["aciklama"].set(r["aciklama"] or "")

    def borc_clear(self):
        self.cur_bid = None
        for var in self.b.values():
            var.set("")
        if self.tv_b.selection():
            self.tv_b.selection_set(())

    def borc_save(self):
        if not self.need_sel():
            return
        tur = self.b["tur"].get().strip()
        if not tur:
            messagebox.showwarning("Eksik bilgi", "Borç türünü yazın veya seçin.")
            return
        try:
            tutar = parse_tl(self.b["tutar"].get())
        except ValueError:
            messagebox.showwarning("Hatalı tutar", "Tutarı rakamla girin. Örnek: 1.250,75")
            return
        try:
            vade = parse_date(self.b["vade"].get())
        except ValueError:
            messagebox.showwarning("Hatalı tarih", "Vade tarihi geçersiz. Örnek: 26.12.2026")
            return
        bid = self.db.save_borc(self.cur_id, dict(tur=tur, tutar=tutar, vade=vade,
                                                  aciklama=self.b["aciklama"].get().strip()), self.cur_bid)
        self.after_borc_change()
        self.borc_clear()
        self.flash("Borç kaydedildi ✔")

    def borc_toggle(self):
        if self.cur_bid is None:
            messagebox.showinfo("Seçim yok", "Listeden bir borç seçin.")
            return
        r = self.borc_rows[self.cur_bid]
        self.db.set_odendi(self.cur_bid, not r["odendi"])
        self.after_borc_change()
        self.borc_clear()

    def borc_delete(self):
        if self.cur_bid is None:
            messagebox.showinfo("Seçim yok", "Silmek için listeden bir borç seçin.")
            return
        if messagebox.askyesno("Silinsin mi?", "Seçili borç kaydı silinecek."):
            self.db.delete_borc(self.cur_bid)
            self.after_borc_change()
            self.borc_clear()

    # ======================================================================
    #  Genel işlemler
    # ======================================================================
    def backup(self):
        path = filedialog.asksaveasfilename(
            title="Yedek dosyasını kaydet", defaultextension=".db",
            initialfile=f"mukellef_yedek_{date.today():%Y%m%d}.db", filetypes=[("Veritabanı", "*.db")])
        if not path:
            return
        try:
            if Path(path).resolve() == DB_PATH.resolve():
                messagebox.showwarning("Yedek", "Yedeği, çalışan veritabanının üzerine kaydedemezsiniz.")
                return
            self.db.backup(path)
        except (sqlite3.Error, OSError) as e:
            messagebox.showerror("Yedek alınamadı", str(e))
            return
        self.flash("Yedek alındı ✔ (şifreli veriler ana parolanızla açılır)")

    def import_csv(self):
        path = filedialog.askopenfilename(title="İçe aktarılacak liste (CSV)",
                                          filetypes=[("CSV dosyası", "*.csv"), ("Tüm dosyalar", "*.*")])
        if not path:
            return
        try:
            rows = read_import_file(path)
        except Exception as e:
            messagebox.showerror("Okunamadı", f"Dosya okunamadı:\n{e}")
            return
        year = None
        if any(PARTIAL_DATE.fullmatch(r.get("kapanis", "")) for r in rows):
            year = simpledialog.askinteger(
                "Kapanış yılı", "Listedeki kapanış tarihlerinde yıl yazmıyor (ör. 31.03).\nHangi yıl olarak kaydedilsin?",
                parent=self.root, initialvalue=date.today().year, minvalue=2000, maxvalue=2100)
            if year is None:
                return
        added, skipped = self.db.import_rows(rows, year)
        self.refresh_list(select_id=self.cur_id)
        messagebox.showinfo("İçe aktarma tamam", f"{added} mükellef eklendi.\n{skipped} kayıt (aynı Vergi No / TC zaten var) atlandı.")

    def change_pw(self):
        old = simpledialog.askstring("Ana parola", "Mevcut ana parola:", show="•", parent=self.root)
        if old is None:
            return
        salt_ok = self.db.unlock(old)
        if not salt_ok:
            messagebox.showerror("Hata", "Mevcut parola yanlış.")
            return
        new = simpledialog.askstring("Ana parola", "Yeni ana parola (en az 6 karakter):", show="•", parent=self.root)
        if new is None:
            return
        if len(new) < 6:
            messagebox.showwarning("Kısa parola", "Parola en az 6 karakter olmalı.")
            return
        if new != simpledialog.askstring("Ana parola", "Yeni parolayı tekrar girin:", show="•", parent=self.root):
            messagebox.showwarning("Uyuşmuyor", "Parolalar aynı değil.")
            return
        try:
            self.db.change_password(new)
        except (ValueError, sqlite3.Error) as e:
            messagebox.showerror("Hata", f"Parola değiştirilemedi, kayıtlarda değişiklik yapılmadı.\n{e}")
            return
        self.flash("Ana parola değiştirildi ✔")

    def on_close(self):
        try:
            self.db.con.close()
        finally:
            self.root.destroy()


def main():
    if tk is None:
        try:
            print("Tkinter bulunamadı. Python'u python.org'dan kurarsanız Tkinter otomatik gelir.")
        except Exception:
            pass
        sys.exit(1)
    if sys.platform.startswith("win"):  # yüksek DPI'lı ekranlarda bulanıklığı önler
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass
    root = tk.Tk()

    def on_error(exc, val, tb):  # --noconsole .exe'de hatalar sessizce kaybolmasın
        messagebox.showerror("Beklenmeyen hata", f"{exc.__name__}: {val}")
    root.report_callback_exception = on_error

    try:
        db = DB(DB_PATH)
    except (sqlite3.Error, OSError) as e:
        root.withdraw()
        messagebox.showerror("Veritabanı açılamadı", f"{DB_PATH}\n\n{e}")
        return
    App(root, db)
    root.mainloop()


if __name__ == "__main__":
    main()
