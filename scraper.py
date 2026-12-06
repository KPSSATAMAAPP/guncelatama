# -*- coding: utf-8 -*-
"""
Kamu Atama ve İlan Takip Botu
Kaynaklar:
  - https://kamuilan.sbb.gov.tr/
  - https://www.resmigazete.gov.tr/
  - https://kariyerkapisi.gov.tr/isealim

Çıkarılan Koşullar:
  - Öğrenim düzeyi (Ortaöğretim / Ön Lisans / Lisans)
  - KPSS puan türü ve taban puanı (P3, P93, P94 vb. veya KPSS'siz)
  - Gerekli sertifikalar (Bilgisayar, SRC, Özel Güvenlik, Hijyen, YDS vb.)
  - Gerekli ehliyet sınıfı (A, B, C, CE, D, DE vb.)
  - Tecrübe / deneyim şartları (yıl ve detay)
"""

import hashlib
import json
import re
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from urllib.parse import urljoin

import requests
import urllib3
from lxml import html as lxml_html

try:
    from playwright.sync_api import sync_playwright
    PLAYWRIGHT_AVAILABLE = True
except ImportError:
    PLAYWRIGHT_AVAILABLE = False

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

TR_TZ = timezone(timedelta(hours=3))
OUTPUT_FILE = Path("ilanlar.json")

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "tr-TR,tr;q=0.9,en-US;q=0.8,en;q=0.7",
}

RG_KEYWORDS = (
    "personel", "memur", "sözleşmeli", "sozlesmeli", "işçi", "isci",
    "kpss", "uzman yardımcısı", "müfettiş", "mufettis", "denetçi",
    "denetci", "öğretim üyesi", "öğretim görevlisi", "akademik", "bilişim personeli",
    "mühendis", "muhendis", "tekniker", "büro personeli", "destek personeli",
    "avukat", "hemşire", "hemsire", "sağlık personeli", "giriş sınavı",
    "atama", "kadro", "istihdam", "araştırma görevlisi",
    "koruma ve güvenlik", "zabıt katibi", "mübaşir", "infaz", "şoför"
)

RG_EXCLUDE = (
    "ihale", "mal alım", "hizmet alım", "yapım işi", "satış ilanı",
    "artırma", "icra müdürlüğü", "tebligat", "kamulaştırma", "gayrimenkul"
)

CERTIFICATE_PATTERNS = [
    ("Bilgisayar İşletmenliği (MEB)", r"bilgisayar\s+işletmen|bilgisayar\s+sertifika|meb\s+onaylı\s+bilgisayar"),
    ("Özel Güvenlik Kimlik Kartı", r"özel\s+güvenlik\s+(?:görevlisi\s+)?kimlik\s+kart|silahlı\s+özel\s+güvenlik|silahsız\s+özel\s+güvenlik|5188"),
    ("SRC Belgesi", r"\bsrc\s*[1-5]?\b|src\s+belge"),
    ("Psikoteknik Belgesi", r"psikoteknik"),
    ("Hijyen Sertifikası", r"hijyen\s+(?:eğitimi|sertifika|belge)"),
    ("İlk Yardım Sertifikası", r"ilk\s*yardım\s+(?:sertifika|belge)"),
    ("YDS / YÖKDİL", r"\byds\b|\byökdil\b|yabancı\s+dil\s+(?:puan|belge|sınav)"),
    ("Mesleki Yeterlilik (MYK)", r"mesleki\s+yeterlilik|\bmyk\b|ustalık\s+belge|kalfalık\s+belge"),
    ("İş Sağlığı ve Güvenliği (İSG)", r"iş\s+sağlığı\s+ve\s+güvenliği|\bisg\b|a\s+sınıfı\s+iş\s+güvenliği"),
    ("Kalorifer Ateşçisi Belgesi", r"kalorifer\s+ateşçi|doğalgaz\s+yakıtlı\s+kalorifer"),
    ("Daktilo / Klavye Sertifikası", r"daktilo|klavye\s+uygulama|f\s+klavye|q\s+klavye"),
    ("Aşçılık / Mutfak Belgesi", r"aşçılık\s+(?:sertifika|belge|ustalık)"),
    ("İş Makinesi Operatörlüğü (G)", r"operatörlük\s+belge|iş\s+makinesi\s+operatör"),
    ("Dalgıç / Cankurtaran Belgesi", r"cankurtaran|balıkadam|dalgıç\s+belge"),
]

TURKISH_CITIES = [
    "Adana", "Adıyaman", "Afyonkarahisar", "Ağrı", "Aksaray", "Amasya", "Ankara",
    "Antalya", "Ardahan", "Artvin", "Aydın", "Balıkesir", "Bartın", "Batman",
    "Bayburt", "Bilecik", "Bingöl", "Bitlis", "Bolu", "Burdur", "Bursa",
    "Çanakkale", "Çankırı", "Çorum", "Denizli", "Diyarbakır", "Düzce", "Edirne",
    "Elazığ", "Erzincan", "Erzurum", "Eskişehir", "Gaziantep", "Giresun",
    "Gümüşhane", "Hakkari", "Hatay", "Iğdır", "Isparta", "İstanbul", "İzmir",
    "Kahramanmaraş", "Karabük", "Karaman", "Kars", "Kastamonu", "Kayseri",
    "Kırıkkale", "Kırklareli", "Kırşehir", "Kilis", "Kocaeli", "Konya", "Kütahya",
    "Malatya", "Manisa", "Mardin", "Mersin", "Muğla", "Muş", "Nevşehir", "Niğde",
    "Ordu", "Osmaniye", "Rize", "Sakarya", "Samsun", "Siirt", "Sinop", "Sivas",
    "Şanlıurfa", "Şırnak", "Tekirdağ", "Tokat", "Trabzon", "Tunceli", "Uşak",
    "Van", "Yalova", "Yozgat", "Zonguldak"
]


def tr_lower(text: str) -> str:
    if not text:
        return ""
    return (
        text.replace("İ", "i")
        .replace("I", "ı")
        .replace("Ğ", "ğ")
        .replace("Ü", "ü")
        .replace("Ş", "ş")
        .replace("Ö", "ö")
        .replace("Ç", "ç")
        .lower()
    )


def clean_text(text: str) -> str:
    return re.sub(r"\s+", " ", text or "").strip()


def clean_multiline(text: str) -> str:
    if not text:
        return ""
    lines = [clean_text(line) for line in text.splitlines()]
    return "\n".join(line for line in lines if line)


def make_id(source: str, url: str, title: str) -> str:
    raw = f"{source}|{url}|{tr_lower(title)}".encode("utf-8", errors="ignore")
    return f"{source}_{hashlib.md5(raw).hexdigest()[:12]}"


def normalize_date(raw: str) -> str:
    if not raw:
        return ""
    s = str(raw).strip()
    m_iso = re.search(r"(\d{4})-(\d{2})-(\d{2})", s)
    if m_iso:
        return f"{m_iso.group(3)}.{m_iso.group(2)}.{m_iso.group(1)}"
    m_tr = re.search(r"(\d{1,2})[./-](\d{1,2})[./-](\d{4})", s)
    if m_tr:
        return f"{int(m_tr.group(1)):02d}.{int(m_tr.group(2)):02d}.{m_tr.group(3)}"
    return ""


def parse_tr_date(date_str: str) -> Optional[datetime]:
    norm = normalize_date(date_str)
    if not norm:
        return None
    try:
        return datetime.strptime(norm, "%d.%m.%Y").replace(tzinfo=TR_TZ)
    except ValueError:
        return None


def extract_dates(text: str) -> List[str]:
    out = []
    for d in re.findall(r"\b\d{1,2}[./-]\d{1,2}[./-]\d{4}\b", text or ""):
        n = normalize_date(d)
        if n and n not in out:
            out.append(n)
    return out


def guess_institution(title: str, fallback: str = "Kamu Kurumu") -> str:
    if not title:
        return fallback
    m = re.search(
        r"^(.+?(?:Bakanlığı|Başkanlığı|Genel Müdürlüğü|Müdürlüğü|Üniversitesi|Belediyesi|"
        r"Kurumu|Kurulu|Valiliği|Kaymakamlığı|Enstitüsü|Ajansı|Hastanesi|Komutanlığı))",
        title,
        re.IGNORECASE,
    )
    if m and len(m.group(1)) <= 115:
        return clean_text(m.group(1))
    parts = re.split(r"\s[-–:|]\s", title)
    if len(parts) > 1 and 4 <= len(parts[0]) <= 95:
        return clean_text(parts[0])
    return fallback


def extract_conditions(title: str, detail: str, institution: str) -> Dict[str, Any]:
    """İlan metninden KPSS, öğrenim, sertifika, ehliyet ve tecrübe şartlarını ayrıştırır."""
    full = f"{title}\n{institution}\n{detail}"
    low = tr_lower(full)

    # 1. Öğrenim düzeyi (Ortaöğretim, Ön Lisans, Lisans)
    education = []
    if re.search(r"ortaöğretim|\blise\b|lise\s+mezun|p94", low):
        education.append("ortaogretim")
    if re.search(r"ön\s?lisans|onlisans|meslek\s+yüksekokul|p93", low):
        education.append("onlisans")
    if re.search(r"(?<!ön\s)(?<!ön)\blisans\b|fakülte|4\s+yıllık|\bp3\b|\bp[1-9]\b", low):
        education.append("lisans")
    if re.search(r"yüksek\s+lisans|doktora|akademik|öğretim\s+üyesi", low):
        education.append("yukseklisans")
    if not education:
        education.append("genel")

    # 2. KPSS alanı / puan türü ve taban puan
    no_kpss = bool(re.search(r"kpss\s+şartı\s+aranmaksızın|kpss'?siz|kpss\s+puanı\s+aranmaksızın|kpss\s+olmadan", low))
    kpss_types = sorted(set(re.findall(r"\bP\d{1,2}\b", full.upper())))
    min_kpss = None
    if not no_kpss:
        kpss_vals = []
        for m in re.finditer(
            r"kpss(?:\s*p\d{1,2})?(?:\s*(?:puan\s+türünden|türünden|en\s+az|taban\s+puanı?|puanı?)?)\s*[:\-]?\s*(?:en\s+az\s+)?\b([5-9]\d)\b",
            low,
        ):
            v = int(m.group(1))
            if 50 <= v <= 95:
                kpss_vals.append(v)
        if not kpss_vals:
            for m in re.finditer(r"taban\s+puan[^0-9]{0,15}\b([5-9]\d)\b", low):
                v = int(m.group(1))
                if 50 <= v <= 95:
                    kpss_vals.append(v)
        if kpss_vals:
            min_kpss = min(kpss_vals)

    if no_kpss:
        kpss_summary = "KPSS Şartı Yok"
    else:
        parts = []
        if kpss_types:
            parts.append(", ".join(kpss_types[:4]))
        if min_kpss:
            parts.append(f"En az {min_kpss} puan")
        kpss_summary = " • ".join(parts) if parts else "İlanda belirtilen KPSS puanı"

    # 3. Gerekli Sertifikalar
    certificates = [label for label, pat in CERTIFICATE_PATTERNS if re.search(pat, low)]
    if not certificates and re.search(r"sertifika|mesleki\s+belge|yetki\s+belgesi", low):
        certificates.append("Özel Sertifika / Belge (İlan Metnine Bakınız)")

    # 4. Gerekli Ehliyet
    driver_classes = []
    for m in re.finditer(
        r"\b(a1|a2|a|b1|be|b|c1e|c1|ce|c|d1e|d1|de|d|e|f|g)\s*(?:veya\s*(a1|a2|a|b|c|ce|d|de|e)\s*)?sınıfı\s*(?:sürücü\s+belgesi|ehliyet)",
        low,
    ):
        for g in m.groups():
            if g and g.upper() not in driver_classes:
                driver_classes.append(g.upper())
    if not driver_classes:
        for m in re.finditer(r"(?:sürücü\s+belgesi|ehliyet)[^.\n]{0,30}\b(a2|b|c|ce|d|de|e)\s*sınıfı", low):
            cls = m.group(1).upper()
            if cls not in driver_classes:
                driver_classes.append(cls)

    no_driver_neg = bool(re.search(r"(?:ehliyet|sürücü\s+belgesi)[^.\n]{0,35}(?:aranmamakta|aranmaz|aranmaksızın|gerekmemekte|gerekmez|şartı\s+yok)", low))
    requires_driver = (not no_driver_neg) and bool(driver_classes or re.search(r"ehliyet|sürücü\s+belgesi", low))
    if not requires_driver:
        driver_classes = []
        driver_summary = "Ehliyet Şartı Yok"
    elif driver_classes:
        driver_summary = f"{', '.join(driver_classes)} Sınıfı Ehliyet"
    else:
        driver_summary = "Sürücü Belgesi Gerekli (Detaya Bakınız)"

    # 5. Tecrübe / Deneyim Şartı
    no_exp_neg = bool(re.search(r"(?:tecrübe|deneyim)[^.\n]{0,40}(?:aranmamakta|aranmaz|aranmaksızın|gerekmemekte|gerekmez|şartı\s+yok)", low))
    exp_years = None
    if not no_exp_neg:
        m_exp = re.search(
            r"(?:en\s+az\s+)?(\d{1,2})\s*(?:\(\w+\)\s*)?yıl\s*(?:mesleki\s+|iş\s+|alanında\s+)?(?:tecrübe|deneyim|çalışmış|hizmet)",
            low,
        )
        if m_exp:
            val = int(m_exp.group(1))
            if 1 <= val <= 20:
                exp_years = val
    requires_experience = (not no_exp_neg) and bool(
        exp_years is not None
        or re.search(r"tecrübe\s+şart|deneyim\s+şart|iş\s+tecrübe|mesleki\s+deneyim|sgk\s+hizmet\s+dökümü|belgelendirmek\s+kaydıyla\s+çalış", low)
    )
    if exp_years:
        exp_summary = f"En az {exp_years} yıl tecrübe"
    elif requires_experience:
        exp_summary = "Tecrübe / SGK Hizmet Şartı Var"
    else:
        exp_summary = "Tecrübe Şartı Yok"

    # Ek bilgiler: Yaş, Kontenjan, Şehir, Mülakat
    max_age = None
    age_m = re.search(r"(\d{2})\s*yaşını\s*doldurmamış|en\s+fazla\s+(\d{2})\s*yaş|(\d{2})\s*yaş\s*sınır", low)
    if age_m:
        for grp in age_m.groups():
            if grp and 20 <= int(grp) <= 50:
                max_age = int(grp)
                break

    quota_m = re.search(
        r"\b(\d{1,5})\s*(?:adet\s+)?(?:sözleşmeli\s+|daimi\s+|sürekli\s+)?(?:personel|memur|işçi|kadro|kişi|uzman|mühendis|hemşire|büro|destek|şoför)",
        low,
    )
    quota = int(quota_m.group(1)) if quota_m else None

    cities = []
    for city in TURKISH_CITIES:
        c_low = tr_lower(city)
        if re.search(rf"(?<![a-zçğıöşü]){re.escape(c_low)}(?![a-zçğıöşü])", low):
            cities.append(city)
    if re.search(r"81\s+il|türkiye\s+geneli|tüm\s+iller|taşra\s+teşkilatı", low) and not cities:
        cities.append("Türkiye Geneli")
    if not cities:
        cities.append("Belirtilmemiş")

    has_interview = bool(re.search(r"mülakat|sözlü\s+sınav|uygulamalı\s+sınav", low))
    no_interview = bool(re.search(r"mülakatsız|sözlü\s+sınav\s+yapılmaksızın", low)) or (not has_interview)

    return {
        "education": education,
        "minKpss": min_kpss,
        "kpssTypes": kpss_types,
        "noKpss": no_kpss,
        "kpssSummary": kpss_summary,
        "certificates": certificates,
        "requiresCertificate": bool(certificates),
        "driverClasses": driver_classes,
        "requiresDriver": requires_driver,
        "driverSummary": driver_summary,
        "experienceYears": exp_years,
        "requiresExperience": requires_experience,
        "experienceSummary": exp_summary,
        "maxAge": max_age,
        "quota": quota,
        "cities": cities[:6],
        "noInterview": no_interview,
    }


def build_record(
    source: str,
    source_name: str,
    title: str,
    url: str,
    institution: str = "",
    publish_date: str = "",
    deadline: str = "",
    detail: str = "",
) -> Dict[str, Any]:
    title_c = clean_text(title)
    inst_c = clean_text(institution) or guess_institution(title_c, source_name)
    detail_c = clean_multiline(detail) or title_c
    dates = extract_dates(f"{title_c} {publish_date} {deadline} {detail_c[:900]}")

    pub_norm = normalize_date(publish_date) or (dates[0] if dates else datetime.now(TR_TZ).strftime("%d.%m.%Y"))
    dead_norm = normalize_date(deadline)
    if not dead_norm and len(dates) >= 2:
        valid = [(d, parse_tr_date(d)) for d in dates if parse_tr_date(d)]
        if valid:
            valid.sort(key=lambda x: x[1])
            if valid[-1][0] != pub_norm:
                dead_norm = valid[-1][0]

    cond = extract_conditions(title_c, detail_c, inst_c)
    return {
        "id": make_id(source, url, title_c),
        "source": source,
        "sourceName": source_name,
        "title": title_c,
        "institution": inst_c,
        "url": url,
        "publishDate": pub_norm,
        "deadline": dead_norm,
        "detail": detail_c[:5500],
        **cond,
    }


def fetch_html(url: str, timeout: int = 16) -> str:
    resp = requests.get(url, headers=HEADERS, timeout=timeout, verify=False)
    resp.raise_for_status()
    if "charset=" not in resp.headers.get("content-type", "").lower():
        raw = resp.content
        for enc in ("utf-8", "windows-1254", "iso-8859-9"):
            try:
                return raw.decode(enc)
            except UnicodeDecodeError:
                continue
    return resp.text


def extract_clean_body_text(html_str: str) -> str:
    if not html_str or not html_str.strip():
        return ""
    try:
        doc = lxml_html.fromstring(html_str)
    except Exception:
        return ""
    for bad in doc.xpath("//script | //style | //noscript | //nav | //header | //footer | //aside"):
        p = bad.getparent()
        if p is not None:
            p.remove(bad)
    targets = doc.xpath("//main | //article | //*[@id='content'] | //*[contains(@class,'ilan-detay')] | //*[contains(@class,'content')]")
    node = targets[0] if targets else doc
    return clean_multiline("\n".join(node.itertext()))[:5500]


def fetch_detail_text(url: str) -> str:
    if not url:
        return ""
    if url.lower().endswith(".pdf"):
        return "Bu ilan resmi PDF formatındadır. Tüm belge ve özel şartları görmek için orijinal ilanı açabilirsiniz."
    try:
        text = extract_clean_body_text(fetch_html(url, timeout=14))
        return text if len(text) > 40 else ""
    except Exception:
        return ""


def parse_resmi_gazete_html(html_str: str, page_url: str, fetch_details: bool = True, max_items: int = 20) -> List[Dict[str, Any]]:
    if not html_str or not html_str.strip():
        return []
    doc = lxml_html.fromstring(html_str)
    items: List[Dict[str, Any]] = []
    seen = set()
    m_date = re.search(r"(\d{4})(\d{2})(\d{2})", page_url)
    page_date = (
        f"{m_date.group(3)}.{m_date.group(2)}.{m_date.group(1)}"
        if m_date
        else datetime.now(TR_TZ).strftime("%d.%m.%Y")
    )

    for a in doc.xpath("//a[@href]"):
        title = clean_text(" ".join(a.itertext()))
        href = (a.get("href") or "").strip()
        if len(title) < 14 or href.startswith(("javascript:", "#", "mailto:")):
            continue
        low_t = tr_lower(title)
        if any(ex in low_t for ex in RG_EXCLUDE):
            continue
        if not any(k in low_t for k in RG_KEYWORDS):
            continue
        full_url = urljoin(page_url, href)
        if full_url in seen:
            continue
        seen.add(full_url)
        detail = fetch_detail_text(full_url) if (fetch_details and len(items) < 12) else title
        items.append(
            build_record(
                source="resmigazete",
                source_name="Resmi Gazete",
                title=title,
                url=full_url,
                publish_date=page_date,
                detail=detail or title,
            )
        )
        if len(items) >= max_items:
            break
    return items


def parse_sbb_html(html_str: str, base_url: str = "https://kamuilan.sbb.gov.tr/", fetch_details: bool = True, max_items: int = 25) -> List[Dict[str, Any]]:
    if not html_str or not html_str.strip():
        return []
    doc = lxml_html.fromstring(html_str)
    items: List[Dict[str, Any]] = []
    seen = set()

    for a in doc.xpath("//a[@href]"):
        title = clean_text(" ".join(a.itertext()))
        href = (a.get("href") or "").strip()
        if len(title) < 10 or href.startswith(("javascript:", "#")):
            continue
        if not any(k in href.lower() for k in ("ilandetay", "ilan", "detay", "id=")):
            continue
        full_url = urljoin(base_url, href)
        if full_url in seen:
            continue
        seen.add(full_url)
        container = a.getparent()
        while container is not None and container.tag not in ("tr", "li", "article", "div"):
            container = container.getparent()
        row_text = clean_text(" ".join(container.itertext())) if container is not None else title
        dates = extract_dates(row_text)
        detail = fetch_detail_text(full_url) if (fetch_details and len(items) < 12) else row_text
        items.append(
            build_record(
                source="kamuilan",
                source_name="Kamu İlan (SBB)",
                title=title,
                url=full_url,
                publish_date=dates[0] if dates else "",
                deadline=dates[1] if len(dates) >= 2 else "",
                detail=detail or row_text,
            )
        )
        if len(items) >= max_items:
            break
    return items


def parse_kariyer_json(payload: Any, base_url: str = "https://kariyerkapisi.gov.tr/isealim") -> List[Dict[str, Any]]:
    rows: List[Dict[str, Any]] = []
    if isinstance(payload, list):
        rows = [x for x in payload if isinstance(x, dict)]
    elif isinstance(payload, dict):
        for k in ("data", "items", "list", "ilanlar", "results", "value", "records"):
            if isinstance(payload.get(k), list):
                rows.extend([x for x in payload[k] if isinstance(x, dict)])

    items: List[Dict[str, Any]] = []
    seen = set()
    for obj in rows:
        title = clean_text(
            str(
                obj.get("baslik")
                or obj.get("ilanBaslik")
                or obj.get("title")
                or obj.get("adi")
                or obj.get("ilanAdi")
                or obj.get("pozisyon")
                or ""
            )
        )
        if len(title) < 5:
            continue
        inst = clean_text(str(obj.get("kurumAdi") or obj.get("kurum") or obj.get("institution") or ""))
        ilan_id = obj.get("id") or obj.get("ilanId") or obj.get("kod")
        raw_url = obj.get("url") or obj.get("link") or obj.get("detayUrl")
        if raw_url and isinstance(raw_url, str):
            full_url = urljoin(base_url, raw_url)
        elif ilan_id:
            full_url = f"https://isealimkariyerkapisi.cbiko.gov.tr/isealim/ilanDetay?id={ilan_id}"
        else:
            full_url = base_url

        key = f"{full_url}|{tr_lower(title)}"
        if key in seen:
            continue
        seen.add(key)
        desc = str(obj.get("aciklama") or obj.get("ozet") or obj.get("detay") or title)
        items.append(
            build_record(
                source="kariyer",
                source_name="Kariyer Kapısı",
                title=title,
                url=full_url,
                institution=inst,
                publish_date=str(obj.get("baslangicTarihi") or obj.get("ilanTarihi") or ""),
                deadline=str(obj.get("bitisTarihi") or obj.get("sonBasvuruTarihi") or ""),
                detail=desc,
            )
        )
    return items


def parse_kariyer_html(html_str: str, base_url: str = "https://kariyerkapisi.gov.tr/isealim", max_items: int = 25) -> List[Dict[str, Any]]:
    if not html_str or not html_str.strip():
        return []
    doc = lxml_html.fromstring(html_str)
    items: List[Dict[str, Any]] = []
    seen = set()
    for a in doc.xpath("//a[@href]"):
        title = clean_text(" ".join(a.itertext()))
        href = (a.get("href") or "").strip()
        if len(title) < 10 or href.startswith(("#", "javascript:", "mailto:")):
            continue
        combined = tr_lower(f"{href} {title}")
        if not any(k in combined for k in ("ilan", "isealim", "alım", "personel", "memur", "uzman", "sözleşmeli", "kadro")):
            continue
        full_url = urljoin(base_url, href)
        key = f"{full_url}|{tr_lower(title)}"
        if key in seen:
            continue
        seen.add(key)
        container = a.getparent()
        while container is not None and container.tag not in ("article", "div", "li", "tr"):
            container = container.getparent()
        card_text = clean_text(" ".join(container.itertext())) if container is not None else title
        dates = extract_dates(card_text)
        items.append(
            build_record(
                source="kariyer",
                source_name="Kariyer Kapısı",
                title=title,
                url=full_url,
                publish_date=dates[0] if dates else "",
                deadline=dates[1] if len(dates) >= 2 else "",
                detail=card_text,
            )
        )
        if len(items) >= max_items:
            break
    return items


def scrape_resmi_gazete(diag: Dict[str, Any]) -> List[Dict[str, Any]]:
    t0 = time.perf_counter()
    today = datetime.now(TR_TZ)
    urls = ["https://www.resmigazete.gov.tr/"]
    for delta in range(0, 3):
        d = today - timedelta(days=delta)
        urls.append(
            f"https://www.resmigazete.gov.tr/ilanlar/eskiilanlar/{d.year}/{d.month:02d}/{d.strftime('%Y%m%d')}-4.htm"
        )
    all_items: List[Dict[str, Any]] = []
    seen = set()
    for u in urls:
        try:
            for it in parse_resmi_gazete_html(fetch_html(u, timeout=15), u, fetch_details=True, max_items=15):
                if it["id"] not in seen:
                    seen.add(it["id"])
                    all_items.append(it)
        except Exception as e:
            print(f"Resmi Gazete uyarı ({u}): {e}")
    diag["resmigazete"] = {"count": len(all_items), "ms": int((time.perf_counter() - t0) * 1000)}
    return all_items[:25]


def scrape_sbb_and_kariyer(diag: Dict[str, Any]) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]]]:
    sbb_items: List[Dict[str, Any]] = []
    kk_items: List[Dict[str, Any]] = []

    t_sbb = time.perf_counter()
    try:
        sbb_items = parse_sbb_html(fetch_html("https://kamuilan.sbb.gov.tr/", timeout=15), fetch_details=True, max_items=25)
    except Exception as e:
        print(f"SBB HTTP uyarı: {e}")

    t_kk = time.perf_counter()
    if PLAYWRIGHT_AVAILABLE:
        try:
            with sync_playwright() as p:
                browser = p.chromium.launch(
                    headless=True,
                    args=["--no-sandbox", "--disable-blink-features=AutomationControlled"],
                )
                context = browser.new_context(
                    user_agent=HEADERS["User-Agent"],
                    locale="tr-TR",
                    timezone_id="Europe/Istanbul",
                    ignore_https_errors=True,
                    viewport={"width": 1366, "height": 900},
                )
                page = context.new_page()

                if not sbb_items:
                    try:
                        page.goto("https://kamuilan.sbb.gov.tr/", wait_until="domcontentloaded", timeout=30000)
                        page.wait_for_timeout(3500)
                        sbb_items = parse_sbb_html(page.content(), fetch_details=True, max_items=25)
                    except Exception as e:
                        print(f"SBB tarayıcı uyarı: {e}")

                captured_json: List[Any] = []

                def on_resp(resp):
                    try:
                        if "application/json" in resp.headers.get("content-type", "") and resp.status == 200:
                            captured_json.append(resp.json())
                    except Exception:
                        pass

                page.on("response", on_resp)
                try:
                    page.goto("https://kariyerkapisi.gov.tr/isealim", wait_until="domcontentloaded", timeout=35000)
                    try:
                        page.wait_for_load_state("networkidle", timeout=10000)
                    except Exception:
                        pass
                    page.wait_for_timeout(5000)
                    seen_kk = set()
                    for payload in captured_json:
                        for it in parse_kariyer_json(payload):
                            if it["id"] not in seen_kk:
                                seen_kk.add(it["id"])
                                kk_items.append(it)
                    if not kk_items:
                        kk_items = parse_kariyer_html(page.content(), page.url, max_items=25)
                except Exception as e:
                    print(f"Kariyer Kapısı tarayıcı uyarı: {e}")

                browser.close()
        except Exception as e:
            print(f"Playwright uyarı: {e}")

    if not kk_items:
        try:
            kk_items = parse_kariyer_html(fetch_html("https://kariyerkapisi.gov.tr/isealim", timeout=15), max_items=25)
        except Exception as e:
            print(f"Kariyer Kapısı HTTP yedek uyarı: {e}")

    diag["kamuilan"] = {"count": len(sbb_items), "ms": int((time.perf_counter() - t_sbb) * 1000)}
    diag["kariyer"] = {"count": len(kk_items), "ms": int((time.perf_counter() - t_kk) * 1000)}
    return sbb_items, kk_items


def merge_with_existing(new_items: List[Dict[str, Any]], output_path: Path = OUTPUT_FILE) -> List[Dict[str, Any]]:
    existing: List[Dict[str, Any]] = []
    if output_path.exists():
        try:
            existing = json.loads(output_path.read_text(encoding="utf-8")).get("items", [])
        except Exception:
            existing = []

    now = datetime.now(TR_TZ)
    active_sources = {it["source"] for it in new_items}
    merged: Dict[str, Dict[str, Any]] = {it["id"]: it for it in new_items}

    for old in existing:
        oid = old.get("id")
        if not oid or oid in merged:
            continue
        dead_dt = parse_tr_date(old.get("deadline", ""))
        if dead_dt and (now - dead_dt).days > 3:
            continue
        if old.get("source") not in active_sources:
            merged[oid] = old

    result = list(merged.values())
    result.sort(key=lambda x: (parse_tr_date(x.get("publishDate", "")) or datetime(2000, 1, 1, tzinfo=TR_TZ)).timestamp(), reverse=True)
    return result[:120]


def main():
    diag: Dict[str, Any] = {}
    rg_items = scrape_resmi_gazete(diag)
    sbb_items, kk_items = scrape_sbb_and_kariyer(diag)
    final_items = merge_with_existing(sbb_items + kk_items + rg_items, OUTPUT_FILE)

    counts = {
        "all": len(final_items),
        "kamuilan": sum(1 for x in final_items if x.get("source") == "kamuilan"),
        "kariyer": sum(1 for x in final_items if x.get("source") == "kariyer"),
        "resmigazete": sum(1 for x in final_items if x.get("source") == "resmigazete"),
    }

    payload = {
        "updatedAt": datetime.now(TR_TZ).strftime("%d.%m.%Y %H:%M"),
        "counts": counts,
        "diagnostics": diag,
        "items": final_items,
    }
    OUTPUT_FILE.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"Güncellendi -> Toplam: {counts['all']} | SBB: {counts['kamuilan']} | Kariyer: {counts['kariyer']} | RG: {counts['resmigazete']}")


if __name__ == "__main__":
    main()
