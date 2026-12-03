# -*- coding: utf-8 -*-
"""
============================================================================
موتور رندر برداری مدارهای الکتریکی، الکترونیک، منطقی، کنترل صنعتی و بلوک‌دیاگرام
Circuit Engine v4.0.0 — نسخهٔ نهایی ادغام‌شده (بخش‌های ۱ تا ۵ کامل)
============================================================================
  • بخش ۱: هستهٔ زیرساختی، تعبیهٔ خودکار فونت فارسی، BiDi/چندخطی، بوم SVG،
           مدل میانی (IR)، ضدتداخل برچسب‌ها و رندر نهایی شماتیک
  • بخش ۲: کتابخانهٔ کامل نمادهای دوسر/چندپینه، ماشین‌های الکتریکی، کنترل صنعتی،
           گیت‌های منطقی، آی‌سی‌ها، invert/mirror و برچسب‌های ولتاژ/جریان
  • بخش ۳: پارسر پیشرفتهٔ CircuiTikZ/TikZ + موتور اختصاصی بلوک‌دیاگرام (blockdiag)
  • بخش ۴: پارسرهای ارتقایافتهٔ مدار منطقی (بازخورد و باس)، SPICE و نردبان NEMA/IEC
  • بخش ۵: موتورهای Phasor، Wiring چندستونه، SVG امن، XeLaTeX/TikZ با fallback،
           Composite، SchemDraw ایمن، دیسپچر هوشمند، CircuitEngine و تست‌های جامع
============================================================================
"""
from __future__ import annotations

import ast
import base64
import builtins as _builtins
import functools
import heapq
from itertools import combinations
import html
import importlib
import io
import json
import logging
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple, Union
from xml.etree import ElementTree as ET

from circuit_errors import CircuitError, RasterizationError, SecurityError
from circuit_routing import crosses_rect, inside, orthogonal_route
from circuit_spice import expand_spice, load_spice, node_key, simulate_spice, spice_number, spice_tokens

__version__ = "4.0.0"
__all__ = [
    "CircuitEngine",
    "compile_tikz_pdf",
    "simulate_spice",
    "CIRCUIT_FENCE_TAGS",
    "CircuitError",
    "SecurityError",
    "RasterizationError",
    "RenderResult",
    "Schematic",
    "Comp",
    "Wire",
    "BlockBox",
    "LabelItem",
    "parse_circuitikz",
    "parse_blockdiag",
    "render_circuit",
    "classify_circuit",
    "svg_to_png",
    "sanitize_svg",
    "__version__",
]

logger = logging.getLogger("circuit_engine")
if not logger.handlers:
    logger.addHandler(logging.NullHandler())


# ----------------------------------------------------------------------------
# ۱. واردات ایمن وابستگی‌های اختیاری
# ----------------------------------------------------------------------------
def _try_import(*names: str):
    for n in names:
        try:
            return importlib.import_module(n)
        except Exception:
            continue
    return None


pymupdf = _try_import("pymupdf", "fitz")
resvg_py = _try_import("resvg_py")
_pillow_image = _try_import("PIL.Image")
cairosvg = _try_import("cairosvg")
_ar_shaper = _try_import("arabic_reshaper")
_bidi_algo = _try_import("bidi.algorithm")
_GET_DISPLAY = getattr(_bidi_algo, "get_display", None)


# ----------------------------------------------------------------------------
# ۲. استثناها و اعتبارسنجی خروجی PNG
# ----------------------------------------------------------------------------
_MAX_RASTER_SIDE = 16_384
_MAX_RASTER_PIXELS = 32_000_000
_MAX_SVG_CHARS = 12_000_000
_SVG_NS = "http://www.w3.org/2000/svg"
_XLINK_NS = "http://www.w3.org/1999/xlink"
_SVG_OPEN_RE = re.compile(r"""<svg(?=\s|/?>)(?:[^>'"]|"[^"]*"|'[^']*')*>""")
_SVG_LENGTH_RE = re.compile(r"\s*(\d*\.?\d+(?:[eE][+-]?\d+)?)\s*(px|pt|pc|mm|cm|in|q|%)?\s*", re.I)
_SVG_DIMS_RE = re.compile(r"""\s(?:width|height)\s*=\s*(?:"[^"]*"|'[^']*')""")
_SVG_UNIT_PT = {"px": 72 / 96, "pt": 1.0, "pc": 12.0, "mm": 72 / 25.4, "cm": 72 / 2.54,
                "in": 72.0, "q": 72 / 101.6}


def _png_size(data: bytes) -> Tuple[int, int]:
    if len(data) < 33 or not data.startswith(b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR"):
        raise RasterizationError("خروجی شطرنجی‌سازی PNG معتبر نیست")
    width, height = int.from_bytes(data[16:20], "big"), int.from_bytes(data[20:24], "big")
    _check_raster_size(width, height)
    return width, height


def _check_raster_size(width: float, height: float) -> None:
    if (not 0 < width <= _MAX_RASTER_SIDE or not 0 < height <= _MAX_RASTER_SIDE
            or width * height > _MAX_RASTER_PIXELS):
        raise RasterizationError(f"ابعاد تصویر خارج از محدودهٔ خروجی PNG است: {width:.0f} × {height:.0f}")


def _svg_viewport(svg: str, dpi: Optional[float], *, css_pixels: bool = False) -> str:
    """Normalize absolute canvas units, and check its raster size before converting."""
    if len(svg) > _MAX_SVG_CHARS:
        raise RasterizationError("اندازهٔ SVG بیش از حد مجاز است")
    match = _SVG_OPEN_RE.search(svg)
    if not match:
        raise RasterizationError("عنصر ریشهٔ SVG یافت نشد")
    opening = match[0]
    try:
        root = ET.fromstring(opening if opening.endswith("/>") else opening + "</svg>")
    except ET.ParseError as exc:
        raise RasterizationError(f"ریشهٔ SVG نامعتبر است: {exc}") from exc
    box = root.get("viewBox")
    if box:
        values = re.split(r"[\s,]+", box.strip())
        if len(values) != 4:
            raise RasterizationError("viewBox باید چهار عدد داشته باشد")
        _, _, vb_w, vb_h = (_number(x, "viewBox") for x in values)
        if vb_w <= 0 or vb_h <= 0:
            raise RasterizationError("ابعاد viewBox باید مثبت باشند")
    else:
        vb_w, vb_h = 300.0, 150.0

    default_unit = _SVG_UNIT_PT["px"] if css_pixels else 1.0
    ratio = vb_w / vb_h
    vb_w, vb_h = vb_w * default_unit, vb_h * default_unit

    def dimension(name, basis):
        raw = root.get(name)
        if raw is None:
            return None
        parsed = _SVG_LENGTH_RE.fullmatch(raw)
        if not parsed:
            raise RasterizationError(f"واحد یا مقدار «{name}» در SVG معتبر نیست: {raw}")
        unit = (parsed[2] or "").lower()
        magnitude = _number(parsed[1], name, positive=True)
        return basis * magnitude / 100 if unit == "%" else magnitude * _SVG_UNIT_PT.get(unit, default_unit)

    w, h = dimension("width", vb_w), dimension("height", vb_h)
    if w is None:
        w = vb_w if h is None or not box else h * ratio
    if h is None:
        h = vb_h if not box else w / ratio
    if dpi is not None:
        scale = dpi / 72
        _check_raster_size(w * scale, h * scale)

    # Keep the SVG point-based convention used by generated diagrams across all converters.
    attrs = _SVG_DIMS_RE.sub("", opening[4:-2] if opening.endswith("/>") else opening[4:-1])
    if css_pixels and not box:
        attrs += f' viewBox="0 0 {w / default_unit:.6f} {h / default_unit:.6f}"'
    ending = "/>" if opening.endswith("/>") else ">"
    normalized = f'<svg{attrs} width="{w:.6f}" height="{h:.6f}"{ending}'
    return svg[:match.start()] + normalized + svg[match.end():]


# ----------------------------------------------------------------------------
# ۳. کشف و تعبیهٔ خودکار فونت فارسی در SVG (حل قطعی مشکل مربع/Tofu در PyMuPDF)
# ----------------------------------------------------------------------------
_RTL_RE = re.compile(
    "[\u0590-\u05FF\u0600-\u06FF\u0750-\u077F\u08A0-\u08FF\uFB50-\uFDFF\uFE70-\uFEFF]"
)

INK = "#0f172a"
FONT_PRIMARY = "SarvPersian"
FONT = f"'{FONT_PRIMARY}', Tahoma, 'Vazirmatn', 'Segoe UI', 'DejaVu Sans', Arial, sans-serif"


@functools.lru_cache(maxsize=1)
def _find_persian_font_path() -> Optional[Path]:
    """جستجوی یک‌بارهٔ فونت فارسی معتبر روی سیستم‌عامل (Windows / Linux / macOS)."""
    preferred_names = (
        "vazirmatn-regular.ttf",
        "vazirmatn.ttf",
        "vazir.ttf",
        "tahoma.ttf",
        "tahomabd.ttf",
        "bnazanin.ttf",
        "b nazanin.ttf",
        "dejavusans.ttf",
        "arial.ttf",
        "notonaskharabic-regular.ttf",
        "notosansarabic-regular.ttf",
    )
    search_dirs: List[Path] = []
    here = Path(__file__).resolve().parent
    search_dirs.extend([here / "fonts", here / "assets" / "fonts", here])
    if sys.platform.startswith("win"):
        windir = Path(os.environ.get("WINDIR", r"C:\Windows"))
        search_dirs.append(windir / "Fonts")
        local_app = os.environ.get("LOCALAPPDATA")
        if local_app:
            search_dirs.append(Path(local_app) / "Microsoft" / "Windows" / "Fonts")
    elif sys.platform == "darwin":
        search_dirs.extend([Path("/System/Library/Fonts"), Path("/Library/Fonts"), Path.home() / "Library" / "Fonts"])
    else:
        search_dirs.extend([
            Path("/usr/share/fonts"),
            Path("/usr/local/share/fonts"),
            Path.home() / ".local" / "share" / "fonts",
        ])

    found_by_lower: Dict[str, Path] = {}
    for sdir in search_dirs:
        if not sdir.is_dir():
            continue
        try:
            it = sdir.rglob("*.ttf") if sdir.name.lower() == "fonts" else sdir.glob("*.ttf")
            for p in it:
                low = p.name.lower()
                if low not in found_by_lower:
                    found_by_lower[low] = p
        except OSError:
            continue

    for pname in preferred_names:
        if pname in found_by_lower:
            return found_by_lower[pname]
    for low, path in found_by_lower.items():
        if any(k in low for k in ("vazir", "tahoma", "nazanin", "arabic", "farsi", "iran", "dejavusans")):
            return path
    return None


@functools.lru_cache(maxsize=1)
def _persian_font_style_block() -> str:
    fpath = _find_persian_font_path()
    if fpath is None:
        return ""
    try:
        raw = fpath.read_bytes()
        if len(raw) > 1_500_000:
            return ""
        b64 = base64.b64encode(raw).decode("ascii")
        return (
            f"<defs><style>@font-face{{"
            f"font-family:'{FONT_PRIMARY}';"
            f"src:url('data:font/ttf;base64,{b64}') format('truetype');"
            f"font-weight:normal;font-style:normal;}}"
            f"</style></defs>"
        )
    except OSError:
        return ""


def _inject_persian_font_if_needed(svg_str: str) -> str:
    if not has_rtl(svg_str) or "@font-face" in svg_str:
        return svg_str
    style_blk = _persian_font_style_block()
    if not style_blk:
        return svg_str
    match = _SVG_OPEN_RE.search(svg_str)
    if not match or match[0].endswith("/>"):
        return svg_str
    return svg_str[:match.end()] + style_blk + svg_str[match.end():]


def _outline_persian(svg: str) -> str:
    if not has_rtl(svg):
        return svg
    path = _find_persian_font_path()
    if path is None:
        return svg
    try:
        from circuit_text import outline_persian_labels

        return outline_persian_labels(svg, path, has_rtl)
    except (ImportError, OSError, ET.ParseError):
        return svg


def svg_to_png(svg_str: str, dpi: int = 150, *, css_pixels: bool = False) -> bytes:
    """تبدیل SVG به PNG با کیفیت واقعی DPI و اولویت‌دهی فونت فارسی."""
    dpi = _number(dpi, "DPI", positive=True)
    svg_ready = _inject_persian_font_if_needed(_outline_persian(_svg_viewport(svg_str, dpi, css_pixels=css_pixels)))
    zoom = dpi / 72.0
    errs: List[str] = []

    rtl = has_rtl(svg_ready)
    backends = (
        ("resvg", "rsvg", "pymupdf", "cairosvg") if rtl
        else ("pymupdf", "resvg", "cairosvg", "rsvg")
    )
    legacy_svg = None

    for bk in backends:
        if bk == "pymupdf" and pymupdf is not None:
            try:
                legacy_svg = _shape_svg_for_legacy_backends(svg_ready) if rtl else svg_ready
                doc = pymupdf.open(stream=legacy_svg.encode("utf-8"), filetype="svg")
                try:
                    pix = doc[0].get_pixmap(matrix=pymupdf.Matrix(zoom, zoom), alpha=False)
                    data = pix.tobytes("png")
                finally:
                    doc.close()
                _png_size(data)
                return data
            except Exception as exc:
                errs.append(f"pymupdf: {exc}")
        elif bk == "resvg" and resvg_py is not None:
            try:
                font_path = _find_persian_font_path() if rtl else None
                opts = {"font_files": [str(font_path)]} if font_path else {}
                data = resvg_py.svg_to_bytes(svg_string=svg_ready, zoom=zoom, dpi=72.0, **opts)
                _png_size(data)
                return data
            except Exception as exc:
                errs.append(f"resvg_py: {exc}")
        elif bk == "cairosvg" and cairosvg is not None:
            try:
                if legacy_svg is None:
                    legacy_svg = _shape_svg_for_legacy_backends(svg_ready) if rtl else svg_ready
                cairo_input = legacy_svg
                if rtl:
                    family = _persian_font_family()
                    if family:
                        cairo_input = cairo_input.replace(f'font-family="{FONT}"', f'font-family="{xesc(family)}"')
                data = cairosvg.svg2png(bytestring=cairo_input.encode("utf-8"), scale=zoom, dpi=72)
                _png_size(data)
                return data
            except Exception as exc:
                errs.append(f"cairosvg: {exc}")
        elif bk == "rsvg":
            tool = shutil.which("rsvg-convert")
            if tool is None:
                continue
            try:
                proc = subprocess.run(
                    [tool, "-z", f"{zoom:.3f}", "-f", "png"],
                    input=svg_ready.encode("utf-8"),
                    capture_output=True,
                    timeout=60,
                )
                if proc.returncode == 0 and proc.stdout:
                    _png_size(proc.stdout)
                    return proc.stdout
                errs.append("rsvg-convert failed")
            except Exception as exc:
                errs.append(f"rsvg-convert: {exc}")

    if not errs:
        raise RasterizationError("برای تبدیل SVG به PNG به PyMuPDF، resvg-py، CairoSVG یا rsvg-convert نیاز است")
    raise RasterizationError("تبدیل SVG به PNG ناموفق بود. " + " | ".join(errs))


def _svg_to_png_bytes(svg_str: str, dpi: int = 150) -> bytes:
    return svg_to_png(svg_str, dpi)


# ----------------------------------------------------------------------------
# ۴. موتور شکل‌دهی BiDi فارسی/انگلیسی و برچسب‌های چندخطی/ریاضی
# ----------------------------------------------------------------------------
def has_rtl(t: Any) -> bool:
    return bool(_RTL_RE.search(str(t)))


def shape_text(t: Any) -> str:
    """شکل‌دهی دقیق متن فارسی و متون ترکیبی فارسی+لاتین با base_dir='R'."""
    s = str(t)
    if not has_rtl(s):
        return s
    if _ar_shaper is not None and _GET_DISPLAY is not None:
        try:
            reshaped = _ar_shaper.reshape(s)
            try:
                return _GET_DISPLAY(reshaped, base_dir="R")
            except TypeError:
                return _GET_DISPLAY(reshaped)
        except Exception:
            pass
    return s


_SVG_TEXT_ELEMENT = re.compile(r"(<text\b[^>]*>)(.*?)(</text\s*>)", re.S)
_SVG_TEXT_MARKUP = re.compile(r"(<[^>]*>)")


def _shape_svg_for_legacy_backends(svg: str) -> str:
    """MuPDF/Cairo SVG text needs visual glyph order; resvg and browsers shape it themselves."""
    if _ar_shaper is None or _GET_DISPLAY is None:
        return svg

    def shape_element(match: re.Match) -> str:
        parts = _SVG_TEXT_MARKUP.split(match[2])
        for i in range(0, len(parts), 2):
            logical = html.unescape(parts[i])
            if has_rtl(logical):
                parts[i] = xesc(shape_text(logical))
        return match[1] + "".join(parts) + match[3]

    return _SVG_TEXT_ELEMENT.sub(shape_element, svg)


@functools.lru_cache(maxsize=1)
def _persian_font_family() -> str:
    path = _find_persian_font_path()
    if path:
        try:
            from PIL import ImageFont

            return ImageFont.truetype(str(path), 12).getname()[0]
        except (ImportError, OSError):
            pass
    return ""


_XML_INVALID_TEXT = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\ud800-\udfff\ufffe\uffff]")


def xesc(t: Any) -> str:
    return (
        _XML_INVALID_TEXT.sub("�", str(t))
        .replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
        .replace('"', "&quot;")
    )


_SYM_MAP: Dict[str, str] = {
    "Omega": "Ω", "mu": "μ", "pi": "π", "Delta": "Δ", "infty": "∞",
    "pm": "±", "cdot": "·", "times": "×", "approx": "≈", "degree": "°",
    "alpha": "α", "beta": "β", "gamma": "γ", "theta": "θ", "lambda": "λ",
    "phi": "φ", "varphi": "φ", "omega": "ω", "sigma": "σ", "tau": "τ",
    "leq": "≤", "geq": "≥", "neq": "≠", "le": "≤", "ge": "≥", "ne": "≠",
    "parallel": "∥", "angle": "∠", "oplus": "⊕", "otimes": "⊗",
    "dots": "…", "ldots": "…", "cdots": "⋯", "quad": "  ", "qquad": "    ",
}


def _split_label_lines(text: str) -> List[str]:
    """پشتیبانی از شکست خط چندسطری با `\\\\` یا `\\n` یا `<br>` در برچسب‌ها."""
    s = str(text or "").strip()
    s = re.sub(r"<br\s*/?>", "\n", s, flags=re.IGNORECASE)
    s = re.sub(r"\\\\(?:\s*\[[^\]]*\])?", "\n", s)
    lines = [ln.strip() for ln in s.split("\n")]
    return [ln for ln in lines if ln] or [""]


def _estimate_label_size(text: str, size: float = 13.0) -> Tuple[float, float]:
    lines = _split_label_lines(text)
    max_chars = 1
    for ln in lines:
        plain = re.sub(r"\\[A-Za-z]+", "X", ln)
        plain = re.sub(r"[${}_^]", "", plain).strip()
        max_chars = max(max_chars, len(plain))
    line_h = size * 1.32
    w = max_chars * size * 0.62 + 8.0
    h = len(lines) * line_h + 4.0
    return w, h


def _single_line_to_tspan(raw_line: str, size: float) -> str:
    s = str(raw_line).strip()
    s = re.sub(r"^[\$\s]+|[\$\s]+$", "", s).replace("$", "")
    for _ in range(3):
        s_new = re.sub(r"\\(?:text|textbf|textit|mathrm|mathbf|operatorname|mathcal)\{([^{}]*)\}", r"\1", s)
        if s_new == s:
            break
        s = s_new
    s = re.sub(r"\\([A-Za-z]+)", lambda m: _SYM_MAP.get(m.group(1), m.group(1)), s)
    s = s.replace("\\", "").replace("~", " ")

    if "_" not in s and "^" not in s:
        clean = s.replace("{", "").replace("}", "")
        return xesc(clean)

    segs: List[Tuple[str, float, float]] = []
    buf: List[str] = []
    pending = 0.0

    def flush() -> None:
        nonlocal pending
        if buf:
            segs.append(("".join(buf), pending, size))
            buf.clear()
        elif abs(pending) > 1e-9:
            segs.append(("", pending, size))
        pending = 0.0

    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if ch in "_^" and i + 1 < n:
            j = i + 1
            if s[j] == "{":
                depth, k = 1, j + 1
                while k < n and depth > 0:
                    if s[k] == "{":
                        depth += 1
                    elif s[k] == "}":
                        depth -= 1
                    k += 1
                sub = s[j + 1 : k - 1] if depth == 0 else s[j + 1 : n]
                i = k
            else:
                m = re.match(r"[A-Za-z0-9+\-']", s[j:])
                sub = m.group(0) if m else s[j]
                i = j + len(sub)
            sub = sub.replace("{", "").replace("}", "")
            flush()
            dy = 4.0 if ch == "_" else -5.0
            segs.append((sub, dy, size * 0.72))
            pending = -dy
            continue
        if ch in "{}":
            i += 1
            continue
        buf.append(ch)
        i += 1
    flush()

    parts: List[str] = []
    for txt, dy, fs in segs:
        if not txt and abs(dy) < 1e-9:
            continue
        esc = xesc(txt)
        attrs = ""
        if abs(dy) > 1e-9:
            attrs += f' dy="{dy:.1f}"'
        if abs(fs - size) > 1e-9:
            attrs += f' font-size="{fs:.1f}"'
        parts.append(f"<tspan{attrs}>{esc}</tspan>" if attrs else esc)
    return "".join(parts) or xesc(s)


def label_to_svg_text(
    text: str,
    x: float,
    y: float,
    size: float = 13.0,
    anchor: str = "middle",
    fill: str = INK,
    halo: float = 0.0,
    rotate: Optional[float] = None,
    weight: str = "bold",
    bg: Optional[str] = None,
    border: Optional[str] = None,
) -> str:
    lines = _split_label_lines(text)
    line_h = size * 1.32
    start_y = y - (len(lines) - 1) * line_h / 2.0
    out: List[str] = []

    if bg or border:
        est_w, est_h = _estimate_label_size(text, size)
        pad_x, pad_y = 6.0, 3.0
        rw, rh = est_w + 2 * pad_x, est_h + 2 * pad_y
        if anchor == "start":
            rx0 = x - pad_x
        elif anchor == "end":
            rx0 = x - rw + pad_x
        else:
            rx0 = x - rw / 2.0
        ry0 = y - rh / 2.0 - size * 0.28
        b_attr = f' stroke="{border}" stroke-width="1.0"' if border else ""
        out.append(
            f'<rect x="{rx0:.2f}" y="{ry0:.2f}" width="{rw:.2f}" height="{rh:.2f}" '
            f'rx="4.0" fill="{bg or "#ffffff"}" fill-opacity="0.94"{b_attr}/>'
        )

    tr = f' transform="rotate({rotate:.1f} {x:.2f} {y:.2f})"' if rotate is not None else ""
    for idx, ln in enumerate(lines):
        ly = start_y + idx * line_h
        inner = _single_line_to_tspan(ln, size)
        if halo > 0 and not bg:
            out.append(
                f'<text x="{x:.2f}" y="{ly:.2f}" font-family="{FONT}" font-size="{size:.1f}" '
                f'font-weight="{weight}" fill="#ffffff" stroke="#ffffff" stroke-width="{halo:.1f}" '
                f'text-anchor="{anchor}"{tr}>{inner}</text>'
            )
        out.append(
            f'<text x="{x:.2f}" y="{ly:.2f}" font-family="{FONT}" font-size="{size:.1f}" '
            f'font-weight="{weight}" fill="{fill}" text-anchor="{anchor}"{tr}>{inner}</text>'
        )
    return "".join(out)


# ----------------------------------------------------------------------------
# ۵. بوم برداری پیشرفته (Svg)
# ----------------------------------------------------------------------------
class Svg:
    def __init__(self, w: float, h: float):
        self.w, self.h = float(w), float(h)
        self.body: List[str] = []

    def line(self, x1, y1, x2, y2, stroke=INK, sw=2.2, dash=None, cap="round"):
        d = (
            f'<line x1="{x1:.2f}" y1="{y1:.2f}" x2="{x2:.2f}" y2="{y2:.2f}" '
            f'stroke="{stroke}" stroke-width="{sw:.2f}" stroke-linecap="{cap}"'
        )
        if dash:
            d += f' stroke-dasharray="{dash}"'
        self.body.append(d + "/>")

    def path(self, d_attr, stroke=INK, sw=2.2, fill="none", dash=None, cap="round", join="round"):
        s = f'<path d="{d_attr}" fill="{fill}"'
        if stroke:
            s += (
                f' stroke="{stroke}" stroke-width="{sw:.2f}" '
                f'stroke-linecap="{cap}" stroke-linejoin="{join}"'
            )
        if dash:
            s += f' stroke-dasharray="{dash}"'
        self.body.append(s + "/>")

    def poly(self, pts, fill="none", stroke=INK, sw=2.2, close=True, dash=None):
        s = " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)
        tag = "polygon" if close else "polyline"
        d = f'<{tag} points="{s}" fill="{fill}"'
        if stroke:
            d += f' stroke="{stroke}" stroke-width="{sw:.2f}" stroke-linejoin="round"'
        if dash:
            d += f' stroke-dasharray="{dash}"'
        self.body.append(d + "/>")

    def rect(self, x, y, w, h, fill="#ffffff", stroke=INK, sw=2.2, rx=0.0, dash=None, fill_opacity: float = 1.0):
        d = (
            f'<rect x="{x:.2f}" y="{y:.2f}" width="{max(w, 0):.2f}" '
            f'height="{max(h, 0):.2f}" fill="{fill}"'
        )
        if fill_opacity < 1.0:
            d += f' fill-opacity="{fill_opacity:.2f}"'
        if rx:
            d += f' rx="{rx:.2f}"'
        if stroke:
            d += f' stroke="{stroke}" stroke-width="{sw:.2f}"'
        if dash:
            d += f' stroke-dasharray="{dash}"'
        self.body.append(d + "/>")

    def circle(self, cx, cy, r, fill="none", stroke=INK, sw=2.2, dash=None):
        d = (
            f'<circle cx="{cx:.2f}" cy="{cy:.2f}" r="{max(r, 0):.2f}" '
            f'fill="{fill}" stroke="{stroke}" stroke-width="{sw:.2f}"'
        )
        if dash:
            d += f' stroke-dasharray="{dash}"'
        self.body.append(d + "/>")

    def arc(self, x1, y1, x2, y2, r, sweep=1, large=0, stroke=INK, sw=2.2, dash=None):
        d = (
            f'<path d="M {x1:.2f} {y1:.2f} A {r:.2f} {r:.2f} 0 {large} {sweep} '
            f'{x2:.2f} {y2:.2f}" fill="none" stroke="{stroke}" '
            f'stroke-width="{sw:.2f}" stroke-linecap="round"'
        )
        if dash:
            d += f' stroke-dasharray="{dash}"'
        self.body.append(d + "/>")

    def arrow(self, tip_x: float, tip_y: float, ang: float, length: float = 8.0, color: str = INK):
        p1 = (tip_x + length * math.cos(ang + 2.60), tip_y + length * math.sin(ang + 2.60))
        p2 = (tip_x + length * math.cos(ang - 2.60), tip_y + length * math.sin(ang - 2.60))
        notch = (tip_x + length * 0.72 * math.cos(ang + math.pi), tip_y + length * 0.72 * math.sin(ang + math.pi))
        self.poly([(tip_x, tip_y), p1, notch, p2], fill=color, stroke=color, sw=0.8)

    def bus_slash(self, mx: float, my: float, width_label: str, color: str = INK):
        self.line(mx - 5.0, my + 7.0, mx + 5.0, my - 7.0, stroke=color, sw=1.8)
        if width_label:
            self.body.append(
                label_to_svg_text(width_label, mx + 8.0, my - 9.0, size=10.0, anchor="start", fill=color, halo=2.0)
            )

    def text(
        self,
        x,
        y,
        s,
        size=13.0,
        fill=INK,
        anchor="middle",
        weight="bold",
        raw=False,
        halo=0.0,
        rotate=None,
    ):
        if not raw and ("\n" in str(s) or "\\\\" in str(s)):
            self.body.append(
                label_to_svg_text(str(s), x, y, size=size, anchor=anchor, fill=fill, halo=halo, rotate=rotate, weight=weight)
            )
            return
        body = s if raw else xesc(s)
        tr = f' transform="rotate({rotate:.1f} {x:.2f} {y:.2f})"' if rotate else ""
        if halo:
            self.body.append(
                f'<text x="{x:.2f}" y="{y:.2f}" font-family="{FONT}" font-size="{size:.1f}" '
                f'font-weight="{weight}" fill="#ffffff" stroke="#ffffff" stroke-width="{halo:.1f}" '
                f'text-anchor="{anchor}"{tr}>{body}</text>'
            )
        self.body.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-family="{FONT}" font-size="{size:.1f}" '
            f'font-weight="{weight}" fill="{fill}" text-anchor="{anchor}"{tr}>{body}</text>'
        )

    def finish(self) -> str:
        raw_svg = (
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w:.0f}" '
            f'height="{self.h:.0f}" viewBox="0 0 {self.w:.0f} {self.h:.0f}">'
            f'<rect width="{self.w:.0f}" height="{self.h:.0f}" fill="#ffffff"/>'
            f'{"".join(self.body)}</svg>'
        )
        return _inject_persian_font_if_needed(raw_svg)


# ----------------------------------------------------------------------------
# ۶. مدل میانی ارتقایافته (IR): سیم جهت‌دار، باس، بلوک‌دیاگرام و برچسب غنی
# ----------------------------------------------------------------------------
Pt = Tuple[float, float]


@dataclass
class Wire:
    pts: List[Pt]
    net: int = -1
    dashed: bool = False
    color: str = INK
    sw: float = 2.2
    arrow_start: bool = False
    arrow_end: bool = False
    arrow_mid: bool = False
    bus_width: str = ""
    no_junction: bool = False


@dataclass
class Comp:
    kind: str
    cid: str = ""
    label: str = ""
    value: str = ""
    pins: Dict[str, Pt] = field(default_factory=dict)
    svg: List[str] = field(default_factory=list)
    bbox: Tuple[float, float, float, float] = (0.0, 0.0, 0.0, 0.0)
    rot: float = 0.0


@dataclass
class BlockBox:
    """جعبهٔ بلوک‌دیاگرام با گوشهٔ گرد، متن چندخطی و لنگرهای دقیق بدون نقطهٔ لحیم‌کاری."""
    cid: str
    x: float
    y: float
    w: float
    h: float
    text: str
    fill: str = "#eff6ff"
    stroke: str = "#1d4ed8"
    rx: float = 8.0
    font_size: float = 13.0
    text_color: str = INK

    @property
    def bbox(self) -> Tuple[float, float, float, float]:
        return (self.x, self.y, self.x + self.w, self.y + self.h)

    def anchor(self, side: str, offset_frac: float = 0.0) -> Pt:
        s = side.lower().strip()
        cx, cy = self.x + self.w / 2.0, self.y + self.h / 2.0
        if s in ("west", "left", "w"):
            return (self.x, cy + offset_frac * self.h)
        if s in ("east", "right", "e"):
            return (self.x + self.w, cy + offset_frac * self.h)
        if s in ("north", "top", "n"):
            return (cx + offset_frac * self.w, self.y)
        if s in ("south", "bottom", "s"):
            return (cx + offset_frac * self.w, self.y + self.h)
        return (cx, cy)

    def to_svg(self) -> List[str]:
        s = Svg(10, 10)
        s.rect(self.x + 2.5, self.y + 3.0, self.w, self.h, fill="#cbd5e1", stroke=None, sw=0, rx=self.rx, fill_opacity=0.45)
        s.rect(self.x, self.y, self.w, self.h, fill=self.fill, stroke=self.stroke, sw=2.1, rx=self.rx)
        if self.text:
            s.body.append(
                label_to_svg_text(
                    self.text,
                    self.x + self.w / 2.0,
                    self.y + self.h / 2.0 + 4.5,
                    size=self.font_size,
                    anchor="middle",
                    fill=self.text_color,
                    halo=0.0,
                )
            )
        return s.body


@dataclass
class LabelItem:
    pt: Pt
    text: str
    size: float = 12.5
    anchor: str = "middle"
    fill: str = INK
    halo: float = 2.5
    rotate: Optional[float] = None
    bg: Optional[str] = None
    border: Optional[str] = None
    pinned: bool = False


LabelEntry = Union[LabelItem, Tuple[Pt, str, float]]


@dataclass
class Schematic:
    comps: List[Comp] = field(default_factory=list)
    blocks: List[BlockBox] = field(default_factory=list)
    wires: List[Wire] = field(default_factory=list)
    dots: List[Pt] = field(default_factory=list)
    open_dots: List[Pt] = field(default_factory=list)
    labels: List[LabelEntry] = field(default_factory=list)
    grounds: List[Pt] = field(default_factory=list)
    extra_svg: List[str] = field(default_factory=list)
    title: str = ""
    notes: List[str] = field(default_factory=list)
    auto_junctions: bool = True
    extra_bounds: List[Tuple[float, float, float, float]] = field(default_factory=list)

    def add_wire(
        self,
        pts: Sequence[Pt],
        dashed: bool = False,
        color: str = INK,
        sw: float = 2.2,
        arrow_start: bool = False,
        arrow_end: bool = False,
        arrow_mid: bool = False,
        bus_width: str = "",
        no_junction: bool = False,
        *,
        net: int = -1,
    ) -> None:
        clean: List[Pt] = []
        for x, y in pts:
            p = (float(x), float(y))
            if not all(map(math.isfinite, p)):
                raise CircuitError("مختصات سیم باید اعداد متناهی باشند")
            if not clean or clean[-1] != p:
                clean.append(p)
        if len(clean) >= 2:
            self.wires.append(
                Wire(
                    clean,
                    net=net,
                    dashed=dashed,
                    color=color,
                    sw=sw,
                    arrow_start=arrow_start,
                    arrow_end=arrow_end,
                    arrow_mid=arrow_mid,
                    bus_width=bus_width,
                    no_junction=no_junction,
                )
            )

    def add_label(
        self,
        pt: Pt,
        text: str,
        size: float = 12.5,
        anchor: str = "middle",
        fill: str = INK,
        halo: float = 2.5,
        bg: Optional[str] = None,
        border: Optional[str] = None,
        pinned: bool = False,
    ) -> None:
        if str(text or "").strip():
            self.labels.append(
                LabelItem(
                    pt=(float(pt[0]), float(pt[1])),
                    text=str(text),
                    size=size,
                    anchor=anchor,
                    fill=fill,
                    halo=halo,
                    bg=bg,
                    border=border,
                    pinned=pinned,
                )
            )


# ----------------------------------------------------------------------------
# ۷. ابزارهای هندسی، تشخیص اتصالات (بدون لحیم‌کاری روی جعبه‌ها) و ضدتداخل برچسب‌ها
# ----------------------------------------------------------------------------
EPS = 0.75


def clamp(v: float, lo: float, hi: float) -> float:
    return lo if v < lo else (hi if v > hi else v)


def snap(p: Pt) -> Pt:
    return (round(p[0] / EPS) * EPS, round(p[1] / EPS) * EPS)


def unit(p1: Pt, p2: Pt) -> Tuple[float, float, float]:
    dx, dy = p2[0] - p1[0], p2[1] - p1[1]
    d = math.hypot(dx, dy)
    if d < 1e-9:
        return 1.0, 0.0, 0.0
    return dx / d, dy / d, d


def seg_intersect(a1: Pt, a2: Pt, b1: Pt, b2: Pt) -> Optional[Pt]:
    x1, y1 = a1
    x2, y2 = a2
    x3, y3 = b1
    x4, y4 = b2
    d = (x2 - x1) * (y4 - y3) - (y2 - y1) * (x4 - x3)
    if abs(d) < 1e-12:
        return None
    t = ((x3 - x1) * (y4 - y3) - (y3 - y1) * (x4 - x3)) / d
    u = ((x3 - x1) * (y2 - y1) - (y3 - y1) * (x2 - x1)) / d
    m = 1e-6
    if m < t < 1.0 - m and m < u < 1.0 - m:
        return (x1 + t * (x2 - x1), y1 + t * (y2 - y1))
    return None


def _seg_frame(p1: Pt, p2: Pt):
    ux, uy, d = unit(p1, p2)
    nx, ny = uy, -ux
    mx, my = (p1[0] + p2[0]) / 2.0, (p1[1] + p2[1]) / 2.0
    return ux, uy, d, nx, ny, mx, my


def _arc_sweep(ux: float, uy: float) -> int:
    return 1 if (ux > 1e-9 or (abs(ux) <= 1e-9 and uy > 1e-9)) else 0


def _pt_on_seg(p: Pt, a: Pt, b: Pt, eps: float = 0.9) -> bool:
    dx, dy = b[0] - a[0], b[1] - a[1]
    length_sq = dx * dx + dy * dy
    t = clamp(((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / length_sq, 0, 1) if length_sq else 0
    return (p[0] - a[0] - t * dx) ** 2 + (p[1] - a[1] - t * dy) ** 2 <= eps * eps


def _obb(mx, my, ux, uy, nx, ny, ha, hp) -> Tuple[float, float, float, float]:
    ex = abs(ux) * ha + abs(nx) * hp
    ey = abs(uy) * ha + abs(ny) * hp
    return (mx - ex, my - ey, mx + ex, my + ey)


def _point_on_block_border(p: Pt, blocks: List[BlockBox], eps: float = 2.5) -> bool:
    px, py = p
    for b in blocks:
        x0, y0, x1, y1 = b.bbox
        if x0 - eps <= px <= x1 + eps and y0 - eps <= py <= y1 + eps:
            return True
    return False


class _WireGeometry:
    """Index wire segments for endpoint, junction and crossing queries."""

    _CELL = 128.0
    _MAX_BUCKETS = 64

    def __init__(self, wires: Sequence[Wire]):
        self.segments: List[Tuple[Pt, Pt, int]] = []
        self.buckets: Dict[Tuple[int, int], List[int]] = {}
        self.wide: List[int] = []
        for wid, wire in enumerate(wires):
            if wire.no_junction:
                continue
            for a, b in zip(wire.pts, wire.pts[1:]):
                if a == b:
                    continue
                idx = len(self.segments)
                self.segments.append((a, b, wid))
                cells = self._cells(a, b)
                if cells is None:
                    self.wide.append(idx)
                else:
                    for cell in cells:
                        self.buckets.setdefault(cell, []).append(idx)

    def _cells(self, a: Pt, b: Pt, pad: float = 0.0):
        x0 = math.floor((min(a[0], b[0]) - pad) / self._CELL)
        x1 = math.floor((max(a[0], b[0]) + pad) / self._CELL)
        y0 = math.floor((min(a[1], b[1]) - pad) / self._CELL)
        y1 = math.floor((max(a[1], b[1]) + pad) / self._CELL)
        if (x1 - x0 + 1) * (y1 - y0 + 1) > self._MAX_BUCKETS:
            return None
        return ((x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1))

    def candidates(self, a: Pt, b: Pt, pad: float = 0.0):
        cells = self._cells(a, b, pad)
        if cells is None:
            return range(len(self.segments))
        indices = set(self.wide)
        for cell in cells:
            indices.update(self.buckets.get(cell, ()))
        return sorted(indices)

    def at(self, point: Pt):
        for i in self.candidates(point, point, 0.9):
            a, b, wid = self.segments[i]
            if _pt_on_seg(point, a, b):
                yield a, b, wid


def wire_nets(sch: Schematic, geometry: Optional[_WireGeometry] = None) -> List[int]:
    geometry = geometry or _WireGeometry(sch.wires)
    parent = list(range(len(sch.wires)))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    known: Dict[int, int] = {}
    vertices: Dict[Pt, List[int]] = {}
    for wi, wire in enumerate(sch.wires):
        if wire.no_junction:
            continue
        if wire.net >= 0:
            union(wi, known.setdefault(wire.net, wi))
            continue
        for p in set(wire.pts):
            vertices.setdefault(p, []).append(wi)
    for p, wids in vertices.items():
        first = wids[0]
        for _, _, other in geometry.at(p):
            if sch.wires[other].net < 0:
                union(first, other)
    for p in sch.dots:
        connected = [wid for _, _, wid in geometry.at(p) if sch.wires[wid].net < 0]
        for wid in connected[1:]:
            union(connected[0], wid)
    return [find(i) for i in range(len(sch.wires))]


def compute_junctions(
    sch: Schematic, geometry: Optional[_WireGeometry] = None, nets: Optional[List[int]] = None,
) -> List[Pt]:
    """Return visual junctions without changing the user-supplied dots in the schematic."""
    dots = list(dict.fromkeys(sch.dots))
    if not sch.auto_junctions:
        return dots
    geometry = geometry or _WireGeometry(sch.wires)
    nets = wire_nets(sch, geometry) if nets is None else nets
    open_pts = {snap(p) for p in sch.open_dots}
    marked = {snap(p) for p in dots} | open_pts

    points: Dict[Pt, Pt] = {}
    for wire in sch.wires:
        if not wire.no_junction:
            for p in wire.pts:
                points.setdefault(snap(p), p)
    terminals: Dict[Pt, int] = {}
    for c in sch.comps:
        if c.kind in ("WIRE", "OPEN"):
            continue
        for p in set(c.pins.values()):
            key = snap(p)
            points.setdefault(key, p)
            terminals[key] = terminals.get(key, 0) + 1
    for p in sch.grounds:
        key = snap(p)
        points.setdefault(key, p)
        terminals[key] = terminals.get(key, 0) + 1

    for key, p in points.items():
        if key in marked or _point_on_block_border(p, sch.blocks):
            continue
        rays: Dict[int, Set[Pt]] = {}
        for a, b, wid in geometry.at(p):
            directions = rays.setdefault(nets[wid], set())
            for q in (a, b):
                x, y, distance = unit(p, q)
                if distance > 0.9:
                    directions.add((round(x, 2), round(y, 2)))
        if len(rays) == 1 and len(next(iter(rays.values()))) + terminals.get(key, 0) >= 3:
            dots.append(p)
    return dots


def find_hops(
    sch: Schematic, nets: List[int], geometry: Optional[_WireGeometry] = None,
) -> List[Tuple[Pt, float]]:
    geometry = geometry or _WireGeometry(sch.wires)
    hops: List[Tuple[Pt, float]] = []
    obstacles = [c.bbox for c in sch.comps if c.kind != "WIRE"] + [b.bbox for b in sch.blocks]
    occupied: Dict[Tuple[int, int], List[Pt]] = {}
    for i, (a1, a2, wi) in enumerate(geometry.segments):
        for j in geometry.candidates(a1, a2):
            if j <= i:
                continue
            b1, b2, wj = geometry.segments[j]
            if nets[wi] == nets[wj]:
                continue
            p = seg_intersect(a1, a2, b1, b2)
            if p is None:
                continue
            x, y = p
            if any(x0 - 3 <= x <= x1 + 3 and y0 - 3 <= y <= y1 + 3 for x0, y0, x1, y1 in obstacles):
                continue
            cell_x, cell_y = math.floor(x / 2.5), math.floor(y / 2.5)
            if any(math.hypot(x - q[0], y - q[1]) <= 2.5
                   for dx in (-1, 0, 1) for dy in (-1, 0, 1)
                   for q in occupied.get((cell_x + dx, cell_y + dy), ())):
                continue
            occupied.setdefault((cell_x, cell_y), []).append(p)
            hops.append((p, math.degrees(math.atan2(a2[1] - a1[1], a2[0] - a1[0]))))
    return hops


def _normalize_labels(labels: List[LabelEntry]) -> List[LabelItem]:
    out: List[LabelItem] = []
    for item in labels:
        if isinstance(item, LabelItem):
            out.append(item)
        else:
            pt, txt, sz = item
            out.append(LabelItem(pt=(float(pt[0]), float(pt[1])), text=str(txt), size=float(sz)))
    return out


def _resolve_label_collisions(items: List[LabelItem]) -> List[LabelItem]:
    if len(items) < 2:
        return items
    boxes = []
    for it in items:
        w, h = _estimate_label_size(it.text, it.size)
        if it.anchor == "start":
            cx = it.pt[0] + w / 2.0
        elif it.anchor == "end":
            cx = it.pt[0] - w / 2.0
        else:
            cx = it.pt[0]
        cy = it.pt[1] - it.size * 0.25
        boxes.append([cx, cy, w, h, it])

    pad = 3.0
    for _ in range(18):
        moved = False
        for i in range(len(boxes)):
            for j in range(i + 1, len(boxes)):
                a, b = boxes[i], boxes[j]
                if a[4].pinned and b[4].pinned:
                    continue
                dx = b[0] - a[0]
                dy = b[1] - a[1]
                ox = (a[2] + b[2]) / 2.0 + pad - abs(dx)
                oy = (a[3] + b[3]) / 2.0 + pad - abs(dy)
                if ox > 0 and oy > 0:
                    moved = True
                    shift = oy / 2.0 + 1.0
                    sgn = 1.0 if dy >= 0 else -1.0
                    if a[4].pinned:
                        b[1] += sgn * shift * 1.6
                    elif b[4].pinned:
                        a[1] -= sgn * shift * 1.6
                    else:
                        a[1] -= sgn * shift
                        b[1] += sgn * shift
        if not moved:
            break

    result: List[LabelItem] = []
    for cx, cy, w, h, it in boxes:
        if it.anchor == "start":
            nx = cx - w / 2.0
        elif it.anchor == "end":
            nx = cx + w / 2.0
        else:
            nx = cx
        ny = cy + it.size * 0.25
        result.append(
            LabelItem(
                pt=(nx, ny), text=it.text, size=it.size, anchor=it.anchor,
                fill=it.fill, halo=it.halo, rotate=it.rotate, bg=it.bg,
                border=it.border, pinned=it.pinned,
            )
        )
    return result


def _draw_ground(svg: Svg, gx: float, gy: float):
    svg.line(gx, gy, gx, gy + 12, sw=2.2)
    svg.line(gx - 13, gy + 12, gx + 13, gy + 12, sw=2.6)
    svg.line(gx - 8, gy + 17, gx + 8, gy + 17, sw=2.2)
    svg.line(gx - 3.5, gy + 22, gx + 3.5, gy + 22, sw=1.8)


def schematic_to_svg(sch: Schematic) -> str:
    geometry = _WireGeometry(sch.wires)
    nets = wire_nets(sch, geometry)
    dots = compute_junctions(sch, geometry, nets)
    hops = find_hops(sch, nets, geometry)
    norm_labels = _resolve_label_collisions(_normalize_labels(sch.labels))

    xs: List[float] = []
    ys: List[float] = []

    for w in sch.wires:
        for p in w.pts:
            xs.append(p[0])
            ys.append(p[1])
    for c in sch.comps:
        x0, y0, x1, y1 = c.bbox
        xs.extend([x0, x1])
        ys.extend([y0, y1])
        for p in c.pins.values():
            xs.append(p[0])
            ys.append(p[1])
    for b in sch.blocks:
        x0, y0, x1, y1 = b.bbox
        xs.extend([x0, x1])
        ys.extend([y0, y1])
    for it in norm_labels:
        lw, lh = _estimate_label_size(it.text, it.size)
        lx, ly = it.pt
        if it.anchor == "start":
            xs.extend([lx - 4.0, lx + lw + 6.0])
        elif it.anchor == "end":
            xs.extend([lx - lw - 6.0, lx + 4.0])
        else:
            xs.extend([lx - lw / 2.0 - 4.0, lx + lw / 2.0 + 4.0])
        ys.extend([ly - lh / 2.0 - 6.0, ly + lh / 2.0 + 6.0])
    for p in dots + sch.open_dots:
        xs.extend([p[0] - 5.0, p[0] + 5.0])
        ys.extend([p[1] - 5.0, p[1] + 5.0])
    for g in sch.grounds:
        xs.extend([g[0] - 15.0, g[0] + 15.0])
        ys.extend([g[1], g[1] + 25.0])

    for x0, y0, x1, y1 in sch.extra_bounds:
        xs.extend((x0, x1))
        ys.extend((y0, y1))
    if not xs:
        xs, ys = [0.0, 120.0], [0.0, 100.0]
    if sch.title:
        title_width, title_height = _estimate_label_size(sch.title, 15.5)
        center_x = (min(xs) + max(xs)) / 2
        xs.extend((center_x - title_width / 2, center_x + title_width / 2))
    else:
        title_height = 0

    pad = 42.0
    title_pad = max(30.0, title_height) if sch.title else 0.0
    min_x, max_x = min(xs) - pad, max(xs) + pad
    min_y, max_y = min(ys) - pad - title_pad, max(ys) + pad
    w = max(260.0, max_x - min_x)
    h = max(190.0, max_y - min_y)
    ox, oy = -min_x, -min_y

    inner: List[str] = []
    tmp = Svg(10, 10)

    for wr in sch.wires:
        d = "M " + " L ".join(f"{p[0]:.2f} {p[1]:.2f}" for p in wr.pts)
        tmp.path(d, stroke=wr.color, sw=wr.sw, dash="5,4" if wr.dashed else None)
        if wr.arrow_end and len(wr.pts) >= 2:
            p_prev, p_last = wr.pts[-2], wr.pts[-1]
            ang = math.atan2(p_last[1] - p_prev[1], p_last[0] - p_prev[0])
            tmp.arrow(p_last[0], p_last[1], ang, length=8.5, color=wr.color)
        if wr.arrow_start and len(wr.pts) >= 2:
            p_first, p_next = wr.pts[0], wr.pts[1]
            ang = math.atan2(p_first[1] - p_next[1], p_first[0] - p_next[0])
            tmp.arrow(p_first[0], p_first[1], ang, length=8.5, color=wr.color)
        if wr.arrow_mid and len(wr.pts) >= 2:
            best_i = max(
                range(len(wr.pts) - 1),
                key=lambda k: math.hypot(wr.pts[k + 1][0] - wr.pts[k][0], wr.pts[k + 1][1] - wr.pts[k][1]),
            )
            pa, pb = wr.pts[best_i], wr.pts[best_i + 1]
            mx, my = (pa[0] + pb[0]) / 2.0, (pa[1] + pb[1]) / 2.0
            ang = math.atan2(pb[1] - pa[1], pb[0] - pa[0])
            tmp.arrow(mx, my, ang, length=8.0, color=wr.color)
        if wr.bus_width and len(wr.pts) >= 2:
            pa, pb = wr.pts[0], wr.pts[1]
            tmp.bus_slash((pa[0] + pb[0]) / 2.0, (pa[1] + pb[1]) / 2.0, wr.bus_width, color=wr.color)

    for (px, py), ang in hops:
        tmp.circle(px, py, 5.5, fill="#ffffff", stroke="#ffffff", sw=1)
        a = math.radians(ang)
        tmp.arc(
            px - 5.5 * math.cos(a), py - 5.5 * math.sin(a),
            px + 5.5 * math.cos(a), py + 5.5 * math.sin(a),
            5.5, sweep=0, sw=2.2,
        )
    inner.extend(tmp.body)

    for b in sch.blocks:
        inner.extend(b.to_svg())
    for c in sch.comps:
        inner.extend(c.svg)
    inner.extend(sch.extra_svg)

    tmp = Svg(10, 10)
    for p in dots:
        tmp.circle(p[0], p[1], 3.6, fill=INK, stroke=INK, sw=1)
    for p in sch.open_dots:
        tmp.circle(p[0], p[1], 4.2, fill="#ffffff", stroke=INK, sw=2.1)
    for g in sch.grounds:
        _draw_ground(tmp, g[0], g[1])
    for it in norm_labels:
        tmp.body.append(
            label_to_svg_text(
                it.text, it.pt[0], it.pt[1], size=it.size, anchor=it.anchor,
                fill=it.fill, halo=it.halo, rotate=it.rotate, bg=it.bg, border=it.border,
            )
        )
    if sch.title:
        tmp.text(min_x + w / 2, min_y + max(24.0, title_height / 2 + 5), sch.title, size=15.5, halo=0)
    inner.extend(tmp.body)

    raw_svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w:.0f}" height="{h:.0f}" '
        f'viewBox="0 0 {w:.0f} {h:.0f}"><rect width="{w:.0f}" height="{h:.0f}" fill="#ffffff"/>'
        f'<g transform="translate({ox:.2f},{oy:.2f})">{"".join(inner)}</g></svg>'
    )
    return _inject_persian_font_if_needed(raw_svg)


def render_schematic(sch: Schematic, dpi: int = 150) -> bytes:
    return svg_to_png(schematic_to_svg(sch), dpi)


# ============================================================================
# بخش ۲ از ۵: کتابخانهٔ کامل نمادهای الکترونیک، ماشین‌های الکتریکی، کنترل صنعتی،
# گیت‌های منطقی، آی‌سی‌ها، پشتیبانی از invert/mirror و برچسب‌های ولتاژ/جریان
# ============================================================================

def _seg_frame_ex(p1: Pt, p2: Pt, mirror: bool = False):
    ux, uy, d = unit(p1, p2)
    nx, ny = (uy, -ux) if not mirror else (-uy, ux)
    mx, my = (p1[0] + p2[0]) / 2.0, (p1[1] + p2[1]) / 2.0
    return ux, uy, d, nx, ny, mx, my


def _arc_sweep_ex(ux: float, uy: float, mirror: bool = False) -> int:
    s = 1 if (ux > 1e-9 or (abs(ux) <= 1e-9 and uy > 1e-9)) else 0
    return (1 - s) if mirror else s


# ----------------------------------------------------------------------------
# ۸. کتابخانهٔ المان‌های دوسر (TWO_PIN)
# ----------------------------------------------------------------------------
def _d_r(svg: Svg, p1: Pt, p2: Pt, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    bl = min(44.0, d * 0.62)
    amp = 8.0
    s = (mx - ux * bl / 2.0, my - uy * bl / 2.0)
    pts = [f"M {p1[0]:.2f} {p1[1]:.2f}", f"L {s[0]:.2f} {s[1]:.2f}"]
    for i in range(1, 8):
        t = i / 8.0
        side = amp if i % 2 == 1 else -amp
        pts.append(f"L {s[0] + ux * bl * t + nx * side:.2f} {s[1] + uy * bl * t + ny * side:.2f}")
    e = (mx + ux * bl / 2.0, my + uy * bl / 2.0)
    pts.append(f"L {e[0]:.2f} {e[1]:.2f} L {p2[0]:.2f} {p2[1]:.2f}")
    svg.path(" ".join(pts), sw=2.4, dash=dash)
    return _obb(mx, my, ux, uy, nx, ny, bl / 2.0 + 4.0, amp + 5.0)


def _d_r_iec(svg: Svg, p1: Pt, p2: Pt, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    bl, bh = min(44.0, d * 0.62), 14.0
    c = [(-bl / 2.0, -bh / 2.0), (bl / 2.0, -bh / 2.0), (bl / 2.0, bh / 2.0), (-bl / 2.0, bh / 2.0)]
    svg.poly([(mx + ux * a + nx * b, my + uy * a + ny * b) for a, b in c], fill="#ffffff", dash=dash)
    svg.line(p1[0], p1[1], mx - ux * bl / 2.0, my - uy * bl / 2.0, dash=dash)
    svg.line(mx + ux * bl / 2.0, my + uy * bl / 2.0, p2[0], p2[1], dash=dash)
    return _obb(mx, my, ux, uy, nx, ny, bl / 2.0 + 4.0, bh / 2.0 + 4.0)


def _d_c(svg: Svg, p1: Pt, p2: Pt, polarized: bool = False, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    gap, pl = 9.0, 14.0
    a = (mx - ux * gap / 2.0, my - uy * gap / 2.0)
    b = (mx + ux * gap / 2.0, my + uy * gap / 2.0)
    svg.line(p1[0], p1[1], a[0], a[1], dash=dash)
    svg.line(b[0], b[1], p2[0], p2[1], dash=dash)
    svg.line(a[0] - nx * pl, a[1] - ny * pl, a[0] + nx * pl, a[1] + ny * pl, sw=3.2)
    if polarized:
        svg.arc(
            b[0] - nx * pl, b[1] - ny * pl, b[0] + nx * pl, b[1] + ny * pl,
            pl * 1.6, sweep=_arc_sweep_ex(ux, uy, mirror), sw=3.0,
        )
        svg.text(a[0] + nx * (pl + 9.0) - ux * 3.0, a[1] + ny * (pl + 9.0) - uy * 3.0, "+", size=13.5)
    else:
        svg.line(b[0] - nx * pl, b[1] - ny * pl, b[0] + nx * pl, b[1] + ny * pl, sw=3.2)
    return _obb(mx, my, ux, uy, nx, ny, gap / 2.0 + 8.0, pl + 6.0)


def _d_l(svg: Svg, p1: Pt, p2: Pt, core: bool = False, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    bl = min(52.0, d * 0.66)
    s = (mx - ux * bl / 2.0, my - uy * bl / 2.0)
    sw = _arc_sweep_ex(ux, uy, mirror)
    cmds = [f"M {p1[0]:.2f} {p1[1]:.2f}", f"L {s[0]:.2f} {s[1]:.2f}"]
    n = 4
    cw = bl / n
    for i in range(n):
        cx_, cy_ = s[0] + ux * cw * (i + 1), s[1] + uy * cw * (i + 1)
        cmds.append(f"A {cw / 2.0:.2f} {cw / 2.0:.2f} 0 0 {sw} {cx_:.2f} {cy_:.2f}")
    cmds.append(f"L {p2[0]:.2f} {p2[1]:.2f}")
    svg.path(" ".join(cmds), sw=2.4, dash=dash)
    if core:
        for extra in (0.0, -4.0):
            off = -10.5 + extra
            svg.line(
                mx - ux * (bl / 2.0 - 4.0) + nx * off, my - uy * (bl / 2.0 - 4.0) + ny * off,
                mx + ux * (bl / 2.0 - 4.0) + nx * off, my + uy * (bl / 2.0 - 4.0) + ny * off,
                sw=2.0,
            )
    return _obb(mx, my, ux, uy, nx, ny, bl / 2.0 + 2.0, 18.0 if core else cw / 2.0 + 4.0)


def _d_diode(svg: Svg, p1: Pt, p2: Pt, family: str = "D", dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    bl, bh = 22.0, 11.0
    b = (mx - ux * bl / 2.0, my - uy * bl / 2.0)
    t = (mx + ux * bl / 2.0, my + uy * bl / 2.0)
    svg.line(p1[0], p1[1], b[0], b[1], dash=dash)
    svg.line(t[0], t[1], p2[0], p2[1], dash=dash)
    tri = [(b[0] + nx * bh, b[1] + ny * bh), (b[0] - nx * bh, b[1] - ny * bh), (t[0], t[1])]

    if family in ("DIAC", "TRIAC"):
        tri2 = [(t[0] + nx * bh, t[1] + ny * bh), (t[0] - nx * bh, t[1] - ny * bh), (b[0], b[1])]
        svg.poly(tri, fill="#ffffff")
        svg.poly(tri2, fill="#ffffff")
        svg.line(b[0] + nx * bh, b[1] + ny * bh, b[0] - nx * bh, b[1] - ny * bh)
        svg.line(t[0] + nx * bh, t[1] + ny * bh, t[0] - nx * bh, t[1] - ny * bh)
        if family == "TRIAC":
            svg.line(t[0] - ux * 4.0, t[1] - uy * 4.0, t[0] - ux * 4.0 + nx * 20.0, t[1] - uy * 4.0 + ny * 20.0)
        return _obb(mx, my, ux, uy, nx, ny, bl / 2.0 + 4.0, 24.0)

    svg.poly(tri, fill="#ffffff")
    if family == "VARACTOR":
        svg.line(t[0] + nx * bh, t[1] + ny * bh, t[0] - nx * bh, t[1] - ny * bh, sw=2.6)
        svg.line(
            t[0] + ux * 4.0 + nx * bh, t[1] + uy * 4.0 + ny * bh,
            t[0] + ux * 4.0 - nx * bh, t[1] + uy * 4.0 - ny * bh, sw=2.6,
        )
    elif family == "ZENER":
        svg.path(
            f"M {t[0] + nx * bh + ux * 5.0:.2f} {t[1] + ny * bh + uy * 5.0:.2f} "
            f"L {t[0] + nx * bh:.2f} {t[1] + ny * bh:.2f} "
            f"L {t[0] - nx * bh:.2f} {t[1] - ny * bh:.2f} "
            f"L {t[0] - nx * bh - ux * 5.0:.2f} {t[1] - ny * bh - uy * 5.0:.2f}",
            sw=2.6,
        )
    elif family == "SCHOTTKY":
        svg.path(
            f"M {t[0] + nx * bh + ux * 6.0:.2f} {t[1] + ny * bh + uy * 6.0:.2f} "
            f"L {t[0] + nx * bh:.2f} {t[1] + ny * bh:.2f} "
            f"L {t[0] - nx * bh:.2f} {t[1] - ny * bh:.2f} "
            f"L {t[0] - nx * bh - ux * 6.0:.2f} {t[1] - ny * bh - uy * 6.0:.2f} "
            f"M {t[0] + nx * bh + ux * 6.0:.2f} {t[1] + ny * bh + uy * 6.0:.2f} "
            f"L {t[0] + nx * bh + ux * 6.0 - nx * 4.0:.2f} {t[1] + ny * bh + uy * 6.0 - ny * 4.0:.2f} "
            f"M {t[0] - nx * bh - ux * 6.0:.2f} {t[1] - ny * bh - uy * 6.0:.2f} "
            f"L {t[0] - nx * bh - ux * 6.0 + nx * 4.0:.2f} {t[1] - ny * bh - uy * 6.0 + ny * 4.0:.2f}",
            sw=2.4,
        )
    else:
        svg.line(t[0] + nx * bh, t[1] + ny * bh, t[0] - nx * bh, t[1] - ny * bh, sw=2.6)

    if family in ("LED", "PHOTOD"):
        for k in (-4.5, 4.5):
            near_x = mx + ux * k + nx * 13.0
            near_y = my + uy * k + ny * 13.0
            far_x = near_x + nx * 11.0 + ux * 6.0
            far_y = near_y + ny * 11.0 + uy * 6.0
            bx, by, ex, ey = (near_x, near_y, far_x, far_y) if family == "LED" else (far_x, far_y, near_x, near_y)
            svg.line(bx, by, ex, ey, sw=1.8)
            svg.arrow(ex, ey, math.atan2(ey - by, ex - bx), length=6.0)
        return _obb(mx, my, ux, uy, nx, ny, bl / 2.0 + 10.0, 28.0)

    if family == "SCR":
        gx, gy = t[0] - ux * 5.0, t[1] - uy * 5.0
        svg.line(gx, gy, gx + nx * 20.0, gy + ny * 20.0, sw=2.2)
        return _obb(mx, my, ux, uy, nx, ny, bl / 2.0 + 6.0, 24.0)

    return _obb(mx, my, ux, uy, nx, ny, bl / 2.0 + 4.0, bh + 5.0)


def _d_fuse(svg: Svg, p1: Pt, p2: Pt, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    bl, bh = min(40.0, d * 0.6), 12.0
    c = [(-bl / 2.0, -bh / 2.0), (bl / 2.0, -bh / 2.0), (bl / 2.0, bh / 2.0), (-bl / 2.0, bh / 2.0)]
    svg.poly([(mx + ux * a + nx * b, my + uy * a + ny * b) for a, b in c], fill="#ffffff")
    svg.line(p1[0], p1[1], mx - ux * bl / 2.0, my - uy * bl / 2.0, dash=dash)
    svg.line(mx + ux * bl / 2.0, my + uy * bl / 2.0, p2[0], p2[1], dash=dash)
    svg.line(mx - ux * bl / 2.0, my - uy * bl / 2.0, mx + ux * bl / 2.0, my + uy * bl / 2.0, sw=1.8)
    return _obb(mx, my, ux, uy, nx, ny, bl / 2.0 + 2.0, bh / 2.0 + 4.0)


def _d_pot(svg: Svg, p1: Pt, p2: Pt, dash=None, mirror: bool = False):
    bb = _d_r_iec(svg, p1, p2, dash=dash, mirror=mirror)
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    wx, wy = mx + nx * 26.0, my + ny * 26.0
    tx, ty = mx + nx * 8.0, my + ny * 8.0
    svg.line(wx, wy, tx, ty, sw=2.2)
    svg.arrow(tx, ty, math.atan2(-ny, -nx), length=7.0)
    return (min(bb[0], wx - 4.0), min(bb[1], wy - 4.0), max(bb[2], wx + 4.0), max(bb[3], wy + 4.0))


def _d_rheostat(svg: Svg, p1: Pt, p2: Pt, dash=None, mirror: bool = False):
    bb = _d_r(svg, p1, p2, dash=dash, mirror=mirror)
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    sx_, sy_ = mx - ux * 16.0 - nx * 14.0, my - uy * 16.0 - ny * 14.0
    ex_, ey_ = mx + ux * 18.0 + nx * 16.0, my + uy * 18.0 + ny * 16.0
    svg.line(sx_, sy_, ex_, ey_, sw=2.0)
    svg.arrow(ex_, ey_, math.atan2(ey_ - sy_, ex_ - sx_), length=6.5)
    return (
        min(bb[0], sx_, ex_) - 3.0, min(bb[1], sy_, ey_) - 3.0,
        max(bb[2], sx_, ex_) + 3.0, max(bb[3], sy_, ey_) + 3.0,
    )


def _d_r_diag(svg: Svg, p1: Pt, p2: Pt, arrows: int = 0, hook: bool = False, dash=None, mirror: bool = False):
    bb = _d_r_iec(svg, p1, p2, dash=dash, mirror=mirror)
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    dx_, dy_ = ux * 0.7 + nx * 0.7, uy * 0.7 + ny * 0.7
    sx_, sy_ = mx - dx_ * 20.0, my - dy_ * 20.0
    ex_, ey_ = mx + dx_ * 20.0, my + dy_ * 20.0
    svg.line(sx_, sy_, ex_, ey_, sw=2.0)
    if hook:
        svg.line(sx_, sy_, sx_ + ux * 7.0, sy_ + uy * 7.0, sw=2.0)
    if arrows:
        for k in (-5.0, 5.0):
            bx, by = mx + nx * 22.0 + ux * k, my + ny * 22.0 + uy * k
            ex2, ey2 = bx - nx * 11.0 - ux * 5.0, by - ny * 11.0 - uy * 5.0
            svg.line(bx, by, ex2, ey2, sw=1.8)
            svg.arrow(ex2, ey2, math.atan2(ey2 - by, ex2 - bx), length=5.5)
        bb = (bb[0], min(bb[1], my - 30.0), bb[2], max(bb[3], my + 30.0))
    return bb


def _d_crystal(svg: Svg, p1: Pt, p2: Pt, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    gap, pl = 16.0, 13.0
    a = (mx - ux * gap / 2.0, my - uy * gap / 2.0)
    b = (mx + ux * gap / 2.0, my + uy * gap / 2.0)
    svg.line(p1[0], p1[1], a[0], a[1], dash=dash)
    svg.line(b[0], b[1], p2[0], p2[1], dash=dash)
    svg.line(a[0] - nx * pl, a[1] - ny * pl, a[0] + nx * pl, a[1] + ny * pl, sw=2.6)
    svg.line(b[0] - nx * pl, b[1] - ny * pl, b[0] + nx * pl, b[1] + ny * pl, sw=2.6)
    c = [(-5.0, -8.0), (5.0, -8.0), (5.0, 8.0), (-5.0, 8.0)]
    svg.poly([(mx + ux * u + nx * v, my + uy * u + ny * v) for u, v in c], fill="#ffffff")
    return _obb(mx, my, ux, uy, nx, ny, gap / 2.0 + 7.0, pl + 3.0)


def _d_switch(svg: Svg, p1: Pt, p2: Pt, spdt: bool = False, push: bool = False, nc: bool = False, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    gap = min(30.0, d * 0.5)
    a = (mx - ux * gap / 2.0, my - uy * gap / 2.0)
    b = (mx + ux * gap / 2.0, my + uy * gap / 2.0)
    svg.line(p1[0], p1[1], a[0], a[1], dash=dash)
    svg.line(b[0], b[1], p2[0], p2[1], dash=dash)
    svg.circle(a[0], a[1], 3.2, fill="#ffffff")
    svg.circle(b[0], b[1], 3.2, fill="#ffffff")
    if push:
        off = -4.0 if nc else 10.0
        svg.line(a[0] + nx * off, a[1] + ny * off, b[0] + nx * off, b[1] + ny * off, sw=2.6)
        svg.line(mx + nx * off, my + ny * off, mx + nx * (off + 9.0), my + ny * (off + 9.0), sw=2.6)
        return _obb(mx, my, ux, uy, nx, ny, gap / 2.0 + 6.0, 22.0)
    if nc:
        svg.line(a[0], a[1], b[0] - nx * 2.5, b[1] - ny * 2.5, sw=2.6)
    else:
        svg.line(a[0], a[1], a[0] + ux * gap * 0.92 + nx * 13.0, a[1] + uy * gap * 0.92 + ny * 13.0, sw=2.6)
    if spdt:
        t2 = (b[0] + nx * 20.0, b[1] + ny * 20.0)
        svg.circle(t2[0], t2[1], 3.2, fill="#ffffff")
        return _obb(mx, my, ux, uy, nx, ny, gap / 2.0 + 8.0, 26.0)
    return _obb(mx, my, ux, uy, nx, ny, gap / 2.0 + 6.0, 18.0)


def _d_battery(svg: Svg, p1: Pt, p2: Pt, cells: int = 2, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    total = 12.0 * cells
    svg.line(p1[0], p1[1], mx - ux * total / 2.0, my - uy * total / 2.0, dash=dash)
    svg.line(mx + ux * total / 2.0, my + uy * total / 2.0, p2[0], p2[1], dash=dash)
    for i in range(cells):
        off = -total / 2.0 + 6.0 + i * 12.0
        cx_, cy_ = mx + ux * off, my + uy * off
        svg.line(cx_ - nx * 14.0, cy_ - ny * 14.0, cx_ + nx * 14.0, cy_ + ny * 14.0, sw=2.6)
        svg.line(
            cx_ + ux * 6.0 - nx * 7.0, cy_ + uy * 6.0 - ny * 7.0,
            cx_ + ux * 6.0 + nx * 7.0, cy_ + uy * 6.0 + ny * 7.0, sw=3.6,
        )
    return _obb(mx, my, ux, uy, nx, ny, total / 2.0 + 4.0, 16.0)


def _d_source(svg: Svg, p1: Pt, p2: Pt, kind: str = "V", dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    r = 17.5
    a = (mx - ux * r, my - uy * r)
    b = (mx + ux * r, my + uy * r)
    svg.line(p1[0], p1[1], a[0], a[1], dash=dash)
    svg.line(b[0], b[1], p2[0], p2[1], dash=dash)

    if kind in ("VCVS", "CCVS", "VCCS", "CCCS"):
        pts = [
            (mx - ux * r, my - uy * r),
            (mx + nx * r, my + ny * r),
            (mx + ux * r, my + uy * r),
            (mx - nx * r, my - ny * r),
        ]
        svg.poly(pts, fill="#ffffff", sw=2.3)
        if kind in ("VCVS", "CCVS"):
            svg.text(mx - ux * 7.5, my - uy * 7.5 + 4.0, "+", size=12.0)
            svg.text(mx + ux * 7.5, my + uy * 7.5 + 4.0, "−", size=12.0)
        else:
            svg.line(mx - ux * 8.0, my - uy * 8.0, mx + ux * 8.0, my + uy * 8.0, sw=2.1)
            svg.arrow(mx + ux * 8.5, my + uy * 8.5, math.atan2(uy, ux), length=6.0)
        return (mx - r, my - r, mx + r, my + r)

    svg.circle(mx, my, r, fill="#ffffff", sw=2.3)
    if kind == "V":
        svg.text(mx - ux * 8.0, my - uy * 8.0 + 4.0, "+", size=12.5)
        svg.text(mx + ux * 8.0, my + uy * 8.0 + 4.0, "−", size=12.5)
    elif kind == "V_EU":
        svg.line(a[0], a[1], b[0], b[1], sw=2.0)
    elif kind == "AC":
        pts = [
            (
                mx + ux * (-9.0 + 18.0 * i / 12.0) + nx * (6.5 * math.sin((-9.0 + 18.0 * i / 12.0) / 9.0 * math.pi)),
                my + uy * (-9.0 + 18.0 * i / 12.0) + ny * (6.5 * math.sin((-9.0 + 18.0 * i / 12.0) / 9.0 * math.pi)),
            )
            for i in range(13)
        ]
        svg.path("M " + " L ".join(f"{x:.2f} {y:.2f}" for x, y in pts), sw=2.0)
    elif kind == "I":
        svg.line(mx - ux * 8.5, my - uy * 8.5, mx + ux * 8.5, my + uy * 8.5, sw=2.2)
        svg.arrow(mx + ux * 9.0, my + uy * 9.0, math.atan2(uy, ux), length=6.5)
    elif kind == "PULSE":
        local = [(-9.0, 5.0), (-9.0, -5.0), (-2.0, -5.0), (-2.0, 5.0), (5.0, 5.0), (5.0, -5.0), (9.0, -5.0)]
        pts = [(mx + ux * aa + nx * bb, my + uy * aa + ny * bb) for aa, bb in local]
        svg.path("M " + " L ".join(f"{x:.2f} {y:.2f}" for x, y in pts), sw=2.0)
    return (mx - r, my - r, mx + r, my + r)


def _d_meter(svg: Svg, p1: Pt, p2: Pt, letter: str = "V", dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    r = 17.0
    svg.line(p1[0], p1[1], mx - ux * r, my - uy * r, dash=dash)
    svg.line(mx + ux * r, my + uy * r, p2[0], p2[1], dash=dash)
    svg.circle(mx, my, r, fill="#ffffff", sw=2.3)
    svg.text(mx, my + 5.0, letter, size=13.0)
    return (mx - r, my - r, mx + r, my + r)


def _d_lamp(svg: Svg, p1: Pt, p2: Pt, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    r = 17.0
    svg.line(p1[0], p1[1], mx - ux * r, my - uy * r, dash=dash)
    svg.line(mx + ux * r, my + uy * r, p2[0], p2[1], dash=dash)
    svg.circle(mx, my, r, fill="#ffffff", sw=2.3)
    svg.line(mx - r * 0.7, my - r * 0.7, mx + r * 0.7, my + r * 0.7, sw=1.8)
    svg.line(mx - r * 0.7, my + r * 0.7, mx + r * 0.7, my - r * 0.7, sw=1.8)
    return (mx - r, my - r, mx + r, my + r)


def _d_contact(svg: Svg, p1: Pt, p2: Pt, nc: bool = False, td: bool = False, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    gap, pl = 10.0, 12.0
    a = (mx - ux * gap / 2.0, my - uy * gap / 2.0)
    b = (mx + ux * gap / 2.0, my + uy * gap / 2.0)
    svg.line(p1[0], p1[1], a[0], a[1], dash=dash)
    svg.line(b[0], b[1], p2[0], p2[1], dash=dash)
    svg.line(a[0] - nx * pl, a[1] - ny * pl, a[0] + nx * pl, a[1] + ny * pl, sw=2.8)
    svg.line(b[0] - nx * pl, b[1] - ny * pl, b[0] + nx * pl, b[1] + ny * pl, sw=2.8)
    if nc:
        svg.line(
            mx - ux * 10.0 - nx * 12.0, my - uy * 10.0 - ny * 12.0,
            mx + ux * 10.0 + nx * 12.0, my + uy * 10.0 + ny * 12.0, sw=2.2,
        )
    if td:
        svg.line(mx, my - 2.0, mx - nx * 16.0, my - ny * 16.0, sw=1.8)
        svg.arrow(mx - nx * 16.0, my - ny * 16.0, math.atan2(-ny, -nx), length=5.5)
    return _obb(mx, my, ux, uy, nx, ny, gap / 2.0 + 8.0, pl + 8.0)


def _d_coil(svg: Svg, p1: Pt, p2: Pt, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    r = 16.0
    svg.line(p1[0], p1[1], mx - ux * r, my - uy * r, dash=dash)
    svg.line(mx + ux * r, my + uy * r, p2[0], p2[1], dash=dash)
    svg.circle(mx, my, r, fill="#ffffff", sw=2.3)
    return (mx - r, my - r, mx + r, my + r)


def _d_ol_heater(svg: Svg, p1: Pt, p2: Pt, dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    bl = 34.0
    s = (mx - ux * bl / 2.0, my - uy * bl / 2.0)
    e = (mx + ux * bl / 2.0, my + uy * bl / 2.0)
    svg.line(p1[0], p1[1], s[0], s[1], dash=dash)
    svg.line(e[0], e[1], p2[0], p2[1], dash=dash)
    pts = [
        s,
        (s[0] + ux * bl * 0.25 + nx * 9.0, s[1] + uy * bl * 0.25 + ny * 9.0),
        (s[0] + ux * bl * 0.50, s[1] + uy * bl * 0.50),
        (s[0] + ux * bl * 0.75 - nx * 9.0, s[1] + uy * bl * 0.75 - ny * 9.0),
        e,
    ]
    svg.poly(pts, close=False, sw=2.4)
    return _obb(mx, my, ux, uy, nx, ny, bl / 2.0 + 2.0, 12.0)


def _d_dc_armature(svg: Svg, p1: Pt, p2: Pt, letter: str = "M", dash=None, mirror: bool = False):
    ux, uy, d, nx, ny, mx, my = _seg_frame_ex(p1, p2, mirror)
    r = 19.0
    a = (mx - ux * (r + 5.0), my - uy * (r + 5.0))
    b = (mx + ux * (r + 5.0), my + uy * (r + 5.0))
    svg.line(p1[0], p1[1], a[0], a[1], dash=dash)
    svg.line(b[0], b[1], p2[0], p2[1], dash=dash)
    for sgn in (-1, 1):
        bx, by = mx + ux * (r + 2.5) * sgn, my + uy * (r + 2.5) * sgn
        c = [(-3.0, -6.0), (3.0, -6.0), (3.0, 6.0), (-3.0, 6.0)]
        svg.poly([(bx + ux * u + nx * v, by + uy * u + ny * v) for u, v in c], fill="#0f172a")
    svg.circle(mx, my, r, fill="#ffffff", sw=2.4)
    svg.text(mx, my + 5.0, letter, size=14.0)
    return _obb(mx, my, ux, uy, nx, ny, r + 7.0, r + 4.0)


TWO_PIN: Dict[str, Callable[..., Tuple[float, float, float, float]]] = {
    "R": _d_r,
    "R_IEC": _d_r_iec,
    "C": _d_c,
    "CPOL": lambda s, a, b, dash=None, mirror=False: _d_c(s, a, b, True, dash, mirror),
    "L": _d_l,
    "LCORE": lambda s, a, b, dash=None, mirror=False: _d_l(s, a, b, True, dash, mirror),
    "D": _d_diode,
    "ZENER": lambda s, a, b, dash=None, mirror=False: _d_diode(s, a, b, "ZENER", dash, mirror),
    "SCHOTTKY": lambda s, a, b, dash=None, mirror=False: _d_diode(s, a, b, "SCHOTTKY", dash, mirror),
    "LED": lambda s, a, b, dash=None, mirror=False: _d_diode(s, a, b, "LED", dash, mirror),
    "PHOTOD": lambda s, a, b, dash=None, mirror=False: _d_diode(s, a, b, "PHOTOD", dash, mirror),
    "VARACTOR": lambda s, a, b, dash=None, mirror=False: _d_diode(s, a, b, "VARACTOR", dash, mirror),
    "DIAC": lambda s, a, b, dash=None, mirror=False: _d_diode(s, a, b, "DIAC", dash, mirror),
    "TRIAC": lambda s, a, b, dash=None, mirror=False: _d_diode(s, a, b, "TRIAC", dash, mirror),
    "SCR": lambda s, a, b, dash=None, mirror=False: _d_diode(s, a, b, "SCR", dash, mirror),
    "FUSE": _d_fuse,
    "POT": _d_pot,
    "RHEOSTAT": _d_rheostat,
    "VARISTOR": lambda s, a, b, dash=None, mirror=False: _d_r_diag(s, a, b, 0, True, dash, mirror),
    "THERM": lambda s, a, b, dash=None, mirror=False: _d_r_diag(s, a, b, 0, True, dash, mirror),
    "LDR": lambda s, a, b, dash=None, mirror=False: _d_r_diag(s, a, b, 2, False, dash, mirror),
    "CRYSTAL": _d_crystal,
    "SWITCH": _d_switch,
    "SWITCH_NC": lambda s, a, b, dash=None, mirror=False: _d_switch(s, a, b, False, False, True, dash, mirror),
    "SPDT": lambda s, a, b, dash=None, mirror=False: _d_switch(s, a, b, True, False, False, dash, mirror),
    "PUSH": lambda s, a, b, dash=None, mirror=False: _d_switch(s, a, b, False, True, False, dash, mirror),
    "PB_NO": lambda s, a, b, dash=None, mirror=False: _d_switch(s, a, b, False, True, False, dash, mirror),
    "PB_NC": lambda s, a, b, dash=None, mirror=False: _d_switch(s, a, b, False, True, True, dash, mirror),
    "CONTACT_NO": lambda s, a, b, dash=None, mirror=False: _d_contact(s, a, b, False, False, dash, mirror),
    "CONTACT_NC": lambda s, a, b, dash=None, mirror=False: _d_contact(s, a, b, True, False, dash, mirror),
    "TD_NO": lambda s, a, b, dash=None, mirror=False: _d_contact(s, a, b, False, True, dash, mirror),
    "TD_NC": lambda s, a, b, dash=None, mirror=False: _d_contact(s, a, b, True, True, dash, mirror),
    "COIL": _d_coil,
    "OL_HEATER": _d_ol_heater,
    "MOTOR": lambda s, a, b, dash=None, mirror=False: _d_dc_armature(s, a, b, "M", dash, mirror),
    "GEN": lambda s, a, b, dash=None, mirror=False: _d_dc_armature(s, a, b, "G", dash, mirror),
    "BATTERY": _d_battery,
    "V": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "V", dash, mirror),
    "V_EU": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "V_EU", dash, mirror),
    "AC": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "AC", dash, mirror),
    "I": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "I", dash, mirror),
    "PULSE": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "PULSE", dash, mirror),
    "BV": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "VCVS", dash, mirror),
    "BI": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "VCCS", dash, mirror),
    "VCVS": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "VCVS", dash, mirror),
    "VCCS": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "VCCS", dash, mirror),
    "CCVS": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "CCVS", dash, mirror),
    "CCCS": lambda s, a, b, dash=None, mirror=False: _d_source(s, a, b, "CCCS", dash, mirror),
    "METER_V": lambda s, a, b, dash=None, mirror=False: _d_meter(s, a, b, "V", dash, mirror),
    "METER_A": lambda s, a, b, dash=None, mirror=False: _d_meter(s, a, b, "A", dash, mirror),
    "METER_OHM": lambda s, a, b, dash=None, mirror=False: _d_meter(s, a, b, "Ω", dash, mirror),
    "LAMP": _d_lamp,
    "WIRE": lambda s, a, b, dash=None, mirror=False: (
        s.line(a[0], a[1], b[0], b[1], dash=dash),
        (min(a[0], b[0]), min(a[1], b[1]), max(a[0], b[0]), max(a[1], b[1])),
    )[1],
    "OPEN": lambda s, a, b, dash=None, mirror=False: (
        min(a[0], b[0]), min(a[1], b[1]), max(a[0], b[0]), max(a[1], b[1]),
    ),
}


# ----------------------------------------------------------------------------
# ۹. چارچوب محلی المان‌های چندپینه (_Local)
# ----------------------------------------------------------------------------
class _Local:
    def __init__(self, svg: Svg, cx: float, cy: float, rot: float = 0.0, xscale: float = 1.0, yscale: float = 1.0):
        self.svg = svg
        self.cx, self.cy = cx, cy
        a = math.radians(rot)
        self.ca, self.sa = math.cos(a), math.sin(a)
        self.xs, self.ys = float(xscale), float(yscale)
        self.pins: Dict[str, Pt] = {}
        self.x0 = self.y0 = 1e9
        self.x1 = self.y1 = -1e9

    def R(self, dx: float, dy: float) -> Pt:
        sx, sy = dx * self.xs, dy * self.ys
        return (self.cx + sx * self.ca - sy * self.sa, self.cy + sx * self.sa + sy * self.ca)

    def _ext(self, pts):
        for x, y in pts:
            self.x0, self.y0 = min(self.x0, x), min(self.y0, y)
            self.x1, self.y1 = max(self.x1, x), max(self.y1, y)

    def L(self, x1, y1, x2, y2, **kw):
        p, q = self.R(x1, y1), self.R(x2, y2)
        self._ext([p, q])
        self.svg.line(p[0], p[1], q[0], q[1], **kw)

    def P(self, pts, close=True, **kw):
        rp = [self.R(x, y) for x, y in pts]
        self._ext(rp)
        self.svg.poly(rp, close=close, **kw)

    def RECT(self, x, y, w, h, rx=0.0, **kw):
        if rx and abs(self.sa) < 1e-9 and self.xs > 0 and self.ys > 0:
            p = self.R(x, y)
            self._ext([p, self.R(x + w, y + h)])
            self.svg.rect(p[0], p[1], w * self.xs, h * self.ys, rx=rx, **kw)
        else:
            self.P([(x, y), (x + w, y), (x + w, y + h), (x, y + h)], **kw)

    def CIRC(self, x, y, r, **kw):
        p = self.R(x, y)
        self._ext([self.R(x - r, y - r), self.R(x + r, y + r)])
        self.svg.circle(p[0], p[1], r, **kw)

    def ARC(self, cx, cy, r, a0, a1, n=18, **kw):
        pts = [
            (cx + r * math.cos(math.radians(a0 + (a1 - a0) * i / n)),
             cy + r * math.sin(math.radians(a0 + (a1 - a0) * i / n)))
            for i in range(n + 1)
        ]
        self.P(pts, close=False, **kw)

    def QBEZ(self, p0: Pt, p1: Pt, p2: Pt, n: int = 16, **kw):
        pts = []
        for i in range(n + 1):
            t = i / n
            mt = 1.0 - t
            pts.append((
                mt * mt * p0[0] + 2.0 * mt * t * p1[0] + t * t * p2[0],
                mt * mt * p0[1] + 2.0 * mt * t * p1[1] + t * t * p2[1],
            ))
        self.P(pts, close=False, **kw)

    def CBEZ(self, p0: Pt, p1: Pt, p2: Pt, p3: Pt, n: int = 18, **kw):
        pts = []
        for i in range(n + 1):
            t = i / n
            mt = 1.0 - t
            pts.append((
                mt**3 * p0[0] + 3 * mt**2 * t * p1[0] + 3 * mt * t**2 * p2[0] + t**3 * p3[0],
                mt**3 * p0[1] + 3 * mt**2 * t * p1[1] + 3 * mt * t**2 * p2[1] + t**3 * p3[1],
            ))
        self.P(pts, close=False, **kw)

    def ARROW(self, tip: Pt, ang_local: float, length: float = 6.5):
        t1 = (tip[0] + length * math.cos(ang_local + 2.55), tip[1] + length * math.sin(ang_local + 2.55))
        t2 = (tip[0] + length * math.cos(ang_local - 2.55), tip[1] + length * math.sin(ang_local - 2.55))
        self.P([tip, t1, t2], fill=INK, stroke=INK, sw=1.0)

    def T(self, x, y, s, size=11.0, anchor="middle", **kw):
        p = self.R(x, y)
        rot = math.degrees(math.atan2(self.sa, self.ca))
        extra = kw.pop("rotate", None)
        total = (rot if abs(rot) > 1.0 else 0.0) + (extra or 0.0)
        self.svg.text(p[0], p[1], s, size=size, anchor=anchor, rotate=total if abs(total) > 1.0 else None, **kw)

    def pin(self, name: str, x: float, y: float, stub: float = 0.0, dx: float = 0.0, dy: float = 0.0) -> Pt:
        p = self.R(x, y)
        self._ext([p])
        if stub:
            q = self.R(x + dx * stub, y + dy * stub)
            self.svg.line(p[0], p[1], q[0], q[1])
            self._ext([q])
            self.pins[name] = q
            return q
        self.pins[name] = p
        return p

    def bbox(self) -> Tuple[float, float, float, float]:
        if self.x0 > self.x1:
            return (self.cx - 10.0, self.cy - 10.0, self.cx + 10.0, self.cy + 10.0)
        return (self.x0, self.y0, self.x1, self.y1)


# ----------------------------------------------------------------------------
# ۱۰. کتابخانهٔ المان‌های چندپینه (ترانزیستور، آپ‌امپ، ترانس، کنترل، گیت و آی‌سی)
# ----------------------------------------------------------------------------
def _m_bjt(loc: _Local, pnp: bool, substrate: bool = False):
    loc.L(-16, 0, -6, 0)
    loc.L(-6, -12, -6, 12, sw=3.0)
    loc.L(-6, -6, 8, -14)
    loc.L(-6, 6, 8, 14)
    if pnp:
        tip = (-6.0 + 0.35 * 14.0, 6.0 + 0.35 * 8.0)
        loc.ARROW(tip, math.atan2(-8.0, -14.0), length=6.5)
    else:
        loc.ARROW((8.0, 14.0), math.atan2(8.0, 14.0), length=7.0)
    loc.pin("B", -16, 0)
    loc.pin("C", 8, -14, stub=8, dy=-1)
    loc.pin("E", 8, 14, stub=8, dy=1)
    if substrate:
        loc.L(4, 0, 13, 0, dash="3 2")
        loc.pin("SUB", 13, 0, stub=12, dx=1)
    loc.pins["collector"], loc.pins["base"], loc.pins["emitter"] = loc.pins["C"], loc.pins["B"], loc.pins["E"]


def _m_fet(loc: _Local, p_ch: bool = False, jfet: bool = False, igbt: bool = False, bulk: bool = False):
    if jfet:
        loc.L(-16, 0, -5, 0)
        loc.L(-5, -13, -5, 13, sw=2.8)
        loc.L(-5, -10, 10, -10)
        loc.L(-5, 10, 10, 10)
        loc.L(10, -10, 10, -14)
        loc.L(10, 10, 10, 14)
        if not p_ch:
            loc.ARROW((-5.0, 0.0), 0.0, length=6.0)
        else:
            loc.ARROW((-13.0, 0.0), math.pi, length=6.0)
        loc.pin("G", -16, 0)
        loc.pin("D", 10, -14, stub=6, dy=-1)
        loc.pin("S", 10, 14, stub=6, dy=1)
        return
    loc.L(-16, 0, -10, 0)
    loc.L(-10, -12, -10, 12, sw=2.6)
    for y0, y1 in ((-13, -7), (-3, 3), (7, 13)):
        loc.L(-5, y0, -5, y1, sw=2.8)
    loc.L(-5, -10, 10, -10)
    loc.L(-5, 0, 10, 0)
    loc.L(-5, 10, 10, 10)
    loc.L(10, -10, 10, -14)
    loc.L(10, 10 if bulk else 0, 10, 14)
    if bulk:
        loc.pin("B", 10, 0, stub=12, dx=1)
    if not p_ch:
        loc.ARROW((-4.0, 0.0), math.pi, length=6.5)
    else:
        loc.ARROW((6.0, 0.0), 0.0, length=6.5)
    loc.pin("G", -16, 0)
    loc.pin("D", 10, -14, stub=6, dy=-1)
    loc.pin("S", 10, 14, stub=6, dy=1)
    if igbt:
        loc.pins["C"], loc.pins["E"] = loc.pins["D"], loc.pins["S"]


def _m_ujt(loc: _Local):
    loc.CIRC(0, 0, 13, fill="#ffffff")
    loc.L(-16, 0, -4, 0)
    loc.L(-4, -4, 6, -9)
    loc.ARROW((6.0, -9.0), math.atan2(-5.0, 10.0), length=6.0)
    loc.L(0, -13, 0, -18)
    loc.L(0, 13, 0, 18)
    loc.pin("E", -16, 0)
    loc.pin("B2", 0, -18, stub=4, dy=-1)
    loc.pin("B1", 0, 18, stub=4, dy=1)


def _m_darl(loc: _Local):
    loc.L(-16, 0, -6, 0)
    loc.L(-6, -10, -6, 10, sw=2.6)
    loc.L(-6, -5, 4, -11)
    loc.L(-6, 5, 4, 11)
    loc.L(4, -11, 4, -16)
    loc.L(4, 11, 10, 16)
    loc.L(4, 0, 12, 0)
    loc.L(12, -8, 12, 8, sw=2.6)
    loc.L(12, -4, 20, -10)
    loc.L(12, 4, 20, 10)
    loc.ARROW((20.0, 10.0), math.atan2(6.0, 8.0), length=6.0)
    loc.L(4, -16, 20, -16)
    loc.L(20, -16, 20, -10)
    loc.L(20, 10, 20, 16)
    loc.L(10, 16, 20, 16)
    loc.pin("B", -16, 0)
    loc.pin("C", 20, -16, stub=6, dy=-1)
    loc.pin("E", 20, 16, stub=6, dy=1)


def _m_opto(loc: _Local):
    loc.RECT(-24, -20, 48, 40, rx=4)
    loc.L(-32, -10, -14, -10)
    loc.L(-32, 10, -14, 10)
    loc.P([(-14, -10), (-14, -2), (-6, -6)], fill="#ffffff")
    loc.L(-6, -10, -6, -2, sw=2.4)
    loc.L(-14, 10, -6, 10, sw=2.4)
    loc.P([(6, -12), (6, 12)], close=False, sw=2.4)
    loc.L(6, -6, 14, -12)
    loc.L(6, 6, 14, 12)
    loc.L(14, -12, 14, -16)
    loc.L(14, 12, 14, 16)
    loc.L(-2, -4, 4, -2, sw=1.4)
    loc.L(-2, 2, 4, 4, sw=1.4)
    loc.pin("A", -32, -10)
    loc.pin("K", -32, 10)
    loc.pin("C", 14, -16, stub=6, dy=-1)
    loc.pin("E", 14, 16, stub=6, dy=1)


def _m_opamp(loc: _Local):
    loc.P([(-25, -22), (-25, 22), (25, 0)], fill="#ffffff")
    loc.L(-33, -11, -25, -11)
    loc.L(-33, 11, -25, 11)
    loc.L(25, 0, 33, 0)
    loc.T(-20, -8, "−", size=13)
    loc.T(-20, 14, "+", size=13)
    loc.pin("IN-", -33, -11)
    loc.pin("IN+", -33, 11)
    loc.pin("OUT", 33, 0)
    loc.pins["-"], loc.pins["+"], loc.pins["out"] = loc.pins["IN-"], loc.pins["IN+"], loc.pins["OUT"]
    loc.L(-6, -22, -6, -28)
    loc.L(-6, 22, -6, 28)
    loc.pin("V+", -6, -28)
    loc.pin("V-", -6, 28)


def _m_sum(loc: _Local):
    """گره جمع‌کنندهٔ سیستم‌های کنترلی (Summing Junction ⊕) با ۴ پورت W/E/N/S."""
    r = 16.0
    loc.CIRC(0, 0, r, fill="#ffffff", sw=2.2)
    loc.L(-r * 0.707, -r * 0.707, r * 0.707, r * 0.707, sw=1.5)
    loc.L(-r * 0.707, r * 0.707, r * 0.707, -r * 0.707, sw=1.5)
    loc.pin("W", -r, 0)
    loc.pin("E", r, 0)
    loc.pin("N", 0, -r)
    loc.pin("S", 0, r)
    loc.pins["west"], loc.pins["east"], loc.pins["north"], loc.pins["south"] = (
        loc.pins["W"], loc.pins["E"], loc.pins["N"], loc.pins["S"]
    )


def _m_icbox(
    loc: _Local,
    title: str,
    left: List[str],
    right: List[str],
    top: Optional[List[str]] = None,
    bottom: Optional[List[str]] = None,
    min_w: float = 68.0,
    pin_pitch: float = 18.0,
    sub: str = "",
):
    top = top or []
    bottom = bottom or []
    nl, nr, nt, nb = len(left), len(right), len(top), len(bottom)
    h = max(36.0, max(nl, nr) * pin_pitch + 18.0)
    w = max(min_w, 10.5 * len(title) + 34.0, max(nt, nb) * 26.0 + 20.0)
    loc.RECT(-w / 2.0, -h / 2.0, w, h, rx=4.0)
    loc.T(0, -2 if sub else 4, title, size=11.5)
    if sub:
        loc.T(0, 12, sub, size=9.0, weight="normal")

    def _is_clk(nm: str) -> bool:
        return nm.upper().lstrip("/~") in ("CLK", "CK", "CP", "CLOCK")

    def _is_inv(nm: str) -> bool:
        return nm.startswith(("/", "~")) or nm.endswith(("'", "_N", "_B"))

    for i, name in enumerate(left):
        y = -h / 2.0 + (i + 1) * h / (nl + 1)
        inv = _is_inv(name)
        clk = _is_clk(name)
        if inv:
            loc.L(-w / 2.0 - 12, y, -w / 2.0 - 6, y)
            loc.CIRC(-w / 2.0 - 3, y, 3.0, fill="#ffffff", sw=1.8)
            loc.pin(name, -w / 2.0 - 12, y)
        else:
            loc.L(-w / 2.0 - 12, y, -w / 2.0, y)
            loc.pin(name, -w / 2.0 - 12, y)
        if clk:
            loc.P([(-w / 2.0, y - 4), (-w / 2.0 + 6, y), (-w / 2.0, y + 4)], close=False, sw=1.6)
            loc.T(-w / 2.0 + 8, y + 3.5, name, size=8.8, anchor="start", weight="normal")
        else:
            loc.T(-w / 2.0 + 4, y + 3.5, name, size=9.0, anchor="start", weight="normal")

    for i, name in enumerate(right):
        y = -h / 2.0 + (i + 1) * h / (nr + 1)
        if _is_inv(name):
            loc.CIRC(w / 2.0 + 3, y, 3.0, fill="#ffffff", sw=1.8)
            loc.L(w / 2.0 + 6, y, w / 2.0 + 12, y)
            loc.pin(name, w / 2.0 + 12, y)
        else:
            loc.L(w / 2.0, y, w / 2.0 + 12, y)
            loc.pin(name, w / 2.0 + 12, y)
        loc.T(w / 2.0 - 4, y + 3.5, name, size=9.0, anchor="end", weight="normal")

    for i, name in enumerate(top):
        x = -w / 2.0 + (i + 1) * w / (nt + 1)
        loc.L(x, -h / 2.0 - 12, x, -h / 2.0)
        loc.pin(name, x, -h / 2.0 - 12)
        loc.T(x, -h / 2.0 - 3, name, size=8.8, anchor="end", weight="normal", rotate=-90)

    for i, name in enumerate(bottom):
        x = -w / 2.0 + (i + 1) * w / (nb + 1)
        loc.L(x, h / 2.0, x, h / 2.0 + 12)
        loc.pin(name, x, h / 2.0 + 12)
        if _is_clk(name):
            loc.P([(x - 4, h / 2.0), (x, h / 2.0 - 6), (x + 4, h / 2.0)], close=False, sw=1.6)
        loc.T(x, h / 2.0 + 3, name, size=8.8, anchor="start", weight="normal", rotate=-90)


def _ren(loc: _Local, mapping: Dict[str, str]):
    for k, v in mapping.items():
        if v in loc.pins:
            loc.pins[k] = loc.pins[v]


def _m_555(loc: _Local):
    _m_icbox(loc, "555", ["TRIG", "THR", "DIS", "CTRL"], ["OUT", "RST_N", "VCC"], bottom=["GND"])
    _ren(loc, {"1": "GND", "2": "TRIG", "3": "OUT", "4": "RST_N", "5": "CTRL", "6": "THR", "7": "DIS", "8": "VCC"})


def _m_reg(loc: _Local, title: str = "7805"):
    _m_icbox(loc, title, ["IN"], ["OUT"], bottom=["GND"], min_w=56)
    _ren(loc, {"1": "IN", "2": "GND", "3": "OUT"})


def _m_xformer(loc: _Local, core: bool = True, polarity: bool = True):
    for sgn in (-1, 1):
        x = -12.0 * sgn
        for i in range(3):
            y0 = -15.0 + i * 10.0
            pts = [
                (x + sgn * 5.5 * math.sin(math.pi * k / 8.0) * -1.0, y0 + 5.0 - 5.0 * math.cos(math.pi * k / 8.0))
                for k in range(9)
            ]
            loc.P(pts, close=False, sw=2.2)
        loc.L(x, -15, x, -24)
        loc.L(x, 15, x, 24)
        if sgn == -1:
            loc.pin("P1", x, -24)
            loc.pin("P2", x, 24)
        else:
            loc.pin("S1", x, -24)
            loc.pin("S2", x, 24)
    if core:
        loc.L(-3, -20, -3, 20, sw=2.0)
        loc.L(3, -20, 3, 20, sw=2.0)
    if polarity:
        loc.CIRC(-17, -14, 2.2, fill=INK, stroke=INK, sw=1)
        loc.CIRC(17, -14, 2.2, fill=INK, stroke=INK, sw=1)


def _m_xformer_multi(loc: _Local):
    for i in range(4):
        y0 = -28.0 + i * 14.0
        pts = [
            (-14.0 + 6.0 * math.sin(math.pi * k / 8.0), y0 + 7.0 - 7.0 * math.cos(math.pi * k / 8.0))
            for k in range(9)
        ]
        loc.P(pts, close=False, sw=2.2)
    loc.L(-14, -28, -26, -28)
    loc.L(-14, 28, -26, 28)
    loc.CIRC(-20, -22, 2.4, fill=INK, stroke=INK, sw=1)
    loc.pin("P1", -26, -28)
    loc.pin("P2", -26, 28)
    loc.L(-3, -34, -3, 34, sw=2.2)
    loc.L(3, -34, 3, 34, sw=2.2)
    for lbl, y_top in (("X", -32.0), ("Y", -8.0), ("Z", 16.0)):
        for i in range(2):
            y0 = y_top + i * 8.0
            pts = [
                (14.0 - 5.0 * math.sin(math.pi * k / 8.0), y0 + 4.0 - 4.0 * math.cos(math.pi * k / 8.0))
                for k in range(9)
            ]
            loc.P(pts, close=False, sw=2.1)
        loc.L(14, y_top, 26, y_top)
        loc.L(14, y_top + 16, 26, y_top + 16)
        loc.CIRC(20, y_top + 4, 2.2, fill=INK, stroke=INK, sw=1)
        loc.pin(f"{lbl}1", 26, y_top)
        loc.pin(f"{lbl}2", 26, y_top + 16)


def _m_relay(loc: _Local):
    loc.RECT(-8, -18, 16, 36, rx=2)
    for i in range(3):
        y = -12 + i * 10
        loc.L(-8, y + 5, -2, y + 2, sw=1.6)
        loc.L(-2, y + 2, -8, y - 1, sw=1.6)
    loc.L(-8, -9, -20, -9)
    loc.L(-8, 9, -20, 9)
    loc.pin("COIL1", -20, -9)
    loc.pin("COIL2", -20, 9)
    loc.CIRC(12, 12, 2.6, fill="#ffffff")
    loc.CIRC(12, -12, 2.6, fill="#ffffff")
    loc.CIRC(24, 0, 2.6, fill="#ffffff")
    loc.L(12, 12, 22, -2, sw=2.4)
    loc.L(12, -12, 12, -20)
    loc.L(24, 0, 24, -8)
    loc.pin("COM", 12, 12, stub=6, dy=1)
    loc.pin("NC", 12, -20)
    loc.pin("NO", 24, -8)


def _m_rotary_yd(loc: _Local):
    _m_icbox(loc, "Y-Δ SW", ["U1", "V1", "W1"], ["U2", "V2", "W2"], top=["L1", "L2", "L3"], min_w=76)


def _m_starter_4pt(loc: _Local):
    _m_icbox(loc, "4-PT STARTER", ["L1", "L2"], ["A", "F"], min_w=96)


def _m_heatsink(loc: _Local):
    loc.L(-20, 10, 20, 10, sw=2.6)
    for x in range(-16, 17, 8):
        loc.L(x, 10, x, -6, sw=2.2)
    loc.pin("TAB", 0, 10, stub=8, dy=1)


def _m_scope(loc: _Local):
    loc.RECT(-30, -22, 60, 44, rx=4)
    loc.RECT(-24, -16, 32, 26, fill="#eef2ff", sw=1.4)
    pts = [(-22, 4), (-16, 4), (-16, -8), (-8, -8), (-8, 4), (0, 4), (0, -8), (6, -8)]
    loc.P(pts, close=False, sw=1.6, stroke="#0072b2")
    loc.CIRC(16, -8, 3, sw=1.4)
    loc.CIRC(16, 2, 3, sw=1.4)
    loc.pin("CH1", -30, -8, stub=8, dx=-1)
    loc.pin("CH2", -30, 8, stub=8, dx=-1)
    loc.T(0, 20, "SCOPE", size=9, weight="normal")


def _m_siggen(loc: _Local):
    loc.RECT(-26, -18, 52, 36, rx=4)
    loc.CIRC(-8, 0, 9, sw=1.6)
    pts = [(-8 + (-6 + 12 * i / 12.0), 4.5 * math.sin((-6 + 12 * i / 12.0) / 6.0 * math.pi)) for i in range(13)]
    loc.P(pts, close=False, sw=1.5)
    loc.CIRC(12, -6, 3, sw=1.4)
    loc.CIRC(12, 6, 3, sw=1.4)
    loc.pin("OUT", 26, 0, stub=8, dx=1)
    loc.T(0, 16, "SIG GEN", size=8.5, weight="normal")


def _m_psu(loc: _Local):
    loc.RECT(-28, -18, 56, 36, rx=4)
    loc.T(-6, 2, "AC", size=10)
    loc.L(2, -12, 2, 12, sw=1.6)
    loc.T(14, -2, "+", size=12)
    loc.T(14, 10, "−", size=12)
    loc.pin("AC1", -28, -8, stub=8, dx=-1)
    loc.pin("AC2", -28, 8, stub=8, dx=-1)
    loc.pin("V+", 28, -8, stub=8, dx=1)
    loc.pin("V-", 28, 8, stub=8, dx=1)


def _m_conn(loc: _Local, n: int = 3):
    for i in range(n):
        y = -8 * (n - 1) / 2.0 + i * 8
        loc.CIRC(0, y, 3, fill="#ffffff", sw=2)
        loc.L(0, y, 10, y)
        loc.pin(str(i + 1), 10, y)
    loc.RECT(-6, -8 * (n - 1) / 2.0 - 6, 8, 8 * (n - 1) + 12, fill="none", sw=1.6)


MULTI_PIN: Dict[str, Callable[[_Local], None]] = {
    "NPN": lambda loc: _m_bjt(loc, False),
    "PNP": lambda loc: _m_bjt(loc, True),
    "NMOS": lambda loc: _m_fet(loc, False),
    "PMOS": lambda loc: _m_fet(loc, True),
    "NJFET": lambda loc: _m_fet(loc, False, True),
    "PJFET": lambda loc: _m_fet(loc, True, True),
    "IGBT": lambda loc: _m_fet(loc, False, False, True),
    "UJT": _m_ujt,
    "DARL": _m_darl,
    "OPTO": _m_opto,
    "OPAMP": _m_opamp,
    "SUM": _m_sum,
    "NE555": _m_555,
    "REG": _m_reg,
    "XFORMER": _m_xformer,
    "XFORMER_MULTI": _m_xformer_multi,
    "RELAY": _m_relay,
    "ROTARY_YD": _m_rotary_yd,
    "STARTER_4PT": _m_starter_4pt,
    "HEATSINK": _m_heatsink,
    "SCOPE": _m_scope,
    "SIGGEN": _m_siggen,
    "PSU": _m_psu,
    "CONN3": _m_conn,
}

GATE_SHAPES = {"AND", "OR", "NAND", "NOR", "XOR", "XNOR", "NOT", "BUF", "TRI", "SCHMITT"}


def _m_gate(loc: _Local, g: str, nin: int = 2):
    bubble_out = g in ("NAND", "NOR", "XNOR", "NOT")
    base = g[1:] if g in ("NAND", "NOR") else ("XOR" if g == "XNOR" else g)
    h = max(26.0, 12.0 * max(nin, 2))
    w = max(36.0, h / 2.0 + 14.0) if base == "AND" else 36.0
    x_back = -w / 2.0
    x_nose = w / 2.0
    if base == "AND":
        x_arc = x_nose - h / 2.0
        loc.P([(x_back, -h / 2.0), (x_arc, -h / 2.0)], close=False, sw=2.4)
        loc.ARC(x_arc, 0.0, h / 2.0, -90.0, 90.0, sw=2.4)
        loc.P([(x_arc, h / 2.0), (x_back, h / 2.0)], close=False, sw=2.4)
        loc.L(x_back, -h / 2.0, x_back, h / 2.0, sw=2.4)
        lead_x = x_back
    elif base in ("OR", "XOR"):
        loc.QBEZ((x_back, -h / 2.0), (x_back + 11.0, 0.0), (x_back, h / 2.0), sw=2.4)
        loc.CBEZ((x_back, -h / 2.0), (2.0, -h / 2.0), (x_nose - 5.0, -h * 0.28), (x_nose, 0.0), sw=2.4)
        loc.CBEZ((x_back, h / 2.0), (2.0, h / 2.0), (x_nose - 5.0, h * 0.28), (x_nose, 0.0), sw=2.4)
        if base == "XOR":
            x_xor = x_back - 6.0
            loc.QBEZ((x_xor, -h / 2.0), (x_xor + 11.0, 0.0), (x_xor, h / 2.0), sw=2.4)
            lead_x = x_xor
        else:
            lead_x = x_back
    else:
        x_nose = w / 2.0 - 4.0
        loc.P([(x_back, -h / 2.0), (x_nose, 0.0), (x_back, h / 2.0)], fill="#ffffff", sw=2.4)
        lead_x = x_back

    bx = x_nose
    if bubble_out:
        loc.CIRC(bx + 3.6, 0.0, 3.6, fill="#ffffff", sw=2.0)
        bx += 7.2
    if g == "TRI":
        loc.L(0.0, -h / 2.0 - 10.0, 0.0, -h * 0.24, sw=2.0)
        loc.pin("EN", 0.0, -h / 2.0 - 10.0)
    if g == "SCHMITT":
        loc.P([(-9, 4), (-3, 4), (-3, -4), (2, -4)], close=False, sw=1.6)
        loc.P([(-6, 4), (-6, -1), (0, -1)], close=False, sw=1.6)

    n_eff = 1 if base in ("NOT", "BUF", "TRI", "SCHMITT") else max(nin, 1)
    for i in range(n_eff):
        y = 0.0 if n_eff == 1 else (-h / 2.0 + (i + 0.5) * h / n_eff)
        if base in ("OR", "XOR"):
            t = (y + h / 2.0) / h
            attach_x = lead_x + 2.0 * (1.0 - t) * t * 11.0
        else:
            attach_x = lead_x
        loc.L(lead_x - 11.0, y, attach_x, y, sw=2.2)
        loc.pin(f"in{i + 1}", lead_x - 11.0, y)
    loc.pins["in"] = loc.pins["in1"]
    loc.L(bx, 0.0, bx + 11.0, 0.0, sw=2.2)
    loc.pin("out", bx + 11.0, 0.0)


MULTI_PIN.update({g: (lambda gg: (lambda loc: _m_gate(loc, gg, 2)))(g) for g in GATE_SHAPES})

IC_DEFS: Dict[str, Tuple[str, List[str], List[str], List[str], List[str]]] = {
    "SRFF": ("SR FF", ["S", "R", "CLK"], ["Q", "Q'"], [], []),
    "JKFF": ("JK FF", ["J", "K", "CLK"], ["Q", "Q'"], [], []),
    "DFF": ("D FF", ["D", "CLK", "RST_N"], ["Q", "Q'"], [], []),
    "TFF": ("T FF", ["T", "CLK"], ["Q", "Q'"], [], []),
    "LATCH": ("LATCH", ["D", "EN"], ["Q", "Q'"], [], []),
    "MV_AST": ("ASTABLE", ["TRIG"], ["OUT"], [], []),
    "MV_MONO": ("MONOSTABLE", ["TRIG"], ["OUT"], [], []),
    "MV_BI": ("BISTABLE", ["S", "R"], ["Q", "Q'"], [], []),
    "COUNTER": ("COUNTER", ["CLK", "RST_N", "EN"], ["Q0", "Q1", "Q2", "Q3"], [], ["RCO"]),
    "SHIFTREG": ("SHIFT REG", ["D", "CLK", "SI"], ["Q0", "Q1", "Q2", "Q3"], [], []),
    "MUX2": ("MUX 2:1", ["I0", "I1", "S"], ["Y"], [], []),
    "MUX4": ("MUX 4:1", ["I0", "I1", "I2", "I3", "S0", "S1"], ["Y"], [], []),
    "MUX8": ("MUX 8:1", ["I0", "I1", "I2", "I3", "I4", "I5", "I6", "I7", "S0", "S1", "S2"], ["Y"], [], []),
    "DEMUX4": ("DEMUX 1:4", ["D", "S0", "S1"], ["Y0", "Y1", "Y2", "Y3"], [], []),
    "DEC38": ("DEC 3:8", ["A0", "A1", "A2", "EN"], ["Y0", "Y1", "Y2", "Y3", "Y4", "Y5", "Y6", "Y7"], [], []),
    "DEC24": ("DEC 2:4", ["A0", "A1", "EN"], ["Y0", "Y1", "Y2", "Y3"], [], []),
    "ENC83": ("ENC 8:3", ["D0", "D1", "D2", "D3", "D4", "D5", "D6", "D7"], ["A0", "A1", "A2", "V"], [], []),
    "COMP": ("COMPARATOR", ["A0", "A1", "B0", "B1"], ["EQ", "GT", "LT"], [], []),
    "HADD": ("HALF ADDER", ["A", "B"], ["S", "C"], [], []),
    "FADD": ("FULL ADDER", ["A", "B", "Cin"], ["S", "Cout"], [], []),
    "ALU": ("ALU", ["A", "B", "S0", "S1", "Cin"], ["F", "Cout", "Z"], [], []),
    "RAM": ("RAM", ["A0", "A1", "A2", "WE", "OE", "CS"], ["D0", "D1", "D2", "D3"], [], []),
    "ROM": ("ROM", ["A0", "A1", "A2", "CS"], ["D0", "D1", "D2", "D3"], [], []),
    "PROM": ("PROM", ["A0", "A1", "A2", "CS"], ["D0", "D1", "D2", "D3"], [], []),
    "EPROM": ("EPROM", ["A0", "A1", "A2", "OE", "CE"], ["D0", "D1", "D2", "D3"], [], []),
    "CPLD": ("CPLD", ["I0", "I1", "I2", "I3", "CLK"], ["O0", "O1", "O2", "O3"], [], []),
    "FPGA": ("FPGA", ["CLK", "RST_N", "I0", "I1", "I2", "I3"], ["O0", "O1", "O2", "O3", "O4", "O5"], [], []),
    "MCU": ("MCU", ["RST_N", "XTAL1", "XTAL2", "P0", "P1", "INT0"], ["PA0", "PA1", "PA2", "PB0", "PB1", "TX", "RX"], [], []),
    "CPU": ("CPU", ["CLK", "RST_N", "IRQ", "D0", "D1", "D2", "D3"], ["A0", "A1", "A2", "RD", "WR", "MREQ"], [], []),
    "BUF8": ("BUFFER", ["A1", "A2", "OE"], ["Y1", "Y2"], [], []),
    "TRI8": ("TRI-STATE", ["A", "EN"], ["Y"], [], []),
}


def make_ic(kind: str, pins_left=None, pins_right=None, pins_top=None, pins_bottom=None, title=None):
    def _draw(loc: _Local):
        if kind in IC_DEFS:
            t, l, r, tp, bt = IC_DEFS[kind]
            _m_icbox(loc, title or t, pins_left or l, pins_right or r, pins_top or tp, pins_bottom or bt)
        else:
            _m_icbox(loc, title or kind, pins_left or ["IN"], pins_right or ["OUT"], pins_top or [], pins_bottom or [])
    return _draw


# ----------------------------------------------------------------------------
# ۱۱. افزودن المان‌های دوسر و چندپینه با invert/mirror و ولتاژ/جریان (v= / i=)
# ----------------------------------------------------------------------------
def _smart_side_anchor(ux: float, nx: float, side_sign: float) -> Tuple[str, float]:
    if abs(ux) < 0.45:
        eff_nx = nx * side_sign
        return ("start", -5.0) if eff_nx >= 0 else ("end", 5.0)
    return "middle", 0.0


def add_two_pin(
    sch: Schematic,
    kind: str,
    p1: Pt,
    p2: Pt,
    cid: str = "",
    label: str = "",
    value: str = "",
    label_side: int = 1,
    dashed: bool = False,
    invert: bool = False,
    mirror: bool = False,
    v_label: str = "",
    v_side: int = 0,
    v_invert: bool = False,
    i_label: str = "",
    i_side: int = 1,
    i_invert: bool = False,
    i_pos: float = 0.16,
    *,
    draw_wire: bool = True,
) -> Comp:
    k_up = kind.upper().replace(" ", "_")
    drawer = TWO_PIN.get(k_up, TWO_PIN["WIRE"])
    tmp = Svg(10, 10)
    dash = "5,4" if dashed else None

    dp1, dp2 = (p2, p1) if invert else (p1, p2)
    bbox = drawer(tmp, dp1, dp2, dash, mirror)
    if k_up == "WIRE" and not draw_wire:
        tmp.body.clear()

    ux, uy, d, nx, ny, mx, my = _seg_frame(p1, p2)
    is_big = k_up in (
        "V", "V_EU", "AC", "I", "PULSE", "VCVS", "VCCS", "CCVS", "CCCS",
        "METER_V", "METER_A", "METER_OHM", "LAMP", "MOTOR", "GEN", "COIL",
    )
    base_off = 28.0 if is_big else 20.0

    lsign = 1.0 if label_side >= 0 else -1.0
    anc, x_nudge = _smart_side_anchor(ux, nx, lsign)
    if label:
        lx = mx + nx * base_off * lsign + x_nudge
        ly = my + ny * base_off * lsign + 4.0
        sch.add_label((lx, ly), label, size=12.5, anchor=anc, fill=INK)
    if value:
        lx = mx + nx * base_off * lsign + x_nudge
        ly = my + ny * base_off * lsign + (18.0 if (label and lsign > 0) else (-14.0 if label else 4.0))
        sch.add_label((lx, ly), value, size=11.0, anchor=anc, fill="#334155")

    if v_label:
        vsign = float(v_side) if v_side != 0 else (-lsign if label else 1.0)
        v_off = (base_off + 2.0) * vsign
        v_anc, v_nudge = _smart_side_anchor(ux, nx, vsign)
        span_v = min(26.0, d * 0.30)
        plus_p = (mx - ux * span_v + nx * (v_off * 0.88), my - uy * span_v + ny * (v_off * 0.88))
        minus_p = (mx + ux * span_v + nx * (v_off * 0.88), my + uy * span_v + ny * (v_off * 0.88))
        if v_invert:
            plus_p, minus_p = minus_p, plus_p
        tmp.text(plus_p[0], plus_p[1] + 4.0, "+", size=11.5, fill="#b91c1c")
        tmp.text(minus_p[0], minus_p[1] + 4.0, "−", size=11.5, fill="#b91c1c")
        sch.add_label(
            (mx + nx * (v_off + 6.0 * vsign) + v_nudge, my + ny * (v_off + 6.0 * vsign) + 4.0),
            v_label,
            size=11.8,
            anchor=v_anc,
            fill="#b91c1c",
        )

    if i_label and d > 14.0:
        t_pos = 0.50 if k_up == "WIRE" else clamp(i_pos, 0.12, 0.88)
        ax_i = p1[0] + ux * d * t_pos
        ay_i = p1[1] + uy * d * t_pos
        ang_i = math.atan2(-uy, -ux) if i_invert else math.atan2(uy, ux)
        tmp.arrow(ax_i, ay_i, ang_i, length=7.5, color="#1d4ed8")
        isign = 1.0 if i_side >= 0 else -1.0
        i_anc, i_nudge = _smart_side_anchor(ux, nx, isign)
        sch.add_label(
            (ax_i + nx * 16.0 * isign + i_nudge, ay_i + ny * 16.0 * isign + 4.0),
            i_label,
            size=11.2,
            anchor=i_anc,
            fill="#1d4ed8",
        )

    c = Comp(
        kind=k_up, cid=cid, label=label, value=value,
        pins={"a": p1, "b": p2, "1": p1, "2": p2}, svg=tmp.body, bbox=bbox,
    )
    sch.comps.append(c)
    return c


def add_multi(
    sch: Schematic,
    kind: str,
    center: Pt,
    rot: float = 0.0,
    cid: str = "",
    label: str = "",
    value: str = "",
    pins_left=None,
    pins_right=None,
    pins_top=None,
    pins_bottom=None,
    title=None,
    nin: int = 2,
    xscale: float = 1.0,
    yscale: float = 1.0,
    *,
    bulk: bool = False,
    substrate: bool = False,
    maker: Optional[Callable[[_Local], None]] = None,
) -> Comp:
    kind_u = kind.upper()
    loc = _Local(Svg(10, 10), center[0], center[1], rot=rot, xscale=xscale, yscale=yscale)
    if maker is not None:
        maker(loc)
    elif substrate and kind_u in ("NPN", "PNP"):
        _m_bjt(loc, pnp=kind_u == "PNP", substrate=True)
    elif bulk and kind_u in ("NMOS", "PMOS"):
        _m_fet(loc, p_ch=kind_u == "PMOS", bulk=True)
    elif kind_u in GATE_SHAPES:
        _m_gate(loc, kind_u, nin)
    elif kind_u in MULTI_PIN:
        MULTI_PIN[kind_u](loc)
    else:
        make_ic(kind_u, pins_left, pins_right, pins_top, pins_bottom, title)(loc)
    c = Comp(
        kind=kind_u, cid=cid, label=label, value=value,
        pins=dict(loc.pins), svg=loc.svg.body, bbox=loc.bbox(), rot=rot,
    )
    sch.comps.append(c)
    txt = " ".join(t for t in (label or cid, value) if t)
    if txt and kind_u not in IC_DEFS and kind_u != "SUM":
        b = c.bbox
        sch.add_label(((b[0] + b[2]) / 2.0, b[1] - 8.0), txt, size=11.5)
    return c


# ============================================================================
# بخش ۳ از ۵: پارسر پیشرفتهٔ CircuiTikZ/TikZ + موتور اختصاصی بلوک‌دیاگرام (blockdiag)
# ============================================================================

U = 75.0  # مقیاس استاندارد: ۱ واحد TikZ/cm = 75px

# جدول رنگ‌های استاندارد برای جعبه‌ها و سیم‌ها
_COLOR_PALETTES: Dict[str, Tuple[str, str]] = {
    "blue": ("#eff6ff", "#1d4ed8"),
    "teal": ("#f0fdfa", "#0f766e"),
    "green": ("#f0fdf4", "#15803d"),
    "amber": ("#fffbeb", "#b45309"),
    "orange": ("#fff7ed", "#c2410c"),
    "red": ("#fef2f2", "#b91c1c"),
    "purple": ("#faf5ff", "#7e22ce"),
    "indigo": ("#eef2ff", "#4338ca"),
    "slate": ("#f8fafc", "#334155"),
    "gray": ("#f1f5f9", "#475569"),
    "grey": ("#f1f5f9", "#475569"),
    "white": ("#ffffff", "#0f172a"),
}

_STROKE_COLORS: Dict[str, str] = {
    "red": "#dc2626", "blue": "#1d4ed8", "green": "#15803d", "teal": "#0f766e",
    "orange": "#ea580c", "amber": "#d97706", "purple": "#7e22ce", "gray": "#64748b",
    "grey": "#64748b", "black": INK, "navy": "#1e3a8a", "brown": "#92400e",
}


def _parse_box_theme(spec: str, default: str = "blue") -> Tuple[str, str]:
    """استخراج رنگ پس‌زمینه و حاشیهٔ جعبه از آپشن‌های TikZ مثل `fill=teal!6` یا `color=amber`."""
    low = (spec or "").lower()
    m_fill = re.search(r"fill\s*=\s*([a-z]+)", low)
    if m_fill and m_fill.group(1) in _COLOR_PALETTES:
        return _COLOR_PALETTES[m_fill.group(1)]
    m_col = re.search(r"color\s*=\s*([a-z]+)", low)
    if m_col and m_col.group(1) in _COLOR_PALETTES:
        return _COLOR_PALETTES[m_col.group(1)]
    if low.strip() in _COLOR_PALETTES:
        return _COLOR_PALETTES[low.strip()]
    return _COLOR_PALETTES.get(default, _COLOR_PALETTES["blue"])


def _read_balanced(s: str, start: int, open_ch: str, close_ch: str) -> Tuple[str, int]:
    """خواندن ایمن بلوک متوازن با آکولاد/براکت/پرانتز تودرتو (رفع باگ حذف برچسب‌های تودرتو)."""
    if start >= len(s) or s[start] != open_ch:
        return "", start
    depth = brace_depth = 0
    in_math = False
    i = start
    while i < len(s):
        ch = s[i]
        if ch == "\\" and i + 1 < len(s):
            i += 2
            continue
        if open_ch != "{":
            if ch == "{":
                brace_depth += 1
            elif ch == "}":
                brace_depth = max(0, brace_depth - 1)
            elif ch == "$" and not brace_depth:
                in_math = not in_math
            if brace_depth or in_math:
                i += 1
                continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return s[start + 1:i], i + 1
        i += 1
    raise CircuitError(f"جداکنندهٔ «{open_ch}» در ورودی بسته نشده است")


def _split_top_level(s: str, sep: str = ",") -> List[str]:
    """جداکردن گزینه‌های کلید=مقدار در سطح بالا بدون شکستن داخل `{...}`، `[...]`، `(...)` یا `$...$`."""
    out: List[str] = []
    buf: List[str] = []
    depth = 0
    in_math = False
    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if ch == "\\" and i + 1 < n:
            buf.append(ch)
            buf.append(s[i + 1])
            i += 2
            continue
        if ch == "$":
            in_math = not in_math
        if not in_math:
            if ch in "{[(":
                depth += 1
            elif ch in "}])":
                depth = max(0, depth - 1)
            elif depth == 0 and s.startswith(sep, i):
                part = "".join(buf).strip()
                if part:
                    out.append(part)
                buf.clear()
                i += len(sep)
                continue
        buf.append(ch)
        i += 1
    tail = "".join(buf).strip()
    if tail:
        out.append(tail)
    return out


def _unit_to_px(raw: str) -> float:
    """تبدیل واحدهای طول TikZ (`cm`, `mm`, `pt`, `in`, `px`) به پیکسل."""
    m = re.match(r"^\s*([+-]?\d*\.?\d+)\s*(cm|mm|pt|in|px|em)?\s*$", raw or "", re.I)
    if not m:
        return 0.0
    val = float(m.group(1))
    unit_s = (m.group(2) or "cm").lower()
    if unit_s == "cm":
        return val * U
    if unit_s == "mm":
        return val * (U / 10.0)
    if unit_s == "in":
        return val * (U * 2.54)
    if unit_s == "pt":
        return val * (U / 28.45)
    if unit_s == "em":
        return val * 13.0
    return val


# ----------------------------------------------------------------------------
# ۱۲. پارسر پیشرفتهٔ CircuiTikZ / TikZ (پشتیبانی از نام‌های طولانی، ->، o-o، rectangle، cycle)
# ----------------------------------------------------------------------------
# ترتیب مهم است: نام‌های ترکیبی طولانی حتماً قبل از مخفف‌های تک‌حرفی بررسی می‌شوند
CT_TWO_PIN: List[Tuple[str, str]] = [
    (r"\b(sinusoidal voltage source|ac voltage source|sinsource|sinusoid|ac source|sinv|vsourcesin|ac)\b", "AC"),
    (r"\b(american controlled voltage source|european controlled voltage source|controlled voltage source|cvsource|vcvs)\b", "VCVS"),
    (r"\b(american controlled current source|european controlled current source|controlled current source|cisource|vccs)\b", "VCCS"),
    (r"\b(ccvs)\b", "CCVS"),
    (r"\b(cccs)\b", "CCCS"),
    (r"\b(american voltage source|dcv|dc voltage source|vsource|vsourcec|batterys)\b", "V"),
    (r"\b(european voltage source)\b", "V_EU"),
    (r"\b(american current source|european current source|current source|currentsource|isource|isourcec)\b", "I"),
    (r"\b(square voltage source|sqsource|pulse|sqv)\b", "PULSE"),
    (r"\b(battery1|battery2|battery|cells)\b", "BATTERY"),
    (r"\b(european resistor|iec resistor|r_iec)\b", "R_IEC"),
    (r"\b(american potentiometer|european potentiometer|potentiometer|pot|pr|vr)\b", "POT"),
    (r"\b(rheostat|variable resistor)\b", "RHEOSTAT"),
    (r"\b(american resistor|resistor|generic|res|r)\b", "R"),
    (r"\b(polar capacitor|electrolytic capacitor|ecapacitor|polarcapacitor|cpol|ec)\b", "CPOL"),
    (r"\b(capacitor|cap|ce|c)\b", "C"),
    (r"\b(cute inductor core|core inductor|lcore|l2)\b", "LCORE"),
    (r"\b(american inductor|cute inductor|european inductor|inductor|inductance|l)\b", "L"),
    (r"\b(zener diode|full zener diode|empty zener diode|zener|zd|zdiode)\b", "ZENER"),
    (r"\b(schottky diode|schottky|sd)\b", "SCHOTTKY"),
    (r"\b(light emitting diode|empty led|full led|led|leds)\b", "LED"),
    (r"\b(photodiode|pd)\b", "PHOTOD"),
    (r"\b(varcap|varactor|vc)\b", "VARACTOR"),
    (r"\b(diac)\b", "DIAC"),
    (r"\b(triac)\b", "TRIAC"),
    (r"\b(thyristor|scr)\b", "SCR"),
    (r"\b(empty diode|full diode|diode|do|d)\b", "D"),
    (r"\b(fuse|afuse|gfuse)\b", "FUSE"),
    (r"\b(varistor|mov)\b", "VARISTOR"),
    (r"\b(thermistor|therm|ntc|ptc)\b", "THERM"),
    (r"\b(photoresistor|phres|ldr)\b", "LDR"),
    (r"\b(crystal|xtal|quartz)\b", "CRYSTAL"),
    (r"\b(pb_nc|nc push|push button nc)\b", "PB_NC"),
    (r"\b(pb_no|push button|pushbutton|push|tact)\b", "PB_NO"),
    (r"\b(contact_nc|nc contact)\b", "CONTACT_NC"),
    (r"\b(contact_no|no contact)\b", "CONTACT_NO"),
    (r"\b(td_nc)\b", "TD_NC"),
    (r"\b(td_no)\b", "TD_NO"),
    (r"\b(coil|contactor)\b", "COIL"),
    (r"\b(ol_heater|overload|ol)\b", "OL_HEATER"),
    (r"\b(dc motor|motor|armature)\b", "MOTOR"),
    (r"\b(dc generator|generator|gen)\b", "GEN"),
    (r"\b(spdt|switchs|changecover)\b", "SPDT"),
    (r"\b(normally closed switch|closing switch|ncs|switch_nc)\b", "SWITCH_NC"),
    (r"\b(normally open switch|opening switch|nos|spst|cuteswitch|switch)\b", "SWITCH"),
    (r"\b(voltmeter|vm)\b", "METER_V"),
    (r"\b(ammeter|am|currentmeter)\b", "METER_A"),
    (r"\b(ohmmeter)\b", "METER_OHM"),
    (r"\b(lamp|bulb)\b", "LAMP"),
    (r"\b(v)\b", "V"),
    (r"\b(i)\b", "I"),
    (r"\b(short|wire)\b", "WIRE"),
    (r"\b(open)\b", "OPEN"),
]

CT_MULTI: List[Tuple[str, str]] = [
    (r"\b(npn|tnpn|bjtnpn)\b", "NPN"),
    (r"\b(pnp|tpnp|bjtpnp)\b", "PNP"),
    (r"\b(nmos|tnmos|nfet)\b", "NMOS"),
    (r"\b(pmos|tpmos|pfet)\b", "PMOS"),
    (r"\b(njfet)\b", "NJFET"),
    (r"\b(pjfet)\b", "PJFET"),
    (r"\b(igbt|nigbt)\b", "IGBT"),
    (r"\b(ujt)\b", "UJT"),
    (r"\b(darlington|darl)\b", "DARL"),
    (r"\b(optocoupler|opto)\b", "OPTO"),
    (r"\b(op amp|opamp|fd op amp)\b", "OPAMP"),
    (r"\b(sum|summing|adder)\b", "SUM"),
    (r"\b(555|ne555)\b", "NE555"),
    (r"\b(7805|78xx|lm317|regulator|vreg)\b", "REG"),
    (r"\b(xformer_multi|multi transformer)\b", "XFORMER_MULTI"),
    (r"\b(transformer core|transformer|xfmr)\b", "XFORMER"),
    (r"\b(relay)\b", "RELAY"),
    (r"\b(rotary_yd|yd_switch)\b", "ROTARY_YD"),
    (r"\b(starter_4pt|4pt_starter)\b", "STARTER_4PT"),
    (r"\b(heatsink)\b", "HEATSINK"),
    (r"\b(oscope|oscilloscope)\b", "SCOPE"),
    (r"\b(sqgen|siggen|functiongenerator)\b", "SIGGEN"),
    (r"\b(psu|powersupply)\b", "PSU"),
    (r"\b(conn|connector)\b", "CONN3"),
] + [(r"\b(" + k.lower() + r")\b", k) for k in IC_DEFS]


_CT_STYLE_ONLY = {
    "-", "invert", "mirror", "dashed", "densely dashed", "dotted", "thin", "thick", "very thick", "draw",
    "american", "european", "*-*", "*-", "-*", "o-o", "o-", "-o", "*-o", "o-*", "->", "<-", "<->",
}
_CT_KIND_PATTERNS = [(re.compile(p), kind, multi) for registry, multi in
                     ((CT_TWO_PIN, False), (CT_MULTI, True)) for p, kind in registry]


def _ct_kind(spec: str) -> Tuple[str, bool]:
    """Resolve component aliases without mistaking arbitrary TikZ options for wires."""
    tokens = [token.strip().casefold() for token in _split_top_level(spec) if "=" not in token]
    names = [name for name in tokens if name not in _CT_STYLE_ONLY and name not in _STROKE_COLORS]
    if not names:
        return "WIRE", False
    for name in names:
        for pattern, kind, multi in _CT_KIND_PATTERNS:
            if pattern.fullmatch(name):
                return ("R_IEC" if kind == "R" and "european" in tokens else kind), multi
    return "", False


def _strip_outer_braces_or_dollars(val: str) -> str:
    s = (val or "").strip()
    if len(s) >= 2 and s[0] == "{" and s[-1] == "}":
        inner, end_i = _read_balanced(s, 0, "{", "}")
        if end_i == len(s):
            s = inner.strip()
    if len(s) >= 2 and s[0] == "$" and s[-1] == "$":
        s = s[1:-1].strip()
    return s


def _parse_to_spec(spec: str) -> Dict[str, Any]:
    """تجزیهٔ کامل تمام ویژگی‌های `to[...]` شامل l، v، i، invert، mirror، o-o، *-* و dashed."""
    kind, is_multi = _ct_kind(spec)
    info: Dict[str, Any] = {
        "kind": kind,
        "is_multi": is_multi,
        "label": "",
        "value": "",
        "name": "",
        "label_side": 1,
        "v_label": "",
        "v_side": 0,
        "v_invert": False,
        "i_label": "",
        "i_side": 1,
        "i_invert": False,
        "i_pos": 0.18,
        "invert": False,
        "mirror": False,
        "dashed": False,
        "start_dot": False,
        "end_dot": False,
        "start_open": False,
        "end_open": False,
    }
    for tok in _split_top_level(spec):
        low = tok.strip().lower()
        if "=" not in tok:
            if low == "invert":
                info["invert"] = True
            elif low == "mirror":
                info["mirror"] = True
            elif low in ("dashed", "dotted"):
                info["dashed"] = True
            elif re.fullmatch(r"[*o]?-[*o]?", low):
                if low.startswith("*"):
                    info["start_dot"] = True
                elif low.startswith("o"):
                    info["start_open"] = True
                if low.endswith("*"):
                    info["end_dot"] = True
                elif low.endswith("o"):
                    info["end_open"] = True
            continue
        k_raw, v_raw = tok.split("=", 1)
        k = k_raw.strip().lower()
        v = _strip_outer_braces_or_dollars(v_raw)
        if k in ("l", "l^", "l2"):
            info["label"] = v
            info["label_side"] = 1
        elif k == "l_":
            info["label"] = v
            info["label_side"] = -1
        elif k in ("a", "a_", "a^"):
            info["value"] = v
        elif k == "name":
            info["name"] = v
        elif re.fullmatch(r"v[_^<>]*", k):
            info["v_label"] = v
            if "_" in k:
                info["v_side"] = -1
            elif "^" in k:
                info["v_side"] = 1
            if "<" in k:
                info["v_invert"] = True
        elif re.fullmatch(r"i[_^<>]*", k):
            info["i_label"] = v
            if "_" in k:
                info["i_side"] = -1
            elif "^" in k:
                info["i_side"] = 1
            if "<" in k:
                info["i_invert"] = True
            if ">" in k and k.endswith(">"):
                info["i_pos"] = 0.80
    return info


def _parse_draw_style(opt_str: str) -> Dict[str, Any]:
    r"""استخراج جهت پیکان‌ها، ضخامت، رنگ و خط‌چین از `\draw[...]`."""
    st = {
        "arrow_start": False,
        "arrow_end": False,
        "dashed": False,
        "color": INK,
        "sw": 2.2,
    }
    for tok in _split_top_level(opt_str):
        low = tok.strip().lower()
        if low in ("->", "-stealth", "-latex", "-to", "->>"):
            st["arrow_end"] = True
        elif low in ("<-", "stealth-", "latex-", "to-"):
            st["arrow_start"] = True
        elif low in ("<->", "stealth-stealth", "latex-latex"):
            st["arrow_start"] = True
            st["arrow_end"] = True
        elif low in ("dashed", "densely dashed", "dotted"):
            st["dashed"] = True
        elif low == "thick":
            st["sw"] = 2.6
        elif low in ("very thick", "ultra thick"):
            st["sw"] = 3.2
        elif low in _STROKE_COLORS:
            st["color"] = _STROKE_COLORS[low]
        elif "=" in low:
            kk, vv = low.split("=", 1)
            kk, vv = kk.strip(), vv.strip()
            if kk in ("color", "draw") and vv in _STROKE_COLORS:
                st["color"] = _STROKE_COLORS[vv]
            elif kk == "line width":
                st["sw"] = clamp(_unit_to_px(vv), 1.0, 5.0)
    return st


def _parse_xy_raw(inner: str, scale: float = 1.0) -> Optional[Pt]:
    """تبدیل مختصات دکارتی `(x, y)` یا قطبی `(angle:r)` به مختصات TikZ (بدون ضرب در U)."""
    m = re.match(r"^\s*([+-]?\d*\.?\d+)\s*(cm|mm|pt|in)?\s*,\s*([+-]?\d*\.?\d+)\s*(cm|mm|pt|in)?\s*$", inner, re.I)
    if m:
        x = _unit_to_px(m.group(1) + (m.group(2) or "cm")) / U * scale
        y = _unit_to_px(m.group(3) + (m.group(4) or "cm")) / U * scale
        return (x, y)
    m = re.match(r"^\s*([+-]?\d*\.?\d+)\s*:\s*([+-]?\d*\.?\d+)\s*(cm|mm|pt|in)?\s*$", inner, re.I)
    if m:
        ang = math.radians(float(m.group(1)))
        r = _unit_to_px(m.group(2) + (m.group(3) or "cm")) / U * scale
        return (r * math.cos(ang), r * math.sin(ang))
    return None


def _inv_u(p: Pt) -> Pt:
    return (p[0] / U, -p[1] / U)


def _anchor_pt_comp(c: Comp, anc: str) -> Optional[Pt]:
    pins = c.pins
    low = anc.lower()
    if low in pins:
        return _inv_u(pins[low])
    if anc.upper() in pins:
        return _inv_u(pins[anc.upper()])
    alias = {
        "left": "a", "west": "a", "right": "b", "east": "b", "1": "a", "2": "b",
        "in": "a", "out": "b", "base": "B", "collector": "C", "emitter": "E",
        "gate": "G", "drain": "D", "source": "S", "minus": "IN-", "plus": "IN+",
        "up": "V+", "down": "V-",
    }
    if low in alias and alias[low] in pins:
        return _inv_u(pins[alias[low]])
    x0, y0, x1, y1 = c.bbox
    mx, my = (x0 + x1) / 2.0 / U, -(y0 + y1) / 2.0 / U
    if low == "north":
        return (mx, -y0 / U)
    if low == "south":
        return (mx, -y1 / U)
    if low == "east":
        return (x1 / U, my)
    if low == "west":
        return (x0 / U, my)
    if low == "center":
        return (mx, my)
    return None


def _draw_curly_brace(p1: Pt, p2: Pt, label: str = "") -> Tuple[List[str], Optional[LabelItem]]:
    ux, uy, d, nx, ny, mx, my = _seg_frame(p1, p2)
    h = min(14.0, d * 0.16)
    s = Svg(10, 10)
    tip = (mx + nx * h, my + ny * h)
    q1 = (p1[0] + ux * d * 0.25 + nx * h * 0.65, p1[1] + uy * d * 0.25 + ny * h * 0.65)
    q2 = (p2[0] - ux * d * 0.25 + nx * h * 0.65, p2[1] - uy * d * 0.25 + ny * h * 0.65)
    s.path(
        f"M {p1[0]:.1f} {p1[1]:.1f} Q {q1[0]:.1f} {q1[1]:.1f} {tip[0]:.1f} {tip[1]:.1f} "
        f"Q {q2[0]:.1f} {q2[1]:.1f} {p2[0]:.1f} {p2[1]:.1f}",
        stroke="#475569", sw=1.7,
    )
    lbl = LabelItem(pt=(tip[0] + nx * 14.0, tip[1] + ny * 14.0 + 4.0), text=label, size=12.0) if label else None
    return s.body, lbl


def _split_tikz_statements(text: str) -> List[str]:
    """Split top-level TikZ statements without treating label punctuation as syntax."""
    out: List[str] = []
    start = 0
    brace_depth = 0
    delimiters: List[str] = []
    matching = {"[": "]", "(": ")"}
    i = 0
    while i < len(text):
        ch = text[i]
        if ch == "\\":
            i += 2
            continue
        if ch == "{":
            brace_depth += 1
        elif ch == "}":
            brace_depth = max(0, brace_depth - 1)
        elif not brace_depth:
            if ch in matching:
                delimiters.append(matching[ch])
            elif delimiters and delimiters[-1] == ch:
                delimiters.pop()
            elif ch == ";" and not delimiters:
                part = text[start:i].strip()
                if part:
                    out.append(part)
                start = i + 1
        i += 1
    tail = text[start:].strip()
    if tail:
        out.append(tail)
    return out


def _extract_tikz_body_and_opts(code: str) -> Tuple[str, str]:
    clean_lines = [re.sub(r"(?<!\\)%.*$", "", ln).strip() for ln in (code or "").splitlines()]
    text = "\n".join(ln for ln in clean_lines if ln)
    m = re.search(r"\\begin\{(circuitikz|tikzpicture)\}\s*", text, re.I)
    begin_opts = ""
    if m:
        pos = m.end()
        if pos < len(text) and text[pos] == "[":
            begin_opts, pos = _read_balanced(text, pos, "[", "]")
        end_m = re.search(rf"\\end\{{{re.escape(m[1])}\}}", text[pos:], re.I)
        body = text[pos : pos + end_m.start()] if end_m else text[pos:]
        return body, begin_opts
    return text, ""


_CT_TO = re.compile(r"to\b")
_CT_RECT = re.compile(r"rectangle\b", re.I)
_CT_CYCLE = re.compile(r"cycle\b", re.I)
_CT_NODE = re.compile(r"\\?node\b")
_CT_COORDINATE = re.compile(r"coordinate\b")
_CT_CIRCLE = re.compile(r"circle\b", re.I)


def parse_circuitikz(code: str) -> Schematic:
    r"""
    پارسر پیشرفتهٔ CircuiTikZ / TikZ نسخه 4.0:
      - نام‌های استاندارد طولانی (american voltage source، european resistor و...)
      - اعمال واقعی invert، mirror، v=، i=، o-o، *-* و -- cycle
      - پشتیبانی کامل از پیکان‌های \draw[->] و جعبه‌های بلوکی \node[draw/box] و rectangle
      - پشتیبانی از مختصات شیفت‌یافته مانند ([yshift=3mm]comb.west)
      - استخراج ایمن آکولادهای تودرتو و چندخطی (`\\`) در برچسب‌ها
    """
    sch = Schematic()
    body, begin_opts = _extract_tikz_body_and_opts(code)
    if len(re.findall(r"^\s*\\begin\{(?:circuitikz|tikzpicture)\}", code, re.M)) > 1:
        sch.notes.append("رندر داخلی TikZ فقط محیط اول را رسم می‌کند؛ برای چند محیط از tikz-latex استفاده کنید")

    # استخراج مقیاس و استایل‌های سفارشی (مانند box/.style={...}) از هدر محیط
    scale = 1.0
    m_sc = re.search(r"\bscale\s*=\s*([0-9.]+)", begin_opts)
    if m_sc:
        try:
            scale = float(m_sc.group(1))
        except ValueError:
            pass

    custom_styles: Dict[str, str] = {}
    for tok in _split_top_level(begin_opts):
        m_st = re.match(r"^([A-Za-z0-9_-]+)/\.style\s*=\s*(.+)$", tok.strip())
        if m_st:
            custom_styles[m_st.group(1).lower()] = _strip_outer_braces_or_dollars(m_st.group(2))

    named_pts: Dict[str, Pt] = {}          # نام -> مختصات TikZ (واحد U)
    blocks_by_id: Dict[str, BlockBox] = {}
    comps_by_id: Dict[str, Comp] = {}
    def expand_node_opts(raw_opts: str) -> str:
        expanded: List[str] = []
        for t in _split_top_level(raw_opts):
            low = t.strip().lower()
            if "=" not in t and low in custom_styles:
                expanded.append(custom_styles[low])
            expanded.append(t)
        return ", ".join(expanded)

    def resolve_base_point(inner: str, local_scale: float = 1.0) -> Optional[Pt]:
        s = inner.strip()
        dx_u, dy_u = 0.0, 0.0
        # پشتیبانی از شیفت داخل مختصات: `[yshift=3mm, xshift=-2mm]comb.west`
        if s.startswith("["):
            sh_opts, nxt_i = _read_balanced(s, 0, "[", "]")
            for st_tok in _split_top_level(sh_opts):
                if "=" in st_tok:
                    sk, sv = st_tok.split("=", 1)
                    sk = sk.strip().lower()
                    if sk == "xshift":
                        dx_u += _unit_to_px(sv) / U
                    elif sk == "yshift":
                        dy_u += _unit_to_px(sv) / U
            s = s[nxt_i:].strip()

        pt: Optional[Pt] = None
        if s in named_pts:
            pt = named_pts[s]
        else:
            m_anc = re.match(r"^([A-Za-z_][A-Za-z0-9_-]*)\.([A-Za-z0-9_'\-]+)$", s)
            if m_anc:
                nm, anc = m_anc.group(1), m_anc.group(2)
                if nm in blocks_by_id:
                    pt = _inv_u(blocks_by_id[nm].anchor(anc))
                elif nm in comps_by_id:
                    pt = _anchor_pt_comp(comps_by_id[nm], anc)
            if pt is None:
                pt = _parse_xy_raw(s, scale=scale * local_scale)
        if pt is None:
            return None
        return (pt[0] + dx_u, pt[1] + dy_u)

    def resolve_coord(raw_inner: str, cur_px: Pt, rel_mode: int = 0, local_scale: float = 1.0) -> Optional[Pt]:
        s = raw_inner.strip()
        # بررسی تقاطع عمود `(A |- B)` و `(A -| B)` در سطح بالا
        p: Optional[Pt] = None
        m_perp = re.match(r"^(.+?)\s*(\|-|-\|)\s*(.+)$", s)
        if m_perp:
            pa = resolve_base_point(m_perp.group(1), local_scale)
            pb = resolve_base_point(m_perp.group(3), local_scale)
            if pa and pb:
                p = (pa[0], pb[1]) if m_perp.group(2) == "|-" else (pb[0], pa[1])
        else:
            p = resolve_base_point(s, local_scale)
        if p is None:
            return None
        wp = (p[0] * U, -p[1] * U)
        if rel_mode > 0:
            return (cur_px[0] + wp[0], cur_px[1] + wp[1])
        return wp

    def make_block_node(cid: str, center_px: Pt, opts_str: str, label_txt: str) -> BlockBox:
        full_opts = expand_node_opts(opts_str)
        fill, stroke = _parse_box_theme(full_opts, default="blue")
        est_w, est_h = _estimate_label_size(label_txt, 13.0)
        bw = max(est_w + 34.0, 96.0)
        bh = max(est_h + 22.0, 48.0)
        m_w = re.search(r"minimum\s+width\s*=\s*([^,\]]+)", full_opts, re.I)
        if m_w:
            bw = max(bw, _unit_to_px(m_w.group(1)))
        m_h = re.search(r"minimum\s+height\s*=\s*([^,\]]+)", full_opts, re.I)
        if m_h:
            bh = max(bh, _unit_to_px(m_h.group(1)))
        rx = 8.0 if "rounded" in full_opts.lower() else 4.0
        bx = BlockBox(
            cid=cid or f"B{len(sch.blocks) + 1}",
            x=center_px[0] - bw / 2.0,
            y=center_px[1] - bh / 2.0,
            w=bw,
            h=bh,
            text=label_txt,
            fill=fill,
            stroke=stroke,
            rx=rx,
        )
        sch.blocks.append(bx)
        if cid:
            blocks_by_id[cid] = bx
            named_pts[cid] = _inv_u(center_px)
        return bx

    def is_box_node_opts(opts_str: str) -> bool:
        full = expand_node_opts(opts_str).lower()
        return any(k in full for k in ("draw", "rectangle", "box", "minimum width", "rounded corners"))

    def place_edge_label(p1: Pt, p2: Pt, opts_str: str, label_txt: str):
        if not label_txt.strip():
            return
        low = opts_str.lower()
        m_pos = re.search(r"\bpos\s*=\s*([0-9.]+)", low)
        frac = clamp(float(m_pos.group(1)), 0.0, 1.0) if m_pos else 0.5
        px = p1[0] + (p2[0] - p1[0]) * frac
        py = p1[1] + (p2[1] - p1[1]) * frac
        anchor = "middle"
        ox, oy = 0.0, 0.0
        if "above" in low:
            oy -= 14.0
        elif "below" in low:
            oy += 18.0
        if "right" in low:
            ox += 12.0
            anchor = "start"
        elif "left" in low:
            ox -= 12.0
            anchor = "end"
        if ox == 0.0 and oy == 0.0:
            oy = -12.0
        sch.add_label((px + ox, py + oy), label_txt, size=11.5, anchor=anchor, bg="#ffffff", pinned=True)

    def register_point(name: str, point: Pt) -> None:
        if name:
            if name in named_pts:
                raise CircuitError(f"نام گرهٔ «{name}» در TikZ تکراری است")
            named_pts[name] = _inv_u(point)

    def place_node(point: Pt, opts: str, name: str, label: str) -> None:
        full = expand_node_opts(opts)
        low = full.casefold()
        tokens = {tok.casefold().strip() for tok in _split_top_level(full)}
        kind, is_multi = _ct_kind(full)
        if "ground" in tokens or "gnd" in tokens:
            sch.grounds.append(point)
            register_point(name, point)
        elif tokens.intersection(("circ", "ocirc")):
            (sch.open_dots if "ocirc" in tokens else sch.dots).append(point)
            register_point(name, point)
        elif is_multi:
            rot = re.search(r"\brotate\s*=\s*([+-]?\d*\.?\d+)", low)
            label = _parse_to_spec(full)["label"] or label or name
            comp = add_multi(
                sch, kind, point, rot=float(rot[1]) if rot else 0.0, cid=name, label=label,
                xscale=-1.0 if re.search(r"\bxscale\s*=\s*-1\b", low) else 1.0,
                yscale=-1.0 if re.search(r"\byscale\s*=\s*-1\b", low) else 1.0,
            )
            register_point(name, point)
            if name:
                comps_by_id[name] = comp
        elif is_box_node_opts(full):
            if name and name in named_pts:
                raise CircuitError(f"نام گرهٔ «{name}» در TikZ تکراری است")
            make_block_node(name, point, full, label)
        else:
            register_point(name, point)
            if label.strip():
                oy = 18.0 if "below" in low else (-14.0 if "above" in low else -10.0)
                ox = 12.0 if "right" in low else (-12.0 if "left" in low else 0.0)
                anchor = "start" if ox > 0 else ("end" if ox < 0 else "middle")
                sch.add_label((point[0] + ox, point[1] + oy), label.strip(), size=12.0, anchor=anchor, pinned=True)

    def skip_spaces(text: str, pos: int) -> int:
        while pos < len(text) and text[pos].isspace():
            pos += 1
        return pos

    statements = _split_tikz_statements(body)
    definitions: List[Tuple[str, str, str, str, bool]] = []
    for stmt in statements:
        m_c = re.match(r"^\\coordinate\s*(?:\[[^\]]*\])?\s*\(([^)]+)\)\s*at\s*\(", stmt)
        if m_c:
            coord, _ = _read_balanced(stmt, m_c.end() - 1, "(", ")")
            definitions.append((m_c[1].strip(), coord, "", "", False))
        elif stmt.startswith(r"\node"):
            opts, name, coord, label = "", "", "", ""
            pos = skip_spaces(stmt, 5)
            if pos < len(stmt) and stmt[pos] == "[":
                opts, pos = _read_balanced(stmt, pos, "[", "]")
                pos = skip_spaces(stmt, pos)
            if pos < len(stmt) and stmt[pos] == "(":
                name, pos = _read_balanced(stmt, pos, "(", ")")
                pos = skip_spaces(stmt, pos)
            at = re.match(r"at\s*\(", stmt[pos:])
            if at:
                coord, pos = _read_balanced(stmt, pos + at.end() - 1, "(", ")")
                pos = skip_spaces(stmt, pos)
            elif not re.search(r"(?:^|,)\s*(?:at|above|below|left|right|above left|above right|below left|below right)\s*=", opts):
                coord = "0,0"
            if pos < len(stmt) and stmt[pos] == "{":
                label, _ = _read_balanced(stmt, pos, "{", "}")
            if coord:
                definitions.append((name.strip(), coord, opts, label, True))
            else:
                sch.notes.append(f"موقعیت گره در TikZ پشتیبانی نمی‌شود: {stmt[:100]}")

    # A standalone coordinate or node can refer to a definition later in the input.
    pending = definitions
    while pending:
        unresolved = []
        for name, coord, opts, label, is_node in pending:
            point = resolve_coord(coord, (0.0, 0.0))
            if point is None:
                unresolved.append((name, coord, opts, label, is_node))
            elif is_node:
                place_node(point, opts, name, label)
            else:
                register_point(name, point)
        if len(unresolved) == len(pending):
            sch.notes.extend(f"مختصات گرهٔ «{name or coord}» در TikZ حل نشد: ({coord})"
                             for name, coord, _, _, _ in unresolved)
            break
        pending = unresolved

    # ---- پاس دوم: پردازش دستورات `\draw`، `\path` و `\brace` ----
    for stmt in statements:
        s = stmt.strip()
        if s.startswith(r"\brace"):
            m_b = re.match(r"^\\brace\s*", s)
            pos = m_b.end() if m_b else 6
            while pos < len(s) and s[pos].isspace():
                pos += 1
            if pos < len(s) and s[pos] == "(":
                c1, pos = _read_balanced(s, pos, "(", ")")
                while pos < len(s) and s[pos].isspace():
                    pos += 1
                if pos < len(s) and s[pos] == "(":
                    c2, pos = _read_balanced(s, pos, "(", ")")
                    while pos < len(s) and s[pos].isspace():
                        pos += 1
                    lbl_b = ""
                    if pos < len(s) and s[pos] == "{":
                        lbl_b, pos = _read_balanced(s, pos, "{", "}")
                    p1 = resolve_coord(c1, (0.0, 0.0), 0)
                    p2 = resolve_coord(c2, (0.0, 0.0), 0)
                    if p1 and p2:
                        b_svg, b_lbl = _draw_curly_brace(p1, p2, lbl_b.strip())
                        sch.extra_svg.extend(b_svg)
                        sch.extra_bounds.append((min(p1[0], p2[0]) - 14, min(p1[1], p2[1]) - 14,
                                                 max(p1[0], p2[0]) + 14, max(p1[1], p2[1]) + 14))
                        if b_lbl:
                            sch.labels.append(b_lbl)
            continue

        if not re.match(r"^\\(?:draw|path)\b", s):
            if not re.match(r"^\\(?:node|coordinate)\b", s):
                sch.notes.append(f"دستور پشتیبانی‌نشده در رندر داخلی TikZ: {s[:100]}")
            continue

        pos = 5
        n = len(s)
        while pos < n and s[pos].isspace():
            pos += 1
        draw_opts = ""
        if pos < n and s[pos] == "[":
            draw_opts, pos = _read_balanced(s, pos, "[", "]")
        expanded_opts = expand_node_opts(draw_opts)
        local_scale = 1.0
        for option in _split_top_level(expanded_opts):
            key, _, value = option.partition("=")
            if key.strip().lower() == "scale":
                local_scale *= _number(value.strip(), "scale در مسیر TikZ")
        style = _parse_draw_style(", ".join((begin_opts, expanded_opts)))
        visible_path = s.startswith(r"\draw") or bool(re.search(r"(?:^|,)\s*draw\s*(?:=|,|$)", draw_opts))

        cur: Optional[Pt] = None
        relative_base: Optional[Pt] = None
        start_pt: Optional[Pt] = None
        mode: Optional[str] = None          # 'wire' | '|-' | '-|' | 'to' | 'rect'
        to_spec: str = ""
        pending_edge_nodes: List[Tuple[str, str]] = []
        drawn_wires_in_stmt: List[Wire] = []

        while pos < n:
            while pos < n and s[pos].isspace():
                pos += 1
            if pos >= n:
                break

            # ۱. مختصات نسبی `++(...)` یا `+(...)` یا مطلق `(...)`
            rel_mode = 0
            if s.startswith("++", pos):
                rel_mode = 2
                pos += 2
                while pos < n and s[pos].isspace():
                    pos += 1
            elif s[pos] == "+" and pos + 1 < n and s[pos + 1] == "(":
                rel_mode = 1
                pos += 1

            if pos < n and s[pos] == "(":
                c_inner, pos = _read_balanced(s, pos, "(", ")")
                p = resolve_coord(c_inner, relative_base or (0.0, 0.0), rel_mode, local_scale)
                if p is None:
                    sch.notes.append(f"مختصات «({c_inner})» در مسیر TikZ حل نشد")
                    cur = start_pt = relative_base = None
                    mode, to_spec = None, ""
                    pending_edge_nodes.clear()
                    continue

                if cur is not None and mode is not None and visible_path:
                    if mode == "rect":
                        rx0, ry0 = min(cur[0], p[0]), min(cur[1], p[1])
                        rw, rh = abs(p[0] - cur[0]), abs(p[1] - cur[1])
                        fill_c, stroke_c = _parse_box_theme(draw_opts, default="white")
                        bx = BlockBox(
                            cid=f"R{len(sch.blocks) + 1}",
                            x=rx0, y=ry0, w=rw, h=rh, text="",
                            fill=fill_c if "fill" in draw_opts.lower() else "#ffffff",
                            stroke=style["color"] if style["color"] != INK else stroke_c,
                            rx=6.0 if "rounded" in draw_opts.lower() else 2.0,
                        )
                        sch.blocks.append(bx)
                    elif mode in ("wire", "|-", "-|"):
                        pts = [cur, p]
                        if mode != "wire":
                            mid = (cur[0], p[1]) if mode == "|-" else (p[0], cur[1])
                            pts.insert(1, mid)
                        old_count = len(sch.wires)
                        sch.add_wire(pts, dashed=style["dashed"], color=style["color"], sw=style["sw"],
                                     no_junction=style["arrow_end"] or style["arrow_start"])
                        drawn_wires_in_stmt.extend(sch.wires[old_count:])
                        for eo, label in pending_edge_nodes:
                            if len(pts) == 2:
                                place_edge_label(cur, p, eo, label)
                            else:
                                m_pos = re.search(r"\bpos\s*=\s*(\d*\.?\d+)", eo, re.I)
                                frac = float(m_pos[1]) if m_pos else 0.5
                                opts = re.sub(r"\bpos\s*=\s*\d*\.?\d+", "", eo, flags=re.I)
                                if frac <= 0.5:
                                    place_edge_label(cur, mid, f"{opts}, pos={2 * frac:.3f}", label)
                                else:
                                    place_edge_label(mid, p, f"{opts}, pos={2 * frac - 1:.3f}", label)
                    elif mode == "to":
                        tinfo = _parse_to_spec(to_spec)
                        seg_dash = style["dashed"] or tinfo["dashed"]
                        kind = tinfo["kind"]
                        if not kind or tinfo["is_multi"]:
                            sch.notes.append(f"قطعهٔ «{to_spec}» برای اتصال to[...] پشتیبانی نمی‌شود")
                            cur = p
                            if rel_mode != 1:
                                relative_base = p
                            mode, to_spec = None, ""
                            pending_edge_nodes.clear()
                            continue
                        if kind == "WIRE":
                            local = _parse_draw_style(to_spec)
                            wire_style = _parse_draw_style(", ".join((begin_opts, draw_opts, to_spec)))
                            old_count = len(sch.wires)
                            sch.add_wire(
                                [cur, p], dashed=seg_dash, color=wire_style["color"], sw=wire_style["sw"],
                                arrow_start=local["arrow_start"], arrow_end=local["arrow_end"],
                                no_junction=wire_style["arrow_end"] or wire_style["arrow_start"],
                            )
                            drawn_wires_in_stmt.extend(sch.wires[old_count:])
                        if kind != "WIRE" or any(tinfo[key] for key in ("label", "value", "name", "v_label", "i_label")):
                            component = add_two_pin(
                                sch, kind, cur, p, cid=tinfo["name"], label=tinfo["label"], value=tinfo["value"],
                                label_side=tinfo["label_side"], dashed=seg_dash, invert=tinfo["invert"],
                                mirror=tinfo["mirror"], v_label=tinfo["v_label"], v_side=tinfo["v_side"],
                                v_invert=tinfo["v_invert"], i_label=tinfo["i_label"], i_side=tinfo["i_side"],
                                i_invert=tinfo["i_invert"], i_pos=tinfo["i_pos"], draw_wire=False,
                            )
                            if component.cid:
                                register_point(component.cid, ((cur[0] + p[0]) / 2, (cur[1] + p[1]) / 2))
                                comps_by_id[component.cid] = component
                        for eo, label in pending_edge_nodes:
                            place_edge_label(cur, p, eo, label)
                        if tinfo["start_dot"] and cur not in sch.dots:
                            sch.dots.append(cur)
                        if tinfo["end_dot"] and p not in sch.dots:
                            sch.dots.append(p)
                        if tinfo["start_open"] and cur not in sch.open_dots:
                            sch.open_dots.append(cur)
                        if tinfo["end_open"] and p not in sch.open_dots:
                            sch.open_dots.append(p)
                elif start_pt is None or mode is None:
                    start_pt = p
                mode, to_spec = None, ""
                pending_edge_nodes.clear()
                if rel_mode != 1 or relative_base is None:
                    relative_base = p
                cur = p
                continue

            # ۲. اتصال‌دهنده‌ها: -- ، |- ، -| ، to[...] ، rectangle ، cycle
            if s.startswith("--", pos):
                mode = "wire"
                pos += 2
                continue
            if s.startswith("|-", pos) or s.startswith("-|", pos):
                mode = s[pos : pos + 2]
                pos += 2
                continue
            if _CT_TO.match(s, pos):
                pos += 2
                while pos < n and s[pos].isspace():
                    pos += 1
                to_spec = ""
                if pos < n and s[pos] == "[":
                    to_spec, pos = _read_balanced(s, pos, "[", "]")
                mode = "to"
                continue
            if _CT_RECT.match(s, pos):
                mode = "rect"
                pos += 9
                continue
            if _CT_CYCLE.match(s, pos):
                pos += 5
                if cur is not None and start_pt is not None and mode is not None and visible_path:
                    pts = [cur, start_pt]
                    if mode in ("|-", "-|"):
                        pts.insert(1, (cur[0], start_pt[1]) if mode == "|-" else (start_pt[0], cur[1]))
                    old_count = len(sch.wires)
                    sch.add_wire(pts, dashed=style["dashed"], color=style["color"], sw=style["sw"],
                                 no_junction=style["arrow_end"] or style["arrow_start"])
                    drawn_wires_in_stmt.extend(sch.wires[old_count:])
                    cur = relative_base = start_pt
                    mode = None
                continue

            # ۳. گرهٔ میانی `node[opts] (nm) {text}`
            if _CT_NODE.match(s, pos):
                pos += 5 if s[pos] == "\\" else 4
                n_opts, n_id, n_lbl = "", "", ""
                while pos < n:
                    while pos < n and s[pos].isspace():
                        pos += 1
                    if pos < n and s[pos] == "[":
                        n_opts, pos = _read_balanced(s, pos, "[", "]")
                    elif pos < n and s[pos] == "(":
                        n_id, pos = _read_balanced(s, pos, "(", ")")
                        n_id = n_id.strip()
                    elif pos < n and s[pos] == "{":
                        n_lbl, pos = _read_balanced(s, pos, "{", "}")
                        break
                    else:
                        break

                if mode in ("wire", "|-", "-|", "to"):
                    pending_edge_nodes.append((n_opts, n_lbl))
                elif cur is not None:
                    place_node(cur, n_opts, n_id, n_lbl)
                continue

            # ۴. مختصات نام‌دار میانی `coordinate (nm)`
            if _CT_COORDINATE.match(s, pos):
                pos += 10
                while pos < n and s[pos].isspace():
                    pos += 1
                if pos < n and s[pos] == "(":
                    cname, pos = _read_balanced(s, pos, "(", ")")
                    if cur is not None:
                        register_point(cname.strip(), cur)
                continue

            if _CT_CIRCLE.match(s, pos) and cur is not None:
                pos = skip_spaces(s, pos + 6)
                radius, end = ("", pos)
                if pos < n and s[pos] == "(":
                    radius, end = _read_balanced(s, pos, "(", ")")
                elif pos < n and s[pos] == "[":
                    opts, end = _read_balanced(s, pos, "[", "]")
                    m_rad = re.fullmatch(r"\s*radius\s*=\s*(.+)", opts, re.I)
                    radius = m_rad[1] if m_rad else ""
                rad = _unit_to_px(radius) * abs(scale * local_scale)
                if rad > 0 and math.isfinite(rad):
                    if visible_path:
                        shape = Svg(10, 10)
                        shape.circle(*cur, rad, stroke=style["color"], sw=style["sw"],
                                     dash="5,4" if style["dashed"] else None)
                        sch.extra_svg.extend(shape.body)
                        sch.extra_bounds.append((cur[0] - rad, cur[1] - rad, cur[0] + rad, cur[1] + rad))
                    pos = end
                    continue
            if re.match(r"\barc\b", s[pos:]) and cur is not None:
                pos = skip_spaces(s, pos + 3)
                a = b = radius = ""
                if pos < n and s[pos] == "(":
                    value, pos = _read_balanced(s, pos, "(", ")")
                    fields = value.split(":")
                    if len(fields) == 3:
                        a, b, radius = fields
                elif pos < n and s[pos] == "[":
                    value, pos = _read_balanced(s, pos, "[", "]")
                    opts = {}
                    for option in _split_top_level(value):
                        key, sep, val = option.partition("=")
                        if sep:
                            opts[key.strip()] = val.strip()
                    a, b, radius = (opts.get(key, "") for key in ("start angle", "end angle", "radius"))
                    if not b and "delta angle" in opts and a:
                        b = str(_number(a, "شروع کمان") + _number(opts["delta angle"], "اندازهٔ کمان"))
                if not all((a, b, radius)):
                    raise CircuitError("قالب کمان TikZ باید زاویهٔ آغاز، پایان و شعاع داشته باشد")
                start = _number(a.strip(), "شروع کمان")
                delta = _number(b.strip(), "پایان کمان") - start
                r = _unit_to_px(radius) * scale * local_scale
                if not math.isfinite(delta) or abs(delta) > 360 or r == 0:
                    raise CircuitError("شعاع و دامنهٔ کمان TikZ معتبر نیست")
                ang = math.radians(start % 360)
                cx, cy = cur[0] - r * math.cos(ang), cur[1] + r * math.sin(ang)
                segments = max(1, math.ceil(abs(delta) / 5.0))
                angles = [ang + math.radians(delta * k / segments) for k in range(1, segments + 1)]
                pts = [cur, *((cx + r * math.cos(t), cy - r * math.sin(t)) for t in angles)]
                if visible_path:
                    old_count = len(sch.wires)
                    sch.add_wire(pts, dashed=style["dashed"], color=style["color"], sw=style["sw"],
                                 no_junction=style["arrow_end"] or style["arrow_start"])
                    drawn_wires_in_stmt.extend(sch.wires[old_count:])
                cur = relative_base = pts[-1]
                continue
            sch.notes.append(f"بخش پشتیبانی‌نشده در مسیر TikZ: {s[pos:pos + 100]}")
            break

        # اعمال پیکان‌های `\draw[->]` / `\draw[<-]` / `\draw[<->]` روی ابتدا و انتهای مسیر
        if drawn_wires_in_stmt:
            if style["arrow_start"]:
                drawn_wires_in_stmt[0].arrow_start = True
            if style["arrow_end"]:
                drawn_wires_in_stmt[-1].arrow_end = True

    if not any((sch.comps, sch.blocks, sch.wires, sch.extra_svg, sch.labels, sch.grounds, sch.dots, sch.open_dots)):
        detail = f" ({sch.notes[0]})" if sch.notes else ""
        raise CircuitError("هیچ بخش قابل‌رسمی در کد circuitikz/tikz یافت نشد" + detail)
    return sch


# ----------------------------------------------------------------------------
# ۱۳. موتور اختصاصی بلوک‌دیاگرام سیستمی، کنترلی و دیجیتال (blockdiag)
# ----------------------------------------------------------------------------
_JSON_STRING = r'"(?:[^"\\\\]|\\\\.)*"'
_JSON_COMMENT = re.compile(_JSON_STRING + r'|(?P<comment>//[^\r\n]*)')
_JSON_TRAILING_COMMA = re.compile(_JSON_STRING + r'|(?P<comma>,)(?=\s*[}\]])')
_NUMBER = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?"


def _number(value: Any, label: str, *, positive: bool = False) -> float:
    try:
        n = float(value)
    except (TypeError, ValueError, OverflowError) as exc:
        raise CircuitError(f"عدد نامعتبر برای «{label}»: {value}") from exc
    if not math.isfinite(n) or (positive and n <= 0):
        raise CircuitError(f"مقدار «{label}» باید عدد متناهی" + (" و مثبت باشد" if positive else " باشد"))
    return n


def _loads_tolerant_json(raw: str) -> Dict[str, Any]:
    """Accept line comments and trailing commas outside string literals."""
    s = _JSON_COMMENT.sub(lambda m: "" if m["comment"] is not None else m[0], raw)
    s = _JSON_TRAILING_COMMA.sub(lambda m: "" if m["comma"] else m[0], s)
    try:
        data = json.loads(s)
    except json.JSONDecodeError as exc:
        raise CircuitError(f"JSON نامعتبر در خط {exc.lineno}، ستون {exc.colno}: {exc.msg}") from exc
    if not isinstance(data, dict):
        raise CircuitError("ورودی JSON باید یک شیء باشد")
    return data


def _records(spec: Dict[str, Any], key: str) -> List[Dict[str, Any]]:
    data = spec.get(key)
    if data is None:
        return []
    if not isinstance(data, list) or any(not isinstance(item, dict) for item in data):
        raise CircuitError(f"«{key}» باید آرایه‌ای از اشیای JSON باشد")
    return data


def _numeric_pair(pair: Any, label: str) -> Pt:
    if not isinstance(pair, (list, tuple)) or len(pair) != 2:
        raise CircuitError(f"«{label}» باید شامل دو مختصات باشد")
    return _number(pair[0], label), _number(pair[1], label)


_PORT_DIRECTIONS = {
    "west": (-1, 0), "left": (-1, 0), "w": (-1, 0),
    "east": (1, 0), "right": (1, 0), "e": (1, 0),
    "north": (0, -1), "top": (0, -1), "n": (0, -1),
    "south": (0, 1), "bottom": (0, 1), "s": (0, 1),
}
_PORT_RE = rf"[\w-]+(?:\.[A-Za-z]+)?(?::{_NUMBER})?"


def _crosses_block(path: Sequence[Pt], blocks: Sequence[BlockBox]) -> bool:
    for a, b in zip(path, path[1:]):
        if a == b:
            continue
        x0, x1 = sorted((a[0], b[0]))
        y0, y1 = sorted((a[1], b[1]))
        if any(x0 < bx1 - 0.1 and x1 > bx0 + 0.1 and y0 < by1 - 0.1 and y1 > by0 + 0.1
               for bx0, by0, bx1, by1 in (box.bbox for box in blocks)):
            return True
    return False


def _route_block_connection(
    p1: Pt,
    side1: str,
    p2: Pt,
    side2: str,
    blocks: Sequence[BlockBox],
    route: str = "auto",
    margin: float = 52.0,
) -> Tuple[List[Pt], Pt, str]:
    """
    مسیریابی عمودبرهم (Orthogonal) تمیز بین دو بلوک با دور زدن کامل تمام جعبه‌ها.
    خروجی: (نقاط مسیر، نقطهٔ پیشنهادی برچسب، تراز برچسب start/end/middle).
    """
    r = (route or "auto").lower().strip()
    if r not in {"auto", "direct", "right", "left", "top", "bottom"}:
        raise CircuitError(f"مسیر «{route}» در blockdiag معتبر نیست")
    direct = [p1, p2]
    aligned = abs(p1[0] - p2[0]) < 0.01 or abs(p1[1] - p2[1]) < 0.01
    if r == "direct" or (r == "auto" and aligned and not _crosses_block(direct, blocks)):
        return direct, ((p1[0] + p2[0]) / 2, (p1[1] + p2[1]) / 2 - 10), "middle"

    left = min([p1[0], p2[0]] + [b.x for b in blocks]) - margin
    right = max([p1[0], p2[0]] + [b.x + b.w for b in blocks]) + margin
    top = min([p1[1], p2[1]] + [b.y for b in blocks]) - margin
    bottom = max([p1[1], p2[1]] + [b.y + b.h for b in blocks]) + margin
    dx1, dy1 = _PORT_DIRECTIONS.get(side1, (0, 0))
    dx2, dy2 = _PORT_DIRECTIONS.get(side2, (0, 0))
    stub = 14.0
    a = (p1[0] + dx1 * stub, p1[1] + dy1 * stub)
    b = (p2[0] + dx2 * stub, p2[1] + dy2 * stub)
    mx, my = (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
    lane_paths = {
        "right": ([(right, a[1]), (right, b[1])], (right + 12, my + 4), "start"),
        "left": ([(left, a[1]), (left, b[1])], (left - 12, my + 4), "end"),
        "top": ([(a[0], top), (b[0], top)], (mx, top - 12), "middle"),
        "bottom": ([(a[0], bottom), (b[0], bottom)], (mx, bottom + 20), "middle"),
    }
    if r != "auto":
        mid, label, anchor = lane_paths[r]
        return [p1, a, *mid, b, p2], label, anchor

    paths = [
        ([(b[0], a[1])], (mx, a[1] - 12), "middle"),
        ([(a[0], b[1])], (mx, b[1] - 12), "middle"),
        ([(mx, a[1]), (mx, b[1])], (mx, my - 10), "middle"),
        ([(a[0], my), (b[0], my)], (mx, my - 10), "middle"),
        *lane_paths.values(),
    ]
    full_paths = [([p1, a, *mid, b, p2], label, anchor) for mid, label, anchor in paths]
    valid = [item for item in full_paths if not _crosses_block(item[0], blocks)]
    if not valid:
        detour = orthogonal_route(a, b, [box.bbox for box in blocks])
        if detour:
            return [p1, *detour, p2], (mx, my - 10), "middle"
        return full_paths[0]
    return min(valid, key=lambda item: sum(math.dist(x, y) for x, y in zip(item[0], item[0][1:])))


def parse_blockdiag(code: str) -> Schematic:
    """
    موتور اختصاصی بلوک‌دیاگرام دیجیتال و کنترلی (پشتیبانی از DSL متنی ساده و JSON).

    نمونهٔ DSL متنی (دقیقاً برای مدار ترتیبی سنکرون):
      title: ساختار کلی مدار ترتیبی سنکرون
      box comb at (0, 2.2) w=250 h=84 color=blue : مدار ترکیبی \\ (AND, OR, XOR, ...)
      box ff   at (0, 0)   w=250 h=76 color=teal : فلیپ‌فلاپ‌ها \\ (حافظه ۱ بیتی)
      in  ورودی‌ها (x) -> comb.west:-0.25
      out comb.east:-0.25 -> خروجی‌ها (y)
      connect comb.east:0.25 -> ff.east : ورودی‌های تحریک \\ (D, T, J, K, ...) [route=right]
      connect ff.west -> comb.west:0.25 : حالت فعلی Q(t) [route=left]
      clock پالس ساعت (Clock) -> ff.south
    """
    sch = Schematic(auto_junctions=False)
    raw = (code or "").strip()
    blocks: Dict[str, BlockBox] = {}
    sums: Dict[str, Comp] = {}
    grid_x, grid_y = 220.0, 90.0

    def resolve_port(ref: str, default_side: str = "east") -> Tuple[Pt, str]:
        if not re.fullmatch(_PORT_RE, ref.strip()):
            raise CircuitError(f"مرجع پورت «{ref}» در blockdiag نامعتبر است")
        base, _, offset = ref.strip().partition(":")
        nid, _, side = base.partition(".")
        side = side.lower() or default_side
        if side not in _PORT_DIRECTIONS and side != "center":
            raise CircuitError(f"جهت پورت «{side}» در blockdiag نامعتبر است")
        off = _number(offset, ref) if offset else 0.0
        if not -0.5 <= off <= 0.5:
            raise CircuitError(f"جابه‌جایی پورت «{ref}» باید بین -۰٫۵ و ۰٫۵ باشد")
        if nid in blocks:
            return blocks[nid].anchor(side, off), side
        if nid in sums:
            dx, dy = _PORT_DIRECTIONS.get(side, (0, 0))
            pins = sums[nid].pins
            pin = {(-1, 0): "W", (1, 0): "E", (0, -1): "N", (0, 1): "S"}.get((dx, dy))
            if off:
                raise CircuitError("جابجایی روی پورت گرهٔ جمع تعریف نشده است")
            center = ((pins["E"][0] + pins["W"][0]) / 2, pins["E"][1])
            return (pins[pin] if pin else center), side
        raise CircuitError(f"بلوک یا گره «{nid}» در blockdiag تعریف نشده است")

    def check_id(cid: str) -> None:
        if not re.fullmatch(r"[\w-]+", cid):
            raise CircuitError(f"شناسهٔ «{cid}» در blockdiag نامعتبر است")
        if cid in blocks or cid in sums:
            raise CircuitError(f"شناسهٔ «{cid}» در blockdiag تکراری است")

    def connect(src, dst, label="", route="auto", dashed=False, bus=""):
        p1, s1 = resolve_port(src, "east")
        p2, s2 = resolve_port(dst, "west")
        if p1 == p2:
            raise CircuitError(f"پورت‌های «{src}» و «{dst}» مختصات یکسان دارند")
        pts, lpt, lanc = _route_block_connection(p1, s1, p2, s2, sch.blocks, route=route)
        if route == "auto" and _crosses_block(pts, sch.blocks):
            sch.notes.append(f"مسیر آزاد بین «{src}» و «{dst}» پیدا نشد")
        sch.add_wire(pts, arrow_end=True, dashed=dashed, bus_width=bus, no_junction=True)
        if label:
            sch.add_label(lpt, label, size=11.5, anchor=lanc, bg="#ffffff", pinned=True)

    def add_external_stub(port_ref: str, label: str, incoming: bool, default_side: str, stub_len: float = 82.0, bus: str = ""):
        pt, side = resolve_port(port_ref, default_side=default_side)
        dx, dy = _PORT_DIRECTIONS.get(side, (-1, 0) if incoming else (1, 0))
        outer = (pt[0] + dx * stub_len, pt[1] + dy * stub_len)
        if incoming:
            sch.add_wire([outer, pt], arrow_end=True, bus_width=bus, no_junction=True)
        else:
            sch.add_wire([pt, outer], arrow_end=True, bus_width=bus, no_junction=True)

        if label:
            if abs(dx) > 0.5:
                anc = "end" if dx < 0 else "start"
                sch.add_label((outer[0] + dx * 10.0, outer[1] + 4.5), label, size=12.5, anchor=anc, pinned=True)
            else:
                oy = -10.0 if dy < 0 else 20.0
                sch.add_label((outer[0], outer[1] + oy), label, size=12.5, anchor="middle", pinned=True)

    def grid_position(meta: str, default: Pt) -> Pt:
        match = re.search(rf"\bat\s*\(\s*({_NUMBER})\s*,\s*({_NUMBER})\s*\)", meta, re.I)
        if match:
            return _number(match[1], "x") * grid_x, -_number(match[2], "y") * grid_y
        if re.search(r"\bat\b", meta, re.I):
            raise CircuitError("مختصات at در blockdiag نامعتبر است")
        return default

    # ---- حالت JSON ----
    if raw.startswith("{"):
        spec = _loads_tolerant_json(raw)
        sch.title = str(spec.get("title", ""))
        box_specs = _records(spec, "boxes") or _records(spec, "blocks")
        # Reserve explicit positions before placing omitted ones.
        for b in sorted(box_specs, key=lambda row: "at" not in row):
            cid = str(b.get("id", ""))
            check_id(cid)
            txt = str(b.get("text") or b.get("label") or cid)
            est_w, est_h = _estimate_label_size(txt, 13.0)
            bw = _number(b.get("w", max(est_w + 38.0, 150.0)), f"{cid}.w", positive=True)
            bh = _number(b.get("h", max(est_h + 24.0, 62.0)), f"{cid}.h", positive=True)
            if "at" in b:
                x, y = _numeric_pair(b["at"], f"{cid}.at")
                cx, cy = x * grid_x, -y * grid_y
            else:
                cx = max((box.x + box.w for box in sch.blocks), default=-bw / 2.0 - 70.0) + bw / 2.0 + 70.0
                cy = 0.0
            fill, stroke = _parse_box_theme(str(b.get("color", "blue")))
            bx = BlockBox(cid=cid, x=cx - bw / 2.0, y=cy - bh / 2.0, w=bw, h=bh, text=txt, fill=fill, stroke=stroke)
            sch.blocks.append(bx)
            blocks[cid] = bx
        for sm in _records(spec, "sums"):
            cid = str(sm.get("id", ""))
            check_id(cid)
            x, y = _numeric_pair(sm.get("at", [0.0, 0.0]), f"{cid}.at")
            c = add_multi(sch, "SUM", (x * grid_x, -y * grid_y), cid=cid)
            sums[cid] = c
        for inp in _records(spec, "inputs"):
            add_external_stub(str(inp.get("to", "")), str(inp.get("label", "")), True, "west", bus=str(inp.get("bus", "")))
        for outp in _records(spec, "outputs"):
            add_external_stub(str(outp.get("from", "")), str(outp.get("label", "")), False, "east", bus=str(outp.get("bus", "")))
        for clk in _records(spec, "clocks"):
            add_external_stub(str(clk.get("to", "")), str(clk.get("label", "Clock")), True, "south", stub_len=56.0)
        for cn in _records(spec, "connections"):
            connect(str(cn.get("from", "")), str(cn.get("to", "")), str(cn.get("label") or ""),
                    str(cn.get("route", "auto")), bool(cn.get("dashed", False)), str(cn.get("bus") or ""))
        if not sch.blocks and not sums:
            raise CircuitError("بلوک blockdiag هیچ جعبه‌ای ندارد")
        return sch

    # ---- حالت DSL متنی ساده ----
    auto_row = 0.0
    connection_lines = []
    for line_no, raw_ln in enumerate(raw.splitlines(), 1):
        s = raw_ln.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue
        m_t = re.match(r"^title\s*[:=]\s*(.+)$", s, re.I)
        if m_t:
            sch.title = m_t.group(1).strip()
            continue

        # box <id> [at (x,y)] [w=...] [h=...] [color=...] : متن جعبه
        m_box = re.match(r"^box\s+([A-Za-z_][A-Za-z0-9_-]*)(.*?)\s*:\s*(.+)$", s, re.I)
        if m_box:
            cid, meta, txt = m_box.group(1).strip(), m_box.group(2), m_box.group(3).strip()
            check_id(cid)
            est_w, est_h = _estimate_label_size(txt, 13.0)
            bw = max(est_w + 40.0, 170.0)
            bh = max(est_h + 24.0, 62.0)
            m_w = re.search(r"\bw\s*=\s*(\S+)", meta, re.I)
            m_h = re.search(r"\bh\s*=\s*(\S+)", meta, re.I)
            if m_w:
                bw = _number(m_w[1], f"{cid}.w", positive=True)
            if m_h:
                bh = _number(m_h[1], f"{cid}.h", positive=True)
            cx, cy = grid_position(meta, (0.0, auto_row * 130.0))
            if not re.search(r"\bat\b", meta, re.I):
                auto_row += 1.0
            fill, stroke = _parse_box_theme(meta, default="blue")
            bx = BlockBox(cid=cid, x=cx - bw / 2.0, y=cy - bh / 2.0, w=bw, h=bh, text=txt, fill=fill, stroke=stroke)
            sch.blocks.append(bx)
            blocks[cid] = bx
            continue

        # sum <id> [at (x,y)]
        m_sum = re.match(r"^sum\s+([A-Za-z_][A-Za-z0-9_-]*)(.*)$", s, re.I)
        if m_sum:
            cid, meta = m_sum.group(1).strip(), m_sum.group(2)
            check_id(cid)
            cx, cy = grid_position(meta, (0.0, 0.0))
            sums[cid] = add_multi(sch, "SUM", (cx, cy), cid=cid)
            continue

        connection_lines.append((line_no, s))

    for line_no, s in connection_lines:
        # in <label> -> <target> [bus=...]
        m_in = re.match(r"^in(?:put)?\s+(.+?)\s*->\s*([^\s\[]+)(.*)$", s, re.I)
        if m_in:
            m_bus = re.search(r"bus\s*=\s*([A-Za-z0-9]+)", m_in.group(3), re.I)
            add_external_stub(m_in.group(2), m_in.group(1).strip(), True, "west", bus=m_bus.group(1) if m_bus else "")
            continue

        # clock <label> -> <target>
        m_clk = re.match(r"^clock\s+(.+?)\s*->\s*([^\s\[]+)", s, re.I)
        if m_clk:
            add_external_stub(m_clk.group(2), m_clk.group(1).strip(), True, "south", stub_len=56.0)
            continue

        # out <source> -> <label> [bus=...]
        m_out = re.match(r"^out(?:put)?\s+([^\s]+)\s*->\s*(.+?)(?:\s*\[([^\]]*)\])?$", s, re.I)
        if m_out:
            m_bus = re.search(r"bus\s*=\s*([A-Za-z0-9]+)", m_out.group(3) or "", re.I)
            add_external_stub(m_out.group(1), m_out.group(2).strip(), False, "east", bus=m_bus.group(1) if m_bus else "")
            continue

        # [connect] <src> -> <dst> [: label] [route=..., bus=..., dashed]
        m_cn = re.match(rf"^(?:connect\s+)?({_PORT_RE})\s*->\s*({_PORT_RE})(?=\s|[:\[]|$)(.*)$", s, re.I)
        if m_cn:
            src_ref, dst_ref, rest = m_cn.group(1), m_cn.group(2), m_cn.group(3).strip()
            opts_str = ""
            m_opt = re.search(r"\[([^\]]*)\]\s*$", rest)
            if m_opt:
                opts_str = m_opt.group(1)
                rest = rest[: m_opt.start()].strip()
            lbl = rest.lstrip(":").strip() if rest.startswith(":") else rest
            m_rt = re.search(r"route\s*=\s*([a-z]+)", opts_str, re.I)
            m_bus = re.search(r"bus\s*=\s*([A-Za-z0-9]+)", opts_str, re.I)
            route = m_rt.group(1).lower() if m_rt else "auto"
            dashed = "dashed" in opts_str.lower()
            connect(src_ref, dst_ref, lbl, route, dashed, m_bus[1] if m_bus else "")
            continue
        raise CircuitError(f"خط {line_no} blockdiag نامعتبر است: {s}")

    if not sch.blocks and not sums:
        raise CircuitError("بلوک blockdiag هیچ جعبه‌ای ندارد")
    return sch


# ============================================================================
# بخش ۴ از ۵: پارسرهای ارتقایافتهٔ مدار منطقی (parse_logic)، SPICE (parse_spice)
# و کنترل صنعتی نردبانی NEMA/IEC (parse_ladder)
# ============================================================================


# ----------------------------------------------------------------------------
# ۱۴. پارسر ارتقایافتهٔ مدارهای منطقی (حلقه‌های بازخورد + باس چندبیتی + اجتناب از موانع)
# ----------------------------------------------------------------------------
_SEQ_LOGIC_ICS: Set[str] = {
    "DFF", "JKFF", "SRFF", "TFF", "LATCH", "COUNTER", "SHIFTREG",
    "RAM", "ROM", "PROM", "EPROM", "MV_AST", "MV_MONO", "MV_BI",
}


def _split_bus_token(tok: str) -> Tuple[str, str]:
    """
    استخراج نام پایهٔ سیگنال و عرض باس چندبیتی:
      'A/8'      -> ('A', '8')
      'DATA[7:0]'-> ('DATA', '8')
      'ADDR[0:3]'-> ('ADDR', '4')
      'U1.Q/4'   -> ('U1.Q', '4')
      'CLK'      -> ('CLK', '')
    """
    s = (tok or "").strip()
    m_sl = re.match(r"^(.+?)/([0-9]+)$", s)
    if m_sl:
        width = int(m_sl.group(2))
        if width == 0:
            raise CircuitError(f"عرض باس «{s}» باید بزرگ‌تر از صفر باشد")
        return m_sl.group(1).strip(), str(width)
    m_br = re.match(r"^(.+?)\[\s*(\d+)\s*:\s*(\d+)\s*\]$", s)
    if m_br:
        hi, lo = int(m_br.group(2)), int(m_br.group(3))
        return m_br.group(1).strip(), str(abs(hi - lo) + 1)
    return s, ""


def _flatten_logic_rhs(rhs: str, hidden: List[Dict[str, Any]], counter: List[int]) -> str:
    """
    بازکردن عبارات تودرتو مانند `XOR(AND(A, B), C)` یا `DFF(D=AND(A,B), CLK=CLK)`
    بدون ایجاد گیت `BUF` اضافی در سطح ریشه.
    """
    pat = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)\s*\(")

    def split_args(inner: str) -> List[str]:
        out, depth, cur = [], 0, []
        for ch in inner:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth = max(0, depth - 1)
            if ch == "," and depth == 0:
                out.append("".join(cur).strip())
                cur = []
            else:
                cur.append(ch)
        tail = "".join(cur).strip()
        if tail:
            out.append(tail)
        return [o for o in out if o]

    def split_named_arg(arg_s: str) -> Tuple[str, str]:
        """تشخیص آرگومان نام‌دار `PIN=expr` در عمق صفر."""
        depth = 0
        for idx, ch in enumerate(arg_s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth = max(0, depth - 1)
            elif ch == "=" and depth == 0:
                lhs_k = arg_s[:idx].strip()
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'~/-]*", lhs_k):
                    return lhs_k, arg_s[idx + 1 :].strip()
                break
        return "", arg_s.strip()

    def walk(expr: str, is_root: bool) -> str:
        expr = expr.strip()
        m = pat.match(expr)
        if not m or not expr.endswith(")"):
            return expr
        depth, i = 0, m.end() - 1
        while i < len(expr):
            if expr[i] == "(":
                depth += 1
            elif expr[i] == ")":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        if i != len(expr) - 1:
            return expr

        raw_args = split_args(expr[m.end() : i])
        new_args: List[str] = []
        for a in raw_args:
            pname, pexpr = split_named_arg(a)
            walked = walk(pexpr, is_root=False)
            new_args.append(f"{pname}={walked}" if pname else walked)

        rebuilt = f"{m.group(1)}(" + ", ".join(new_args) + ")"
        if is_root:
            return rebuilt
        counter[0] += 1
        tmp = f"__T{counter[0]}"
        hidden.append({"lhs": [tmp], "rhs": rebuilt, "at": None, "bus": {}})
        return tmp

    return walk(rhs, is_root=True)


def _seg_hits_any_bbox(
    a: Pt,
    b: Pt,
    bboxes: Sequence[Tuple[float, float, float, float]],
    ignore_ids: Set[int],
    pad: float = 7.0,
) -> bool:
    """بررسی برخورد پاره‌خط افقی یا عمودی با بدنهٔ گیت‌ها/آی‌سی‌های میانی."""
    ax, ay = a
    bx, by = b
    x_lo, x_hi = min(ax, bx), max(ax, bx)
    y_lo, y_hi = min(ay, by), max(ay, by)
    for idx, (rx0, ry0, rx1, ry1) in enumerate(bboxes):
        if idx in ignore_ids:
            continue
        if x_hi >= rx0 - pad and x_lo <= rx1 + pad and y_hi >= ry0 - pad and y_lo <= ry1 + pad:
            return True
    return False


def _route_logic_wire(
    sp: Pt,
    ep: Pt,
    bboxes: Sequence[Tuple[float, float, float, float]],
    ignore_ids: Set[int],
    is_feedback: bool,
    track_idx: int,
    fb_idx: int,
    global_y0: float,
    global_y1: float,
) -> List[Pt]:
    """
    مسیریابی عمودبرهم بدون برخورد برای مدارهای منطقی:
      - یال‌های بازخورد (Feedback): از کانال مجزای پایین (یا بالا) دور می‌زنند.
      - یال‌های پرشی (چندستونه): در صورت برخورد با گیت‌های ستون میانی، از کانال آزاد
        بین ردیف‌ها یا بالای مدار عبور می‌کنند.
    """
    def around_bodies(fallback: List[Pt]) -> List[Pt]:
        obstacles = [box for i, box in enumerate(bboxes) if i not in ignore_ids]
        return orthogonal_route(sp, ep, obstacles, clearance=7.0) or fallback

    if is_feedback or sp[0] >= ep[0] - 8.0:
        lead = (fb_idx % 5) * 11.0
        use_top = (sp[1] + ep[1]) / 2.0 < (global_y0 + global_y1) / 2.0 - 15.0
        top = global_y0 - 34.0 - fb_idx * 16.0
        bottom = global_y1 + 34.0 + fb_idx * 16.0
        channels = (top, bottom) if use_top else (bottom, top)
        first = None
        for yc in channels:
            for extra in (0, 32, 64):
                out_x, in_x = sp[0] + 22 + lead + extra, ep[0] - 24 - lead - extra
                path = [sp, (out_x, sp[1]), (out_x, yc), (in_x, yc), (in_x, ep[1]), ep]
                if first is None:
                    first = path
                if not any(_seg_hits_any_bbox(a, b, bboxes, ignore_ids) for a, b in zip(path, path[1:]) if a != b):
                    return path
        return around_bodies(first or [sp, ep])

    if abs(sp[1] - ep[1]) < 1.5 and not _seg_hits_any_bbox(sp, ep, bboxes, ignore_ids):
        return [sp, ep]

    stagger = ((track_idx % 5) - 2) * 10.0
    midx = clamp((sp[0] + ep[0]) / 2.0 + stagger, sp[0] + 18.0, ep[0] - 18.0)
    cand_z = [sp, (midx, sp[1]), (midx, ep[1]), ep]
    if not any(_seg_hits_any_bbox(cand_z[k], cand_z[k + 1], bboxes, ignore_ids) for k in range(3)):
        return cand_z

    out_x = sp[0] + 20.0 + (track_idx % 4) * 9.0
    in_x = ep[0] - 20.0 - (track_idx % 4) * 9.0
    mid_y = (sp[1] + ep[1]) / 2.0
    cand_ys = [
        mid_y,
        mid_y - 52.0,
        mid_y + 52.0,
        global_y0 - 28.0 - (track_idx % 4) * 14.0,
        global_y1 + 28.0 + (track_idx % 4) * 14.0,
    ]
    for yc in cand_ys:
        path = [sp, (out_x, sp[1]), (out_x, yc), (in_x, yc), (in_x, ep[1]), ep]
        if not any(_seg_hits_any_bbox(path[k], path[k + 1], bboxes, ignore_ids) for k in range(len(path) - 1)):
            return path

    yc_safe = global_y0 - 32.0 - (track_idx % 6) * 14.0
    return around_bodies([sp, (out_x, sp[1]), (out_x, yc_safe), (in_x, yc_safe), (in_x, ep[1]), ep])


_LOGIC_CONSTANTS = {"0", "1", "GND", "VCC", "VDD", "HIGH", "LOW"}
_LOGIC_BIT = re.compile(r"^(.+)\[(\d+)\]$")


def _logic_token(token: str) -> Tuple[str, Any]:
    if token.upper() in _LOGIC_CONSTANTS or re.fullmatch(r"0b[01xz]+", token, re.I):
        return "const", token
    if "." in token:
        component, pin = token.split(".", 1)
        return "pin", (component, pin)
    return "sig", token


@dataclass
class _LogicNetlist:
    title: str
    inputs: List[str]
    outputs: List[str]
    buses: Dict[str, Tuple[int, ...]]
    statements: List[Dict[str, Any]]
    drivers: Dict[str, int]
    components: Dict[str, int]

    def source(self, token: str) -> Tuple[Optional[int], str]:
        kind, value = _logic_token(token)
        if token in self.drivers:
            index = self.drivers[token]
            rec = self.statements[index]
            return index, rec["output_pins"][rec["outs"].index(token)]
        if kind == "const" or token in self.inputs:
            return None, token
        if kind == "pin":
            component, pin = value
            if component not in self.components:
                raise CircuitError(f"بلوک تعریف‌نشده در DSL منطقی: «{component}»")
            index = self.components[component]
            actual = next((p for p in self.statements[index]["output_pins"] if p.casefold() == pin.casefold()), None)
            if actual is None:
                raise CircuitError(f"پین خروجی «{pin}» در «{component}» وجود ندارد")
            return index, actual
        raise CircuitError(f"سیگنال تعریف‌نشده در DSL منطقی: «{token}»")


def _logic_ports(rec: Dict[str, Any]) -> None:
    fn, bindings = rec["fname"], rec["bindings"]
    if fn in GATE_SHAPES:
        if not bindings:
            raise CircuitError(f"گیت {fn} حداقل به یک ورودی نیاز دارد")
        count = 1 if fn in {"NOT", "BUF", "TRI", "SCHMITT"} else len(bindings)
        lhs = [f"in{i + 1}" for i in range(count)]
        if fn == "TRI":
            lhs.append("EN")
        rhs = ["out"]
    elif fn in IC_DEFS:
        _, left, right, top, bottom = IC_DEFS[fn]
        lhs = left + top + ([] if fn == "COUNTER" else bottom)
        rhs = right + (bottom if fn == "COUNTER" else [])
    else:
        reserved = {b[0].upper() for b in bindings if b[0]}
        unnamed = (f"I{i}" for i in range(1, len(bindings) + len(reserved) + 1) if f"I{i}" not in reserved)
        lhs = [b[0] or next(unnamed) for b in bindings] or ["IN"]
        rhs = list(rec["outs"])
    named_pins = {name.casefold(): name for name in lhs}
    if fn in GATE_SHAPES:
        named_pins["in"] = "in1"
    occupied = set()
    for pin, _, _ in bindings:
        if pin:
            actual = named_pins.get(pin.casefold())
            if actual is None:
                raise CircuitError(f"پین ورودی «{pin}» در «{rec['id']}» وجود ندارد")
            if actual in occupied:
                raise CircuitError(f"پین «{pin}» در «{rec['id']}» چند بار مقداردهی شده است")
            occupied.add(actual)
    positional = iter(pin for pin in lhs if pin not in occupied)
    pin_args = []
    for pin, token, _ in bindings:
        target = named_pins[pin.casefold()] if pin else next(positional, None)
        if target is None:
            raise CircuitError(f"تعداد ورودی‌های «{rec['id']}» بیش از تعداد پین‌های تعریف‌شده است")
        pin_args.append((target, token))
    if len(rec["outs"]) > len(rhs):
        raise CircuitError(f"تعداد خروجی‌های «{rec['id']}» بیش از تعداد پین‌های تعریف‌شده است")
    rec.update(input_pins=lhs, output_pins=rhs, pin_args=pin_args)


def _infer_logic_buses(statements: List[Dict[str, Any]], buses: Dict[str, Tuple[int, ...]]) -> None:
    from collections import deque

    from circuit_logic import VECTOR_GATES, VECTOR_CONTROL_PINS

    def canonical(token: str) -> str:
        component, dot, pin = token.partition(".")
        return component + dot + pin.lower()

    def width(token: str) -> int:
        if re.fullmatch(r"0b[01xz]+", token, re.I):
            return len(token) - 2
        return len(buses.get(canonical(token), (0,)))

    def ports(rec):
        for i, pin in enumerate(rec["output_pins"]):
            alias = f"{rec['id']}.{pin.lower()}"
            yield (rec["outs"][i] if i < len(rec["outs"]) else alias), alias

    def widths_for(rec):
        return [width(name) for pin, name in rec["pin_args"] if pin not in VECTOR_CONTROL_PINS]

    sinks: Dict[str, Set[int]] = {}
    for i, rec in enumerate(statements):
        for _, name in rec["pin_args"]:
            sinks.setdefault(canonical(name), set()).add(i)
        for signal, alias in ports(rec):
            bits = buses.get(signal, buses.get(alias))
            if bits is not None:
                if alias in buses and buses[alias] != bits:
                    raise CircuitError(f"عرض باس «{signal}» با «{alias}» سازگار نیست")
                buses[signal] = buses[alias] = bits

    declared = set(buses)
    remaining = deque(range(len(statements)))
    queued = set(remaining)
    while remaining:
        i = remaining.popleft()
        queued.remove(i)
        rec = statements[i]
        fn = rec["fname"]
        if fn not in VECTOR_GATES:
            continue
        widths = widths_for(rec)
        for signal, alias in ports(rec):
            current = width(signal)
            inferred = sum(widths) if fn == "PACK" else max([current, *widths])
            if not 1 <= inferred <= 64:
                raise CircuitError(f"عرض باس «{signal}» باید بین ۱ تا ۶۴ بیت باشد")
            if inferred == current:
                continue
            if signal in declared:
                continue
            buses[signal] = buses[alias] = tuple(range(inferred))
            for dest in (sinks.get(signal, set()) | sinks.get(alias, set())) - queued:
                remaining.append(dest)
                queued.add(dest)

    for rec in statements:
        if rec["fname"] not in VECTOR_GATES:
            continue
        widths = widths_for(rec)
        for signal, _ in ports(rec):
            if signal not in declared:
                continue
            actual = width(signal)
            expected = sum(widths) if rec["fname"] == "PACK" else max([actual, *widths])
            if expected != actual:
                raise CircuitError(f"عرض سیگنال «{signal}» با عرض باس تعریف‌شده سازگار نیست")


def _compile_logic(text: str, watch: Sequence[str] = ()) -> _LogicNetlist:
    title = ""
    inputs: List[str] = []
    outputs: List[str] = []
    buses: Dict[str, Tuple[int, ...]] = {}
    stmts: List[Dict[str, Any]] = []
    flat_counter = [0]

    def bus_token(token: str) -> Tuple[str, str]:
        base, width = _split_bus_token(token)
        if width:
            count = int(width)
            if count > 64:
                raise CircuitError(f"عرض باس «{base}» نباید بیش از ۶۴ بیت باشد")
            match = re.search(r"\[\s*(\d+)\s*:\s*(\d+)\s*\]$", token)
            if match:
                msb, lsb = map(int, match.groups())
                step = 1 if msb > lsb else -1
                bits = tuple(range(lsb, msb + step, step))
            else:
                bits = tuple(range(count))
            if base in buses and buses[base] != bits:
                raise CircuitError(f"عرض یا ترتیب بیت‌های باس «{base}» ناسازگار است")
            buses[base] = bits
        return base, width

    for line in (text or "").splitlines():
        s = line.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue
        s = s.split("#")[0].strip()
        if not s:
            continue
        m_t = re.match(r"^title\s*[:=]\s*(.+)$", s, re.I)
        if m_t:
            title = m_t.group(1).strip()
            continue

        at = None
        ma = re.search(r"@\s*\(\s*([-\d.]+)\s*,\s*([-\d.]+)\s*\)", s)
        if ma:
            at = (float(ma.group(1)), float(ma.group(2)))
            s = s[: ma.start()].strip()

        m_in = re.match(r"^IN(?:PUT)?\s+(.+)$", s, re.I)
        if m_in:
            for raw_tok in m_in.group(1).split(","):
                tok = raw_tok.strip()
                if not tok:
                    continue
                base, _ = bus_token(tok)
                if base not in inputs:
                    inputs.append(base)
            continue

        m_out = re.match(r"^OUT(?:PUT)?\s+(.+)$", s, re.I)
        if m_out:
            for raw_tok in m_out.group(1).split(","):
                tok = raw_tok.strip()
                if not tok:
                    continue
                base, _ = bus_token(tok)
                if base not in outputs:
                    outputs.append(base)
            continue

        m_eq = re.match(r"^([A-Za-z_][\w'\[\]:/]*(?:\s*,\s*[A-Za-z_][\w'\[\]:/]*)*)\s*=\s*(.+)$", s)
        if m_eq:
            lhs: List[str] = []
            for raw_l in m_eq.group(1).split(","):
                base, _ = bus_token(raw_l.strip())
                lhs.append(base)
            hidden: List[Dict[str, Any]] = []
            rhs = _flatten_logic_rhs(m_eq.group(2).strip(), hidden, flat_counter)
            stmts.extend(hidden)
            stmts.append({"lhs": lhs, "rhs": rhs, "at": at})
            continue

        raise CircuitError(f"خط نامعتبر در DSL منطقی: {s}")

    if not stmts and not inputs:
        raise CircuitError("مدار منطقی خالی است")

    def split_arg_binding(raw_arg: str) -> Tuple[str, str, str]:
        s = raw_arg.strip()
        pin_ov = ""
        if "=" in s:
            k_part, v_part = s.split("=", 1)
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'~/-]*", k_part.strip()):
                pin_ov = k_part.strip()
                s = v_part.strip()
        base, bw = bus_token(s)
        return pin_ov, base, bw

    parsed_stmts: List[Dict[str, Any]] = []
    signal_owner: Dict[str, int] = {}
    component_index: Dict[str, int] = {}

    for idx, st in enumerate(stmts):
        mfun = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\s*\((.*)\)$", st["rhs"], re.S)
        if mfun:
            fname = mfun.group(1).upper()
            raw_args = [a.strip() for a in mfun.group(2).split(",") if a.strip()]
        else:
            fname = "BUF"
            raw_args = [st["rhs"].strip()]
        bindings = [split_arg_binding(a) for a in raw_args]
        cid = st["lhs"][0]
        component_index[cid] = idx
        for o in st["lhs"]:
            if o in signal_owner or o in inputs or _logic_token(o)[0] != "sig":
                raise CircuitError(f"درایور تکراری یا نام رزروشده برای «{o}» در DSL منطقی")
            signal_owner[o] = idx
        parsed_stmts.append({
            "fname": fname,
            "bindings": bindings,
            "outs": st["lhs"],
            "at": st["at"],
            "id": cid,
        })

    for name in watch:
        base, _ = bus_token(name)
        if base not in outputs:
            outputs.append(base)

    for rec in parsed_stmts:
        _logic_ports(rec)
    _infer_logic_buses(parsed_stmts, buses)

    def add_bit_tap(token: str) -> None:
        match = _LOGIC_BIT.fullmatch(token)
        if not match or token in signal_owner or token in inputs:
            return
        base, index = match[1], int(match[2])
        canonical = base
        if "." in base:
            component, pin = base.split(".", 1)
            canonical = component + "." + pin.lower()
        if canonical not in buses or index not in buses[canonical]:
            raise CircuitError(f"بیت «{token}» در باس تعریف نشده است")
        rec = {"fname": "BIT", "bindings": [("", base, "")], "outs": [token], "at": None,
               "id": token, "bit": index, "position": buses[canonical].index(index)}
        signal_owner[token] = len(parsed_stmts)
        _logic_ports(rec)
        parsed_stmts.append(rec)

    referenced = [*outputs, *(token for rec in parsed_stmts for _, token in rec["pin_args"])]
    for token in referenced:
        add_bit_tap(token)
    return _LogicNetlist(title, inputs, outputs, buses, parsed_stmts, signal_owner, component_index)


def parse_logic(text: str) -> Schematic:
    program = _compile_logic(text)
    sch = Schematic(title=program.title)
    inputs, outputs, parsed_stmts = program.inputs, program.outputs, program.statements
    bus_widths = {name: str(len(bits)) for name, bits in program.buses.items()}

    def driver_index(token: str) -> Optional[int]:
        return program.source(token)[0]

    for token in outputs:
        driver_index(token)
    dependencies: List[Set[int]] = []
    followers: List[List[int]] = [[] for _ in parsed_stmts]
    for idx, rec in enumerate(parsed_stmts):
        deps = {owner for _, token, _ in rec["bindings"] if (owner := driver_index(token)) is not None}
        dependencies.append(deps)
        for owner in deps:
            followers[owner].append(idx)

    remaining = [len(d) for d in dependencies]
    ready = [i for i, count in enumerate(remaining) if count == 0]
    heapq.heapify(ready)
    pending = set(range(len(parsed_stmts)))
    ranks: Dict[int, int] = {}
    placed: Dict[str, Dict[str, Any]] = {}
    order: List[Dict[str, Any]] = []

    while pending:
        if ready:
            idx = heapq.heappop(ready)
        else:
            # Keep one feedback edge out of the rank calculation to place the loop.
            idx = min(pending, key=lambda i: (
                parsed_stmts[i]["fname"] not in _SEQ_LOGIC_ICS,
                remaining[i], i,
            ))
        pending.remove(idx)
        rec = parsed_stmts[idx]
        rec["rank"] = 1 + max((ranks.get(i, 0) for i in dependencies[idx]), default=0)
        ranks[idx] = rec["rank"]
        order.append(rec)
        placed[rec["id"]] = rec
        for child in followers[idx]:
            if child in pending:
                remaining[child] -= 1
                if remaining[child] == 0:
                    heapq.heappush(ready, child)

    cols: Dict[int, List[Dict[str, Any]]] = {}
    for rec in order:
        cols.setdefault(rec["rank"], []).append(rec)

    X_STEP, Y_STEP = 235.0, 138.0
    column_pitch = max(X_STEP, max((len(rec["id"]) * 5 + 110 for rec in order), default=X_STEP))
    occupied: list[Tuple[float, float, float, float]] = []
    for rec in order:
        pin_count = max(len(rec["input_pins"]), len(rec["output_pins"]))
        rec["half_height"] = max(46, pin_count * 8 + 14)
        if rec["at"]:
            x, y = rec["at"]
            rec["pos"] = x * X_STEP, -y * Y_STEP
            h = rec["half_height"]
            occupied.append((rec["pos"][0] - 82, rec["pos"][1] - h, rec["pos"][0] + 82, rec["pos"][1] + h))
    for rank in sorted(cols):
        auto = [rec for rec in cols[rank] if rec["at"] is None]
        step = max([Y_STEP, *(2 * rec["half_height"] + 34 for rec in auto)])
        x = rank * column_pitch
        for i, rec in enumerate(auto):
            h = rec["half_height"]
            y = (i - (len(auto) - 1) / 2.0) * step
            for ax0, ay0, ax1, ay1 in sorted(occupied, key=lambda b: b[1]):
                if ax0 < x + 82 and ax1 > x - 82 and ay0 < y + h and ay1 > y - h:
                    y = ay1 + h + 26
            rec["pos"] = x, y
            occupied.append((x - 82, y - h, x + 82, y + h))

    sig_pt: Dict[str, Pt] = {}
    sig_owner_idx: Dict[str, int] = {}
    comp_bboxes: List[Tuple[float, float, float, float]] = []
    input_targets: Dict[str, List[Tuple[Pt, int]]] = {name: [] for name in inputs}

    for rec_idx, rec in enumerate(order):
        fn = rec["fname"]
        if fn in GATE_SHAPES:
            c = add_multi(sch, fn, rec["pos"], cid=rec["id"], nin=len(rec["bindings"]))
        elif fn in IC_DEFS:
            c = add_multi(sch, fn, rec["pos"], cid=rec["id"])
        else:
            title = f"BIT {rec['bit']}" if "bit" in rec else fn
            c = add_multi(sch, "IC", rec["pos"], cid=rec["id"], title=title,
                          pins_left=rec["input_pins"], pins_right=rec["output_pins"])

        rec["comp"] = c
        rec["out_pins"] = {name.casefold(): c.pins[name] for name in rec["output_pins"]}
        rec["comp_idx"] = rec_idx
        comp_bboxes.append(c.bbox)
        for target_pin, token in rec["pin_args"]:
            if token in input_targets:
                input_targets[token].append((c.pins[target_pin], rec_idx))
        for signal, pin in zip(rec["outs"], rec["output_pins"]):
            sig_pt[signal] = c.pins[pin]
            sig_owner_idx[signal] = rec_idx

    left_x = min((b[0] - 140.0 for b in comp_bboxes), default=-95.0)
    right_x = max((b[2] + 112.0 for b in comp_bboxes), default=160.0)
    in_y = {name: (min(left_x, -95.0), (i - (len(inputs) - 1) / 2.0) * 68.0)
            for i, name in enumerate(inputs)}
    out_y = {name: (max(right_x, 160.0), (i - (len(outputs) - 1) / 2.0) * 68.0)
             for i, name in enumerate(outputs)}

    all_y0 = min((b[1] for b in comp_bboxes), default=-60.0)
    all_y1 = max((b[3] for b in comp_bboxes), default=60.0)

    def src_info(tok: str) -> Tuple[Optional[Pt], Optional[int], int]:
        k, v = _logic_token(tok)
        if tok in sig_pt:
            owner = sig_owner_idx[tok]
            return sig_pt[tok], owner, order[owner]["rank"]
        if k == "pin":
            rec = placed.get(v[0])
            if rec and "comp" in rec:
                pt = rec["out_pins"].get(v[1].casefold())
                if pt is None:
                    raise CircuitError(f"پین خروجی «{v[1]}» در «{v[0]}» وجود ندارد")
                return pt, rec["comp_idx"], rec["rank"]
        return None, None, 0

    track_idx = 0
    fb_idx = 0
    nets: Dict[tuple, int] = {}

    def net_for(token: str, owner: Optional[int] = None, pt: Optional[Pt] = None) -> int:
        key = (token,) if owner is None else (owner, pt)
        return nets.setdefault(key, len(nets))

    for rec in order:
        c = rec["comp"]
        dst_idx = rec["comp_idx"]
        dst_rank = rec["rank"]
        for tp, a in rec["pin_args"]:
            ep = c.pins[tp]
            k, v = _logic_token(a)
            if k == "const":
                sch.add_wire([(ep[0] - 20.0, ep[1]), ep], net=net_for(a))
                sch.add_label((ep[0] - 27.0, ep[1] + 4.0), str(v), size=10.5, anchor="end", pinned=True)
                continue
            if k == "sig" and v in in_y:
                continue
            sp, src_idx, src_rank = src_info(a)
            if sp is None:
                continue
            is_fb = src_rank >= dst_rank
            ignore = {dst_idx} | ({src_idx} if src_idx is not None else set())
            bw = bus_widths.get(a, "")
            path = _route_logic_wire(sp, ep, comp_bboxes, ignore, is_fb, track_idx, fb_idx, all_y0, all_y1)
            sch.add_wire(
                path,
                sw=3.0 if bw else 2.2,
                color="#334155" if is_fb else INK,
                arrow_mid=is_fb,
                bus_width=bw,
                net=net_for(a, src_idx, sp),
            )
            if is_fb:
                fb_idx += 1
            else:
                track_idx += 1

    for idx_i, (name, p) in enumerate(in_y.items()):
        bw = bus_widths.get(name, "")
        targets = input_targets[name]
        net = net_for(name)
        lbl_txt = f"{name}[{bw}]" if bw else name
        sch.add_label((p[0] - 14.0, p[1] + 4.0), lbl_txt, size=12.0, anchor="end", pinned=True)
        if not targets:
            continue
        hubx = p[0] + 36.0 + (idx_i % 5) * 14.0
        if len(targets) == 1 and abs(targets[0][0][1] - p[1]) < 1.5 and not _seg_hits_any_bbox(p, targets[0][0], comp_bboxes, {targets[0][1]}):
            sch.add_wire([p, targets[0][0]], sw=3.0 if bw else 2.2, bus_width=bw, net=net)
        else:
            sch.add_wire([p, (hubx, p[1])], sw=3.0 if bw else 2.2, bus_width=bw, net=net)
            for t_pt, t_idx in targets:
                sub_path = _route_logic_wire((hubx, p[1]), t_pt, comp_bboxes, {t_idx}, False, track_idx, fb_idx, all_y0, all_y1)
                sch.add_wire(sub_path, sw=3.0 if bw else 2.2, net=net)
                track_idx += 1

    for name, p in out_y.items():
        bw = bus_widths.get(name, "")
        sp, src_idx, _ = src_info(name)
        if sp is None and name in in_y:
            sp, src_idx = in_y[name], None
        elif _logic_token(name)[0] == "const":
            sp = (p[0] - 35.0, p[1])
            sch.add_label((sp[0] - 6, sp[1] + 4), name, size=10.5, anchor="end", pinned=True)
        if sp is not None:
            ignore = {src_idx} if src_idx is not None else set()
            path = _route_logic_wire(sp, p, comp_bboxes, ignore, False, track_idx, fb_idx, all_y0, all_y1)
            sch.add_wire(path, sw=3.0 if bw else 2.2, arrow_end=True, bus_width=bw,
                         net=net_for(name, src_idx, sp))
            track_idx += 1
        lbl_txt = f"{name}[{bw}]" if bw else name
        sch.add_label((p[0] + 14.0, p[1] + 4.0), lbl_txt, size=12.0, anchor="start", pinned=True)

    return sch


# ----------------------------------------------------------------------------
# ۱۵. پارسر ارتقایافتهٔ SPICE Netlist (ادامهٔ خط +، .model، منابع ۴گرهی، ترانس K و زمین بدون برخورد)
# ----------------------------------------------------------------------------
SPICE_TWO: Dict[str, str] = {
    "R": "R", "C": "C", "L": "L", "D": "D", "V": "V", "I": "I", "B": "V",
    "S": "SWITCH", "Z": "DIAC",
}
SPICE_CTRL4: Dict[str, str] = {"E": "VCVS", "G": "VCCS"}
SPICE_CTRL_I: Dict[str, str] = {"H": "CCVS", "F": "CCCS"}
SPICE_MULTI: Dict[str, Tuple[str, Tuple[str, ...]]] = {
    "Q": ("NPN", ("C", "B", "E")),
    "M": ("NMOS", ("D", "G", "S")),
    "J": ("NJFET", ("D", "G", "S")),
    "U": ("OPAMP", ("IN-", "IN+", "OUT")),
}

_PNP_HINTS = re.compile(r"\b(pnp|2n2907|2n3906|bc556|bc557|bc558|bc327|tip32|tip42|s8550)\b", re.I)
_PMOS_HINTS = re.compile(r"\b(pmos|pfet|irf9\d+|bs250|vp\d+|fdp\d*p)\b", re.I)
_PJFET_HINTS = re.compile(r"\b(pjfet|j17[4-7]|2n546[0-2])\b", re.I)


def _draw_spice_control(loc: _Local, kind: str) -> None:
    loc.pin("C+", -24, -10, stub=14, dx=-1)
    loc.pin("C-", -24, 10, stub=14, dx=-1)
    loc.L(-24, -10, -20, -10)
    loc.L(-24, 10, -20, 10)
    loc.T(-20, -15, "+", size=9)
    loc.T(-20, 22, "−", size=9)
    loc.pin("+", 9, -30)
    loc.pin("-", 9, 30)
    if kind == "SWITCH":
        loc.L(9, -30, 9, -9)
        loc.CIRC(9, -7, 2, fill="white")
        loc.L(9, 9, 20, -5)
        loc.CIRC(9, 9, 2, fill="white")
        loc.L(9, 11, 9, 30)
    else:
        loc.P([(9, -15), (22, 0), (9, 15), (-4, 0)], close=True)
        loc.L(9, -30, 9, -15)
        loc.L(9, 15, 9, 30)
        if kind == "VCCS":
            loc.L(9, -7, 9, 7)
            loc.ARROW((9, 7), math.pi / 2, length=5)
        else:
            loc.T(9, -2, "+", size=9)
            loc.T(9, 9, "−", size=9)


def parse_spice(netlist: str, *, model_files: Optional[Dict[str, str]] = None) -> Schematic:
    """Draw a flattened SPICE schematic using the same model input as the simulator."""
    source = load_spice(netlist, model_files, allow_missing_files=True)
    expanded = expand_spice(source)
    sch = Schematic(title=expanded.title, notes=list(source.notes))
    models = expanded.model_types
    pending_couplings: List[Tuple[str, str, str, str]] = []
    current_controls: List[Tuple[str, str, str]] = []
    item_by_u: Dict[str, Dict[str, Any]] = {}

    for row in expanded.records:
        raw_name, *rest = spice_tokens(row.text)
        letter = raw_name[0].upper()
        name = raw_name[2:] if raw_name[1:2] == ":" else raw_name
        cid = name.upper()
        line_no = row.where
        if letter == "K":
            if len(rest) < 3:
                raise CircuitError(f"خط {line_no} SPICE: {name} به دست‌کم دو سلف و ضریب کوپلاژ نیاز دارد")
            inductors = [item[2:].upper() if item.startswith("L:") else item.upper() for item in rest[:-1]]
            if len(set(inductors)) != len(inductors):
                raise CircuitError(f"خط {line_no} SPICE: نام سلف در {name} تکراری است")
            try:
                if not 0 < abs(spice_number(rest[-1])) <= 1:
                    raise ValueError
            except ValueError as exc:
                if not (rest[-1].startswith("{") and rest[-1].endswith("}")):
                    raise CircuitError(f"خط {line_no} SPICE: ضریب کوپلاژ {name} نامعتبر است") from exc
            pending_couplings.extend((line_no, l1, l2, rest[-1]) for l1, l2 in combinations(inductors, 2))
            continue
        if letter not in SPICE_TWO and letter not in SPICE_MULTI and letter not in SPICE_CTRL4 and letter not in SPICE_CTRL_I:
            sch.notes.append(f"خط {line_no} SPICE: قطعهٔ «{name}» پشتیبانی نمی‌شود")
            continue
        if cid in item_by_u:
            raise CircuitError(f"خط {line_no} SPICE: نام قطعهٔ «{name}» تکراری است")

        nodes = rest[:2]
        value = " ".join(rest[2:])
        pnames: Tuple[str, ...] = ()
        if letter in SPICE_CTRL4 or letter == "S":
            if letter in SPICE_CTRL4 and len(rest) > 2 and re.match(
                r"^(?:VALUE|POLY|TABLE|LAPLACE|FREQ)\b", rest[2], re.I
            ):
                kind = SPICE_CTRL4[letter]
                if re.fullmatch(r"POLY\(\d+\)", rest[2], re.I):
                    pairs = 2 * int(rest[2][5:-1])
                    if pairs <= 0 or len(rest) <= 3 + pairs:
                        raise CircuitError(f"خط {line_no} SPICE: پایه‌های کنترلی {name} ناقص است")
                    nodes = rest[:2] + rest[3:3 + pairs]
                    pnames = ("+", "-") + tuple(f"C{i + 1}{sign}" for i in range(pairs // 2) for sign in "+-")
                    value = " ".join((rest[2], *rest[3 + pairs:]))
            else:
                if len(rest) < 5:
                    raise CircuitError(f"خط {line_no} SPICE: {name} به ۴ گره و مقدار یا مدل نیاز دارد")
                kind = SPICE_CTRL4.get(letter, "SWITCH")
                nodes, value = rest[:4], " ".join(rest[4:])
                pnames = ("+", "-", "C+", "C-")
        elif letter in SPICE_CTRL_I:
            if letter == "F" and len(rest) == 3:
                kind = "FUSE"  # Legacy two-terminal fuse syntax.
            else:
                if len(rest) < 4 or not rest[2].upper().startswith("V"):
                    raise CircuitError(f"خط {line_no} SPICE: {name} به نام منبع ولتاژ کنترل و ضریب نیاز دارد")
                kind = SPICE_CTRL_I[letter]
                value = " ".join(rest[3:])
                ref = rest[2][2:] if rest[2].startswith(("V:", "v:")) else rest[2]
                current_controls.append((line_no, cid, ref.upper()))
        elif letter == "B":
            if len(rest) < 3 or not re.match(r"[VI]\s*=", value, re.I):
                raise CircuitError(f"خط {line_no} SPICE: {name} به عبارت V= یا I= نیاز دارد")
            kind = "B" + value[0].upper()
        elif letter in SPICE_MULTI:
            kind, pnames = SPICE_MULTI[letter]
            npins = len(pnames)
            if len(rest) < npins + (0 if letter == "U" else 1):
                raise CircuitError(f"خط {line_no} SPICE: پایه‌ها یا مدل {name} ناقص است")
            nodes = rest[:npins]
            if letter == "M" and len(rest) >= 5 and "=" not in rest[4] and rest[4].lower() != "off":
                if node_key(rest[3]) != node_key(rest[2]):
                    pnames += ("B",)
                    nodes.append(rest[3])
                npins += 1
            if letter == "Q" and len(rest) >= 5 and rest[4].casefold() in models and rest[3].casefold() not in models:
                if node_key(rest[3]) != node_key(rest[2]):
                    pnames += ("SUB",)
                    nodes.append(rest[3])
                npins += 1
            model = rest[npins] if len(rest) > npins else ""
            value = " ".join(rest[npins:])
            model_type = models.get(model.casefold(), "")
            if letter == "Q" and (model_type == "PNP" or _PNP_HINTS.search(model)):
                kind = "PNP"
            elif letter == "M" and (model_type == "PMOS" or _PMOS_HINTS.search(model)):
                kind = "PMOS"
            elif letter == "J" and (model_type == "PJFET" or _PJFET_HINTS.search(model)):
                kind = "PJFET"
        else:
            if len(rest) < (2 if letter in ("V", "I") else 3):
                raise CircuitError(f"خط {line_no} SPICE: گره‌ها یا مقدار {name} ناقص است")
            kind = SPICE_TWO[letter]
            if letter == "V":
                if re.search(r"\b(PULSE|SQUARE)\b", value, re.I):
                    kind = "PULSE"
                elif re.search(r"\b(SIN|AC)\b", value, re.I):
                    kind = "AC"
            elif letter == "D":
                model = rest[2]
                model_type = models.get(model.casefold(), "")
                if re.search(r"^(ZENER|BZX|1N47)", model, re.I) or "ZENER" in model_type:
                    kind = "ZENER"
                elif re.search(r"^LED", model, re.I) or "LED" in model_type:
                    kind = "LED"
                elif re.search(r"^(SCHOTTKY|1N581[789]|BAT\d+)", model, re.I) or "SCHOTTKY" in model_type:
                    kind = "SCHOTTKY"

        item_by_u[cid] = {"kind": kind, "cid": name, "value": value,
                          "nodes": [node_key(n) for n in nodes], "letter": letter, "pins": pnames}

    items = list(item_by_u.values())
    if not items:
        detail = f" ({sch.notes[0]})" if sch.notes else ""
        raise CircuitError("نت‌لیست SPICE قطعهٔ قابل‌رسم ندارد" + detail)

    couplings: Dict[Tuple[str, str], str] = {}
    coil_graph: Dict[str, Set[str]] = {}
    for line_no, l1, l2, value in pending_couplings:
        if any(item_by_u.get(name, {}).get("letter") != "L" for name in (l1, l2)):
            raise CircuitError(f"خط {line_no} SPICE: کوپلاژ باید بین سلف‌های تعریف‌شده باشد")
        pair = tuple(sorted((l1, l2)))
        if pair in couplings:
            raise CircuitError(f"خط {line_no} SPICE: کوپلاژ {l1} و {l2} تکراری است")
        couplings[pair] = value
        coil_graph.setdefault(l1, set()).add(l2)
        coil_graph.setdefault(l2, set()).add(l1)

    groups: Dict[str, List[str]] = {}
    member_to_primary: Dict[str, str] = {}
    for primary in coil_graph:
        if primary in member_to_primary:
            continue
        group = [primary]
        member_to_primary[primary] = primary
        for member in group:
            for neighbor in sorted(coil_graph[member]):
                if neighbor not in member_to_primary:
                    member_to_primary[neighbor] = primary
                    group.append(neighbor)
        groups[primary] = group

    for line_no, _, control in current_controls:
        if item_by_u.get(control, {}).get("letter") != "V":
            raise CircuitError(f"خط {line_no} SPICE: منبع حس جریان {control} تعریف نشده است")

    nets_of: Dict[str, List[int]] = {}
    for idx, it in enumerate(items):
        for nd in set(it["nodes"]):
            nets_of.setdefault(nd, []).append(idx)

    anchors = [n for it in items if it["letter"] in ("V", "I") for n in it["nodes"] if n != "0"]
    rank: Dict[str, int] = {}
    visited_parts: Set[int] = set()
    for seed in (*anchors, *sorted(nets_of)):
        if seed == "0" or seed in rank:
            continue
        rank[seed] = max(rank.values(), default=-2) + 2
        frontier = [seed]
        for node in frontier:
            for index in nets_of[node]:
                if index in visited_parts:
                    continue
                visited_parts.add(index)
                for other in items[index]["nodes"]:
                    if other != "0" and other not in rank:
                        rank[other] = rank[node] + 1
                        frontier.append(other)
    for it in items:
        levels = [rank[nd] for nd in it["nodes"] if nd != "0"]
        ra, rb = (min(levels), max(levels)) if levels else (0, 0)
        it["col"] = (ra + rb) / 2.0
        cid_u = it["cid"].upper()
        it["vert"] = ("0" in it["nodes"]) or (ra == rb) or (cid_u in member_to_primary)

    cols: Dict[float, List[Dict[str, Any]]] = {}
    for it in items:
        if member_to_primary.get(it["cid"].upper(), it["cid"].upper()) != it["cid"].upper():
            continue
        cols.setdefault(it["col"], []).append(it)

    pos: Dict[str, Pt] = {}
    column_x = 0.0
    for col in sorted(cols):
        lst = sorted(cols[col], key=lambda i: (rank.get(i["nodes"][0], 0), i["cid"]))
        max_coils = max(len(groups.get(it["cid"].upper(), ())) for it in lst)
        for r_i, it in enumerate(lst):
            cy = (r_i - (len(lst) - 1) / 2.0) * 156.0
            pos[it["cid"]] = (column_x, cy)
            for i, coil in enumerate(groups.get(it["cid"].upper(), ())[1:], 1):
                pos[item_by_u[coil]["cid"]] = (column_x + i * 120.0, cy)
        column_x += 205.0 + max(0, max_coils - 1) * 120.0

    nets: Dict[str, List[Tuple[Pt, str, str]]] = {}
    comp_by_u: Dict[str, Comp] = {}

    for it in items:
        cx, cy = pos[it["cid"]]
        if it["pins"]:
            pnames = it["pins"]
            if it["letter"] in SPICE_CTRL4 or it["letter"] == "S":
                kind = it["kind"]
                draw = (lambda loc: _draw_spice_control(loc, kind)) if len(pnames) == 4 else make_ic(
                    kind, pins_left=list(pnames[2:]), pins_right=["+", "-"], title=kind,
                )
                c = add_multi(sch, kind, (cx, cy), cid=it["cid"], label=it["cid"],
                              value=it["value"], maker=draw)
            else:
                c = add_multi(sch, it["kind"], (cx, cy), cid=it["cid"], label=it["cid"],
                              value=it["value"], bulk=("B" in pnames and it["letter"] == "M"),
                              substrate=("SUB" in pnames))
            comp_by_u[it["cid"].upper()] = c
            for pname, nd in zip(pnames, it["nodes"]):
                nets.setdefault(nd, []).append((c.pins[pname], it["cid"], pname))
        else:
            p1, p2 = ((cx, cy - 48.0), (cx, cy + 48.0)) if it["vert"] else ((cx - 56.0, cy), (cx + 56.0, cy))
            c = add_two_pin(
                sch,
                it["kind"],
                p1,
                p2,
                cid=it["cid"],
                label=it["cid"],
                value=it["value"],
            )
            comp_by_u[it["cid"].upper()] = c
            nets.setdefault(it["nodes"][0], []).append((p1, it["cid"], "1"))
            if len(it["nodes"]) > 1:
                nets.setdefault(it["nodes"][1], []).append((p2, it["cid"], "2"))

    magnetic = Svg(10, 10)
    for primary, group in groups.items():
        anchors = {name: comp_by_u[name].pins["a"] for name in group}
        for x, y in anchors.values():
            magnetic.circle(x - 10.0, y + 20.0, 2.5, fill=INK, stroke=INK, sw=1)
        links = [(pair, value) for pair, value in couplings.items() if member_to_primary[pair[0]] == primary]
        for (one, other), kval in links:
            (x1, y), (x2, _) = sorted((anchors[one], anchors[other]))
            # Span only the two coils whose mutual coefficient is specified.
            span = (x2 - x1) / 120.0
            track_y = y - 16.0 - 20.0 * span
            magnetic.path(f"M {x1 + 8} {y + 6} V {track_y} H {x2 - 8} V {y + 6}",
                          stroke="#1e3a8a", dash="4 3", sw=1.2)
            sch.add_label(((x1 + x2) / 2.0, track_y - 4.0), f"k = {kval}",
                          size=10.5, fill="#1e3a8a", pinned=True)
    sch.extra_svg.extend(magnetic.body)
    for _, dependent, control in current_controls:
        c, sense = comp_by_u[dependent], comp_by_u[control]
        x, y = pos[c.cid]
        sense_x, sense_y = pos[sense.cid]
        sign = 1 if x >= sense_x else -1
        a = (sense.bbox[2] + 3 if sign > 0 else sense.bbox[0] - 3, sense_y)
        b = (c.bbox[0] - 3 if sign > 0 else c.bbox[2] + 3, y)
        if a == b:
            continue
        bodies = [comp.bbox for comp in sch.comps if comp is not sense and comp is not c]
        route = orthogonal_route(a, b, bodies, clearance=4.0)
        if route:
            sch.add_wire(route, no_junction=True, dashed=True, arrow_end=True, sw=1.35, color="#1e3a8a")
        sch.add_label((x, c.bbox[3] + 30.0), f"I({sense.cid}) → {c.cid}",
                      size=10.5, fill="#1e3a8a", pinned=True)

    for it in items:
        if it["letter"] not in {"B", "E", "G"} or len(it["nodes"]) > 2:
            continue
        component = comp_by_u[it["cid"].upper()]
        cx, cy = pos[component.cid]
        known_nets = set()
        for ref in re.finditer(r"\bv\(\s*([^()\s,]+)(?:\s*,\s*([^()\s,]+))?\s*\)", it["value"], re.I):
            known_nets.update(node_key(node) for node in ref.groups() if node)
        for name in sorted(known_nets - {"0"}):
            pins = [p for p, device, _ in nets.get(name, ()) if device != component.cid]
            if not pins:
                continue
            a = min(pins, key=lambda p: math.dist(p, (cx, cy)))
            x = component.bbox[0] - 4 if a[0] <= cx else component.bbox[2] + 4
            b = x, cy
            bodies = [c.bbox for c in sch.comps if c is not component]
            route = orthogonal_route(a, b, bodies, clearance=0.0)
            if route:
                sch.add_wire(route, no_junction=True, dashed=True, arrow_end=True, sw=1.35, color="#1e3a8a")

    segs: List[Tuple[Pt, Pt, str]] = []
    net_ids = {name: idx for idx, name in enumerate(sorted(nets))}
    obstacles = [c.bbox for c in sch.comps]

    def _d_ps(p: Pt, a: Pt, b: Pt) -> float:
        vx, vy = b[0] - a[0], b[1] - a[1]
        L = vx * vx + vy * vy
        t = 0.0 if L < 1e-9 else clamp(((p[0] - a[0]) * vx + (p[1] - a[1]) * vy) / L, 0.0, 1.0)
        return math.hypot(p[0] - (a[0] + vx * t), p[1] - (a[1] + vy * t))

    def _hits(a: Pt, b: Pt, node: str) -> bool:
        ax, ay = a
        bx, by = b
        x0, x1 = sorted((ax, bx))
        y0, y1 = sorted((ay, by))
        samples = [(ax + (bx - ax) * t, ay + (by - ay) * t) for t in (0.2, 0.4, 0.6, 0.8)]
        for rect in obstacles:
            if not any(inside(p, rect) for p in (a, b)) and crosses_rect(a, b, rect):
                return True
            if any(inside(p, rect) for p in (a, b)) and any(inside(p, rect) for p in samples):
                return True
        for p, q, net in segs:
            if (net != node and min(p[0], q[0]) - 6 < x1 and x0 < max(p[0], q[0]) + 6
                    and min(p[1], q[1]) - 6 < y1 and y0 < max(p[1], q[1]) + 6):
                if any(_d_ps(point, p, q) < 6.0 for point in samples):
                    return True
        return False

    def _route(a: Pt, b: Pt, node: str) -> List[Pt]:
        candidates = [[a, (b[0], a[1]), b], [a, (a[0], b[1]), b]]
        for offset in (38, -38, 68, -68, 105, -105):
            x = a[0] + offset
            y = a[1] + offset
            candidates.extend([[a, (x, a[1]), (x, b[1]), b], [a, (a[0], y), (b[0], y), b]])
        best, best_key = None, None
        seen = set()
        for candidate in candidates:
            path = tuple(p for i, p in enumerate(candidate) if i == 0 or p != candidate[i - 1])
            if path in seen:
                continue
            seen.add(path)
            segments = list(zip(path, path[1:]))
            crosses = sum(_hits(p, q, node) for p, q in segments)
            length = sum(abs(p[0] - q[0]) + abs(p[1] - q[1]) for p, q in segments)
            key = (crosses, length, len(path))
            if best_key is None or key < best_key:
                best, best_key = list(path), key
                if not crosses and (len(path) <= 3 or length == abs(b[0] - a[0]) + abs(b[1] - a[1])):
                    break
        if best_key is not None and best_key[0]:
            other = [rect for rect in obstacles if not any(inside(p, rect) for p in (a, b))]
            detour = orthogonal_route(a, b, other, clearance=0.0)
            if detour:
                return detour
        return best or [a, b]

    def _emit(path: List[Pt], node: str) -> None:
        sch.add_wire(path, net=net_ids[node])
        segs.extend((a, b, node) for a, b in zip(path, path[1:]) if a != b)

    def _ground_spot_free(q: Pt) -> bool:
        gx, gy = q
        for c in sch.comps:
            x0, y0, x1, y1 = c.bbox
            if x0 - 6.0 < gx + 15.0 and gx - 15.0 < x1 + 6.0 and y0 - 6.0 < gy + 24.0 and gy - 4.0 < y1 + 6.0:
                return False
        for a, b, nd in segs:
            if nd == "0":
                continue
            if _d_ps((gx, gy + 12.0), a, b) < 14.0:
                return False
        return True

    max_comp_y = max((c.bbox[3] for c in sch.comps), default=80.0)

    for node in sorted(nets):
        pts = nets[node]
        if not pts:
            continue
        if len(pts) == 2:
            _emit(_route(pts[0][0], pts[1][0], node), node)
            hub = max((pts[0][0], pts[1][0]), key=lambda q: q[1])
        elif len(pts) > 2:
            hx = sorted(p[0] for p, _, _ in pts)[len(pts) // 2]
            hy = sorted(p[1] for p, _, _ in pts)[len(pts) // 2]
            ys = (hy, hy - 26, hy + 26, hy - 58, hy + 58, max_comp_y + 36)
            hub = next((p for p in ((hx, y) for y in ys) if not any(inside(p, rect) for rect in obstacles)),
                       (hx, max_comp_y + 36))
            for p, _, _ in pts:
                if abs(p[0] - hub[0]) < 1.0 and abs(p[1] - hub[1]) < 1.0:
                    continue
                _emit(_route(p, hub, node), node)
        else:
            hub = pts[0][0]

        if node == "0":
            anchor_g = max((p for p, _, _ in pts), key=lambda q: q[1])
            gp: Optional[Pt] = None
            for dx, dy in ((0.0, 28.0), (0.0, 48.0), (-42.0, 28.0), (42.0, 28.0), (0.0, 70.0)):
                cand_g = (anchor_g[0] + dx, anchor_g[1] + dy)
                if _ground_spot_free(cand_g):
                    gp = cand_g
                    break
            if gp is None:
                gp = (anchor_g[0], max(anchor_g[1] + 28.0, max_comp_y + 24.0))
            _emit(_route(anchor_g, gp, node), node)
            sch.grounds.append(gp)

    return sch


# ----------------------------------------------------------------------------
# ۱۶. پارسر ارتقایافتهٔ نردبان کنترل صنعتی NEMA/IEC (parse_ladder)
# ----------------------------------------------------------------------------
_PLC_INSTRUCTIONS = {"TON", "TOF", "TP", "CTU", "CTD", "SET", "RESET"}


@dataclass
class _LadderProgram:
    title: str
    rail_left: str
    rail_right: str
    rungs: List[Tuple[List[List[List[Tuple[str, str]]]], str]]


def _compile_ladder(code: str) -> _LadderProgram:
    title = ""
    rungs: List[Tuple[List[List[List[Tuple[str, str]]]], str]] = []

    alias_map: Dict[str, str] = {
        "NO": "CONTACT_NO", "NC": "CONTACT_NC", "START": "PB_NO",
        "STOP": "PB_NC", "OL": "OL_HEATER", "TD": "TD_NO",
        "M": "COIL", "CR": "COIL", "LAMP": "LAMP", "PL": "LAMP",
        "RST": "RESET", "OTL": "SET", "OTU": "RESET",
    }

    rail_names = {"L1", "L2", "L3", "N", "PE", "24V", "0V"}
    rail_left = rail_right = None

    def parse_parallel_slot(slot: str, line_no: int) -> List[List[Tuple[str, str]]]:
        if slot.startswith("[") and slot.endswith("]"):
            slot = slot[1:-1].strip()
        branches = []
        for alt in _split_top_level(slot, "//"):
            if alt.startswith("(") and alt.endswith(")"):
                alt = alt[1:-1].strip()
            chain = []
            for part in _split_top_level(alt, "--"):
                for tok in _split_top_level(part, "+"):
                    m = re.fullmatch(r"([A-Za-z0-9_]+)\s*(?:\((.*)\))?", tok)
                    if not m:
                        raise CircuitError(f"خط {line_no} ladder: نماد «{tok}» نامعتبر است")
                    key = m[1].upper()
                    name = alias_map.get(key, key)
                    if name not in TWO_PIN and name not in _PLC_INSTRUCTIONS:
                        raise CircuitError(f"خط {line_no} ladder: نماد «{key}» پشتیبانی نمی‌شود")
                    chain.append((name, (m[2] or m[1]).strip()))
            if chain:
                branches.append(chain)
        if not branches:
            raise CircuitError(f"خط {line_no} ladder: شاخه خالی است")
        return branches

    for line_no, raw in enumerate((code or "").splitlines(), 1):
        s = raw.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue
        m_t = re.match(r"^title\s*[:=]\s*(.+)$", s, re.I)
        if m_t:
            title = m_t.group(1).strip()
            continue

        note = ""
        if ";" in s:
            s, note = s.split(";", 1)
            s, note = s.strip(), note.strip()
        if not s:
            continue

        m_b = re.match(r"^BRANCH\s*(?:\(([^)]*)\))?\s*[:=]\s*(.+)$", s, re.I)
        if m_b:
            if not rungs:
                raise CircuitError(f"خط {line_no} ladder: BRANCH باید پس از یک پلهٔ اصلی بیاید")
            target_lbl = (m_b.group(1) or "").strip()
            branch_chains = parse_parallel_slot(m_b.group(2), line_no)
            prev_slots = rungs[-1][0]
            idx = None
            if target_lbl:
                for si, slot in enumerate(prev_slots):
                    if any(lbl == target_lbl for ch in slot for _, lbl in ch):
                        idx = si
                        break
                if idx is None:
                    raise CircuitError(f"خط {line_no} ladder: کنتاکت «{target_lbl}» در پلهٔ قبلی یافت نشد")
            if idx is None:
                for si, slot in enumerate(prev_slots):
                    if any(k in ("PB_NO", "START", "PUSH") for ch in slot for k, _ in ch):
                        idx = si
                        break
            if idx is None:
                idx = min(1, len(prev_slots) - 1)
            prev_slots[idx].extend(branch_chains)
            continue

        raw_slots = _split_top_level(s, "--")
        if raw_slots and raw_slots[0].upper() in rail_names:
            base = raw_slots.pop(0).upper()
            if rail_left and rail_left != base:
                raise CircuitError(f"خط {line_no} ladder: برچسب ریل چپ در پله‌ها سازگار نیست")
            rail_left = base
        if raw_slots and raw_slots[-1].upper() in rail_names:
            base = raw_slots.pop().upper()
            if rail_right and rail_right != base:
                raise CircuitError(f"خط {line_no} ladder: برچسب ریل راست در پله‌ها سازگار نیست")
            rail_right = base
        if not raw_slots:
            raise CircuitError(f"خط {line_no} ladder: پله بدون المان است")
        rungs.append(([parse_parallel_slot(slot, line_no) for slot in raw_slots], note))

    if not rungs:
        raise CircuitError("مدار نردبانی کنترل صنعتی خالی است")

    return _LadderProgram(title, rail_left or "L1", rail_right or "L2", rungs)


def parse_ladder(code: str) -> Schematic:
    program = _compile_ladder(code)
    sch = Schematic(title=program.title)
    rungs = program.rungs
    max_units = max(
        sum(max(len(ch) for ch in slot) for slot in slots)
        for slots, _ in rungs
    )
    unit_w = 132.0
    x_l1 = 0.0
    x_l2 = max(400.0, (max_units + 0.4) * unit_w)
    branch_gap = 56.0
    heights = [104.0 + branch_gap * (max(len(slot) for slot in slots) - 1) for slots, _ in rungs]

    ys: List[float] = []
    y_cur = 0.0
    for hgt in heights:
        ys.append(y_cur)
        y_cur += hgt

    y_top = -38.0
    y_bot = ys[-1] + branch_gap * (max(len(slot) for slot in rungs[-1][0]) - 1) + 42.0

    sch.add_wire([(x_l1, y_top), (x_l1, y_bot)], sw=2.6)
    sch.add_wire([(x_l2, y_top), (x_l2, y_bot)], sw=2.6)
    sch.add_label((x_l1, y_top - 14.0), program.rail_left, size=13.5, pinned=True)
    sch.add_label((x_l2, y_top - 14.0), program.rail_right, size=13.5, pinned=True)

    for r_idx, (slots, note) in enumerate(rungs):
        yr = ys[r_idx]
        sch.add_label((x_l1 - 22.0, yr + 4.0), str(r_idx + 1), size=11.0, anchor="end", fill="#64748b", pinned=True)
        if note:
            sch.add_label((x_l2 + 16.0, yr + 4.0), note, size=11.0, anchor="start", fill="#475569", pinned=True)

        slot_weights = [max(len(ch) for ch in slot) for slot in slots]
        total_w = float(sum(slot_weights))
        x_cursor = x_l1

        for slot, sw_u in zip(slots, slot_weights):
            seg_w = (x_l2 - x_l1) * (sw_u / total_w)
            x1 = x_cursor
            x2 = x_cursor + seg_w
            x_cursor = x2

            def draw_chain(chain: List[Tuple[str, str]], y_line: float) -> None:
                c_step = (x2 - x1) / max(len(chain), 1)
                for ci, (kind, lbl) in enumerate(chain):
                    start, end = x1 + ci * c_step, x1 + (ci + 1) * c_step
                    if kind in _PLC_INSTRUCTIONS:
                        label = f"{kind}({lbl})"
                        width = min(c_step - 14, max(52.0, _estimate_label_size(label, 10.5)[0] + 14))
                        mid = (start + end) / 2
                        sch.blocks.append(BlockBox("", mid - width / 2, y_line - 13, width, 26, label,
                                                   font_size=10.5, rx=2))
                        sch.add_wire([(start, y_line), (mid - width / 2, y_line)])
                        sch.add_wire([(mid + width / 2, y_line), (end, y_line)])
                    else:
                        add_two_pin(sch, kind, (start, y_line), (end, y_line), label=lbl)

            draw_chain(slot[0], yr)
            if len(slot) > 1:
                for pt_j in ((x1, yr), (x2, yr)):
                    if pt_j not in sch.dots:
                        sch.dots.append(pt_j)
                for b_i, br_chain in enumerate(slot[1:], start=1):
                    yb = yr + branch_gap * b_i
                    sch.add_wire([(x1, yr), (x1, yb)])
                    draw_chain(br_chain, yb)
                    sch.add_wire([(x2, yb), (x2, yr)])

    return sch


# ============================================================================
# بخش ۵ از ۵: موتورهای Phasor، سیم‌کشی کانال‌محور چندستونه (Wiring)،
# SVG امن، کامپایلر فارسی‌سازگار XeLaTeX/TikZ با fallback داخلی، Composite،
# SchemDraw ایمن، دیسپچر هوشمند، کلاس CircuitEngine و تست‌های جامع
# ============================================================================


# ----------------------------------------------------------------------------
# ۱۷. موتور دیاگرام فازوری (ورودی متنی ساده + JSON منعطف + چندپنلی + کمان زاویه)
# ----------------------------------------------------------------------------
def _paint(color: Any, default: str) -> str:
    value = str(color or "").strip()
    if re.fullmatch(r"#[\da-fA-F]{3}(?:[\da-fA-F]{3})?|[A-Za-z]+", value):
        return value
    return default


_PHASOR_PALETTE: List[str] = [
    "#0072b2",
    "#d55e00",
    "#009e73",
    "#cc79a7",
    "#e69f00",
    "#0f172a",
]


def _parse_phasor_text(raw: str) -> Tuple[str, List[Dict[str, Any]]]:
    """پارسر سینتکس متنی انعطاف‌پذیر برای دیاگرام فازوری."""
    title = ""
    panels: List[Dict[str, Any]] = []
    cur_panel: Optional[Dict[str, Any]] = None

    def ensure_panel() -> Dict[str, Any]:
        nonlocal cur_panel
        if cur_panel is None:
            cur_panel = {"caption": "", "vectors": [], "angles": []}
            panels.append(cur_panel)
        return cur_panel

    for line_no, ln in enumerate(raw.splitlines(), 1):
        s = ln.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue

        m_t = re.match(r"^title\s*[:=]\s*(.+)$", s, re.I)
        if m_t:
            title = m_t.group(1).strip()
            continue

        m_p = re.match(r"^panel\s*[:=]\s*(.*)$", s, re.I)
        if m_p:
            cur_panel = {"caption": m_p.group(1).strip(), "vectors": [], "angles": []}
            panels.append(cur_panel)
            continue

        m_ang = re.match(
            rf"^angle\s*[:=]\s*({_NUMBER})\s*(?:->|to|:)\s*({_NUMBER})"
            r"(?:\s*[:=]\s*([^\[]+))?(?:\s*\[([^\]]*)\])?$",
            s,
            re.I,
        )
        if m_ang:
            p = ensure_panel()
            a_opts = m_ang.group(4) or ""
            m_rad = re.search(rf"\br(?:adius)?\s*=\s*({_NUMBER})", a_opts, re.I)
            p["angles"].append({
                "from": float(m_ang.group(1)),
                "to": float(m_ang.group(2)),
                "label": (m_ang.group(3) or "θ").strip(),
                "radius": float(m_rad.group(1)) if m_rad else 36.0,
            })
            continue

        m_vec = re.match(
            rf"^(.+?)\s*=\s*({_NUMBER})\s*(?:@|\\angle|∠)\s*({_NUMBER})\s*(?:°|deg)?(?:\s*\[([^\]]*)\])?$",
            s,
            re.I,
        )
        if m_vec:
            p = ensure_panel()
            v_opts = m_vec.group(4) or ""
            color = None
            m_col = re.search(r"\bcolor\s*=\s*([#A-Za-z0-9_]+)", v_opts, re.I)
            if m_col:
                c_raw = m_col.group(1).strip().lower()
                color = _STROKE_COLORS.get(c_raw, c_raw if c_raw.startswith("#") else None)
            else:
                for tok in _split_top_level(v_opts):
                    tl = tok.strip().lower()
                    if tl in _STROKE_COLORS:
                        color = _STROKE_COLORS[tl]
                        break
            fr = [0.0, 0.0]
            m_fr = re.search(rf"\bfrom\s*=\s*\(\s*({_NUMBER})\s*,\s*({_NUMBER})\s*\)", v_opts, re.I)
            if m_fr:
                fr = [float(m_fr.group(1)), float(m_fr.group(2))]
            dashed = "dashed" in v_opts.lower()
            p["vectors"].append({
                "label": m_vec.group(1).strip(),
                "mag": float(m_vec.group(2)),
                "deg": float(m_vec.group(3)),
                "from": fr,
                "color": color,
                "dashed": dashed,
            })
            continue
        raise CircuitError(f"خط {line_no} phasor نامعتبر است: {s}")

    return title, panels


def build_phasor_svg(code: str, width: int = 760, height: int = 380) -> str:
    """رندرر دیاگرام فازوری با پشتیبانی از JSON منعطف، DSL متنی، چندپنلی و فونت فارسی."""
    raw = (code or "").strip()
    if raw.startswith("{"):
        spec = _loads_tolerant_json(raw)
        panels = _records(spec, "panels") or [spec]
        title = str(spec.get("title", ""))
    else:
        title, panels = _parse_phasor_text(raw)

    panel_vectors = [_records(panel, "vectors") for panel in panels]
    panel_angles = [_records(panel, "angles") for panel in panels]
    if not any(panel_vectors):
        raise CircuitError("هیچ بردار فازوری در بلوک phasor تعریف نشده است")

    n_p = len(panels)
    captions = [_estimate_label_size(str(p.get("caption", "")), 12) for p in panels]
    title_w, title_h = _estimate_label_size(title, 15)
    arc_pads = [max((_number(a.get("radius", 36), "شعاع کمان", positive=True) + 18
                     + max(_estimate_label_size(str(a.get("label", "θ")), 11.5)) / 2
                     for a in angles), default=0.0) for angles in panel_angles]
    top_off = max(38.0, title_h + 12) if title else 18.0
    bottom_offsets = [max(44.0, h + 14) for _, h in captions]
    pw = max(290.0, _number(width, "عرض phasor", positive=True) / n_p,
             (title_w + 24) / n_p, max(w for w, _ in captions) + 32,
             2.0 * max(arc_pads) + 80.0,
             max(_estimate_label_size(str(v.get("label", "")), 12)[0]
                 for vectors in panel_vectors for v in vectors) + 24)
    W = pw * n_p
    H = max(_number(height, "ارتفاع phasor", positive=True) + (max(30.0, title_h) if title else 0.0),
            top_off + max(b + 2.0 * max(20.0, p) for b, p in zip(bottom_offsets, arc_pads)) + 48.0)
    svg = Svg(W, H)

    if title:
        svg.text(W / 2.0, max(26.0, title_h / 2 + 5), title, size=15.0, fill=INK)

    for idx, (pspec, vecs) in enumerate(zip(panels, panel_vectors)):
        ox_panel = idx * pw
        pts: List[Pt] = [(0.0, 0.0)]
        resolved: List[Tuple[Pt, Pt, str, str, bool]] = []

        for vi, v in enumerate(vecs):
            mag = _number(v.get("mag", 1.0), "اندازهٔ بردار")
            if mag < 0:
                raise CircuitError("اندازهٔ بردار فازوری نمی‌تواند منفی باشد")
            ang = math.radians(_number(v.get("deg", 0.0), "زاویهٔ بردار") % 360)
            x0, y0 = _numeric_pair(v.get("from", [0.0, 0.0]), "مبدأ بردار")
            x1, y1 = x0 + mag * math.cos(ang), y0 + mag * math.sin(ang)
            if not all(map(math.isfinite, (x1, y1))):
                raise CircuitError("مختصات انتهای بردار فازوری بیش از محدودهٔ عددی است")
            pts.extend([(x0, y0), (x1, y1)])
            c_in = v.get("color")
            if c_in and str(c_in).lower() in _STROKE_COLORS:
                col = _STROKE_COLORS[str(c_in).lower()]
            else:
                col = _paint(c_in, _PHASOR_PALETTE[vi % len(_PHASOR_PALETTE)])
            resolved.append(((x0, y0), (x1, y1), str(v.get("label", "")), col, bool(v.get("dashed", False))))

        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        span_x = max(max(xs) - min(xs), 1e-3)
        span_y = max(max(ys) - min(ys), 1e-3)
        pad_x = max(68.0, arc_pads[idx])
        pad_y = max(20.0, arc_pads[idx])
        bot_off = bottom_offsets[idx]
        scale = min((pw - 2.0 * pad_x) / span_x, (H - top_off - bot_off - 2.0 * pad_y) / span_y)
        if scale <= 0 or not math.isfinite(scale):
            raise CircuitError("دامنهٔ بردارهای فازوری بیش از محدودهٔ قابل‌رسم است")
        cx = ox_panel + pw / 2.0 - (min(xs) / 2.0 + max(xs) / 2.0) * scale
        cy = top_off + (H - top_off - bot_off) / 2.0 + (min(ys) / 2.0 + max(ys) / 2.0) * scale

        def to_px(pt: Pt) -> Pt:
            return (cx + pt[0] * scale, cy - pt[1] * scale)

        svg.line(ox_panel + 20.0, cy, ox_panel + pw - 20.0, cy, stroke="#e2e8f0", sw=1.0, dash="4,3")
        svg.line(cx, top_off + 10.0, cx, H - bot_off, stroke="#e2e8f0", sw=1.0, dash="4,3")
        if idx > 0:
            svg.line(ox_panel, top_off + 8.0, ox_panel, H - 14.0, stroke="#cbd5e1", sw=1.0, dash="4,4")

        for a_spec in panel_angles[idx]:
            start = _number(a_spec.get("from", 0.0), "آغاز کمان")
            finish = _number(a_spec.get("to", 30.0), "پایان کمان")
            delta = finish - start
            if not math.isfinite(delta) or abs(delta) > 360.0:
                raise CircuitError("کمان فازوری باید حداکثر یک دور کامل باشد")
            a1 = math.radians(start % 360)
            a2 = a1 + math.radians(delta)
            r_arc = _number(a_spec.get("radius", 36.0), "شعاع کمان", positive=True)
            p_a1 = (cx + r_arc * math.cos(a1), cy - r_arc * math.sin(a1))
            p_a2 = (cx + r_arc * math.cos(a2), cy - r_arc * math.sin(a2))
            diff = a2 - a1
            large = 1 if abs(diff) > math.pi else 0
            sweep = 0 if diff > 0 else 1
            if abs(delta) == 360:
                svg.circle(cx, cy, r_arc, stroke="#64748b", sw=1.5)
            elif delta:
                svg.arc(p_a1[0], p_a1[1], p_a2[0], p_a2[1], r_arc, sweep=sweep,
                        large=large, stroke="#64748b", sw=1.5)
            amid = (a1 + a2) / 2.0
            svg.body.append(
                label_to_svg_text(
                    str(a_spec.get("label", "θ")),
                    cx + (r_arc + 15.0) * math.cos(amid),
                    cy - (r_arc + 15.0) * math.sin(amid) + 4.0,
                    size=11.5,
                    fill="#334155",
                    halo=2.0,
                )
            )

        lbl_items: List[LabelItem] = []
        for p0, p1, lbl, col, dashed in resolved:
            sp0, sp1 = to_px(p0), to_px(p1)
            length = math.dist(sp0, sp1)
            ang = math.atan2(sp1[1] - sp0[1], sp1[0] - sp0[0])
            if length < 1:
                svg.circle(*sp1, 2.1, fill=col, stroke=col, sw=0.8)
            else:
                svg.line(sp0[0], sp0[1], sp1[0], sp1[1], stroke=col, sw=2.5, dash="5,4" if dashed else None)
                svg.arrow(sp1[0], sp1[1], ang, length=min(8.5, length), color=col)
            if lbl:
                lx = sp1[0] + 16.0 * math.cos(ang)
                ly = sp1[1] + 16.0 * math.sin(ang) + 4.0
                anc = "start" if math.cos(ang) > 0.35 else ("end" if math.cos(ang) < -0.35 else "middle")
                lbl_items.append(LabelItem(pt=(lx, ly), text=lbl, size=12.0, anchor=anc, fill=col, halo=2.5))

        for it in _resolve_label_collisions(lbl_items):
            label_w, label_h = _estimate_label_size(it.text, it.size)
            left = label_w if it.anchor == "end" else (0 if it.anchor == "start" else label_w / 2)
            right = label_w - left
            lx = clamp(it.pt[0], ox_panel + 8 + left, ox_panel + pw - 8 - right)
            ly = clamp(it.pt[1], top_off + label_h / 2, H - bot_off - label_h / 2)
            svg.body.append(label_to_svg_text(it.text, lx, ly, size=it.size, anchor=it.anchor,
                                              fill=it.fill, halo=it.halo))

        cap = str(pspec.get("caption", ""))
        if cap:
            svg.text(ox_panel + pw / 2.0, H - max(14.0, captions[idx][1] / 2 + 2),
                     cap, size=12.0, fill="#334155")

    return svg.finish()


# ----------------------------------------------------------------------------
# ۱۸. موتور سیم‌کشی کانال‌محور تک‌ستونه و دوستونه (Wiring Harness)
# ----------------------------------------------------------------------------
def _parse_wiring_text(raw: str) -> Dict[str, Any]:
    """پارسر سینتکس متنی ساده برای سیم‌کشی کانال‌محور (پشتیبانی از ۱ یا ۲ ستون)."""
    spec: Dict[str, Any] = {"title": "", "blocks": [], "connections": []}
    for line_no, ln in enumerate(raw.splitlines(), 1):
        s = ln.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue
        m_t = re.match(r"^title\s*[:=]\s*(.+)$", s, re.I)
        if m_t:
            spec["title"] = m_t.group(1).strip()
            continue
        m_b = re.match(
            r"^block\s+([A-Za-z0-9_-]+)(?:\s+(left|right))?(?:\s+\"([^\"]*)\")?\s*[:=]\s*(.+)$",
            s,
            re.I,
        )
        if m_b:
            cid = m_b.group(1).strip()
            side = (m_b.group(2) or "right").lower()
            btitle = (m_b.group(3) or cid).strip()
            pins = [p.strip() for p in m_b.group(4).split(",") if p.strip()]
            spec["blocks"].append({"id": cid, "side": side, "title": btitle, "pins": pins})
            continue
        m_w = re.match(
            r"^(?:wire|conn|connect)?\s*([A-Za-z0-9_.\-]+)\s*(?:->|--)\s*([A-Za-z0-9_.\-]+)"
            r"(?:\s*[:=]\s*([^\[]+))?(?:\s*\[([^\]]*)\])?$",
            s,
            re.I,
        )
        if m_w:
            w_opts = m_w.group(4) or ""
            col = None
            m_col = re.search(r"\bcolor\s*=\s*([#A-Za-z0-9_]+)", w_opts, re.I)
            if m_col:
                c_raw = m_col.group(1).strip().lower()
                col = _STROKE_COLORS.get(c_raw, c_raw if c_raw.startswith("#") else None)
            spec["connections"].append({
                "from": m_w.group(1).strip(),
                "to": m_w.group(2).strip(),
                "label": (m_w.group(3) or "").strip(),
                "color": col,
            })
            continue
        raise CircuitError(f"خط {line_no} wiring نامعتبر است: {s}")
    return spec


def build_wiring_svg(code: str, width: int = 780) -> str:
    """رندرر سیم‌کشی ترمینال-به-ترمینال کانال‌محور (تک‌ستونه و دوستونه)."""
    raw = (code or "").strip()
    spec = _loads_tolerant_json(raw) if raw.startswith("{") else _parse_wiring_text(raw)
    blocks = _records(spec, "blocks")
    conns = _records(spec, "connections")
    if not blocks:
        raise CircuitError("بلوک wiring حداقل به یک بلوک ترمینال نیاز دارد")

    known: Set[str] = set()
    left_blocks, right_blocks = [], []
    for block in blocks:
        bid = str(block.get("id", ""))
        if not bid or bid in known:
            raise CircuitError(f"شناسهٔ بلوک wiring خالی یا تکراری است: «{bid}»")
        known.add(bid)
        raw_pins = block.get("pins")
        if not isinstance(raw_pins, list) or any(not isinstance(pin, (str, int)) for pin in raw_pins):
            raise CircuitError(f"ترمینال‌های «{bid}» باید یک آرایه باشند")
        names = [str(pin) for pin in raw_pins]
        if not names or "" in names or len(names) != len(set(names)):
            raise CircuitError(f"ترمینال‌های «{bid}» خالی یا تکراری‌اند")
        side = str(block.get("side", block.get("col", "right"))).casefold()
        if side in ("left", "l", "0"):
            left_blocks.append(block)
        elif side in ("right", "r", "1"):
            right_blocks.append(block)
        else:
            raise CircuitError(f"ستون «{side}» برای بلوک «{bid}» معتبر نیست")

    title = str(spec.get("title", ""))
    pin_pitch = 24.0
    block_gap = 28.0
    box_w = max(188.0, max(_estimate_label_size(str(b.get("title") or b["id"]), 11)[0]
                            for b in blocks) + 20)
    n_tracks = max(len(conns), 1)
    track_gap = 16.0
    channel_w = max(90.0, n_tracks * track_gap + 56.0)

    two_col = bool(left_blocks and right_blocks)

    y_start = 56.0 if title else 24.0
    pin_pos: Dict[str, Pt] = {}
    boxes_geom: List[Tuple[float, float, float, float, str, str, List[Tuple[str, float]]]] = []

    if two_col:
        x_left = 34.0
        x_chan_start = x_left + box_w + 26.0
        x_right = x_chan_start + channel_w + 18.0
        W = max(_number(width, "عرض wiring", positive=True), x_right + box_w + 38.0)

        yl = y_start
        for b in left_blocks:
            pins = [str(p) for p in (b.get("pins") or [])]
            bh = max(52.0, len(pins) * pin_pitch + 30.0)
            pys: List[Tuple[str, float]] = []
            for pi, pn in enumerate(pins):
                py = yl + 28.0 + pi * pin_pitch
                key = f"{b['id']}.{pn}"
                pin_pos[key] = (x_left + box_w, py)
                pys.append((pn, py))
            boxes_geom.append((x_left, yl, box_w, bh, str(b.get("title") or b["id"]), "left", pys))
            yl += bh + block_gap

        yr = y_start
        for b in right_blocks:
            pins = [str(p) for p in (b.get("pins") or [])]
            bh = max(52.0, len(pins) * pin_pitch + 30.0)
            pys = []
            for pi, pn in enumerate(pins):
                py = yr + 28.0 + pi * pin_pitch
                key = f"{b['id']}.{pn}"
                pin_pos[key] = (x_right, py)
                pys.append((pn, py))
            boxes_geom.append((x_right, yr, box_w, bh, str(b.get("title") or b["id"]), "right", pys))
            yr += bh + block_gap

        H = max(yl, yr) + 20.0
    else:
        x_box = channel_w + 48.0
        W = max(_number(width, "عرض wiring", positive=True), x_box + box_w + 56.0)
        y_cur = y_start
        for b in blocks:
            pins = [str(p) for p in (b.get("pins") or [])]
            bh = max(52.0, len(pins) * pin_pitch + 30.0)
            pys = []
            for pi, pn in enumerate(pins):
                py = y_cur + 28.0 + pi * pin_pitch
                key = f"{b['id']}.{pn}"
                pin_pos[key] = (x_box, py)
                pys.append((pn, py))
            boxes_geom.append((x_box, y_cur, box_w, bh, str(b.get("title") or b["id"]), "right", pys))
            y_cur += bh + block_gap
        H = y_cur + 20.0
        x_chan_start = x_box - 28.0

    W = max(W, _estimate_label_size(title, 15)[0] + 20)
    svg = Svg(W, H)
    if title:
        svg.text(W / 2.0, 26.0, title, size=15.0, fill=INK)

    lbl_items: List[LabelItem] = []
    active_pins: Dict[Pt, str] = {}

    degree: Dict[str, int] = {}
    used_slots: Dict[str, int] = {}
    for cn in conns:
        for key in ("from", "to"):
            pin = str(cn.get(key, ""))
            degree[pin] = degree.get(pin, 0) + 1

    def lead(pin: str, point: Pt) -> List[Pt]:
        x, y = point
        # A small offset per side separates coincident horizontal runs between opposite blocks.
        left_terminal = two_col and x == x_left + box_w
        direction = 1 if left_terminal else -1
        tip = x + 8 * direction
        if degree[pin] == 1:
            return [(tip, y), (tip, y + 4 * direction)]
        slot = used_slots.get(pin, 0)
        used_slots[pin] = slot + 1
        spread = (slot / (degree[pin] - 1) - 0.5) * 14.0
        return [(tip, y + 4 * direction + spread)]

    for ti, cn in enumerate(conns):
        k1, k2 = str(cn.get("from", "")), str(cn.get("to", ""))
        p1, p2 = pin_pos.get(k1), pin_pos.get(k2)
        if p1 is None or p2 is None:
            missing = k1 if p1 is None else k2
            raise CircuitError(f"ترمینال «{missing}» در wiring تعریف نشده است")
        if k1 == k2:
            raise CircuitError(f"اتصال ترمینال «{k1}» به خودش در wiring معتبر نیست")
        c_raw = cn.get("color")
        fallback = _PHASOR_PALETTE[ti % len(_PHASOR_PALETTE)]
        col = _STROKE_COLORS.get(str(c_raw).lower(), _paint(c_raw, fallback))
        tx = (x_chan_start + ti * track_gap) if two_col else (x_chan_start - ti * track_gap)
        a = lead(k1, p1)
        b = lead(k2, p2)
        points = [p1, *a, (tx, a[-1][1]), (tx, b[-1][1]), *reversed(b), p2]
        svg.path("M " + " L ".join(f"{x:.1f} {y:.1f}" for x, y in points), stroke=col, sw=2.1)
        active_pins.setdefault(p1, col)
        active_pins.setdefault(p2, col)
        if cn.get("label"):
            lbl_items.append(
                LabelItem(
                    pt=(tx, (p1[1] + p2[1]) / 2.0 + 3.0),
                    text=str(cn["label"]),
                    size=9.5,
                    anchor="middle",
                    fill=col,
                    bg="#ffffff",
                    border=col,
                )
            )

    for bx, by, bw, bh, btitle, bside, pys in boxes_geom:
        svg.rect(bx + 2.0, by + 2.5, bw, bh, fill="#cbd5e1", stroke=None, sw=0, rx=6.0, fill_opacity=0.4)
        svg.rect(bx, by, bw, bh, fill="#f8fafc", stroke=INK, sw=2.0, rx=6.0)
        svg.rect(bx, by, bw, 22.0, fill="#dbeafe", stroke=INK, sw=1.4, rx=6.0)
        svg.text(bx + bw / 2.0, by + 15.0, btitle, size=11.0, fill="#1e3a8a")
        for pn, py in pys:
            if bside == "left":
                svg.circle(bx + bw, py, 3.8, fill="#ffffff", stroke=INK, sw=1.8)
                svg.text(bx + bw - 10.0, py + 4.0, pn, size=10.0, anchor="end", fill="#334155")
            else:
                svg.circle(bx, py, 3.8, fill="#ffffff", stroke=INK, sw=1.8)
                svg.text(bx + 10.0, py + 4.0, pn, size=10.0, anchor="start", fill="#334155")

    for pin, col in active_pins.items():
        svg.circle(*pin, 2.6, fill=col, stroke=col, sw=0.7)

    for it in _resolve_label_collisions(lbl_items):
        svg.body.append(
            label_to_svg_text(
                it.text, it.pt[0], it.pt[1], size=it.size, anchor=it.anchor,
                fill=it.fill, bg=it.bg, border=it.border,
            )
        )

    return svg.finish()


# ----------------------------------------------------------------------------
# ۱۹. رندرر امن SVG خام و کامپایلر فارسی‌سازگار XeLaTeX/TikZ با Fallback داخلی
# ----------------------------------------------------------------------------
_SVG_TAGS = frozenset("""
    svg g defs title desc line rect circle ellipse path polygon polyline text tspan textPath
    a symbol use image clipPath mask marker pattern linearGradient radialGradient stop filter
    feBlend feColorMatrix feComposite feFlood feGaussianBlur feMerge feMergeNode feOffset
""".split())
_SVG_PRESENTATION = frozenset("""
    fill fill-rule fill-opacity stroke stroke-width stroke-linecap stroke-linejoin stroke-miterlimit
    stroke-dasharray stroke-dashoffset stroke-opacity opacity color stop-color stop-opacity
    flood-color flood-opacity clip-path clip-rule mask filter marker-start marker-mid marker-end
    display visibility font-family font-style font-weight font-size text-anchor baseline-shift
    dominant-baseline alignment-baseline letter-spacing word-spacing direction unicode-bidi
    color-interpolation color-interpolation-filters paint-order vector-effect shape-rendering
""".split())
_SVG_ATTRS = _SVG_PRESENTATION | frozenset("""
    id x y x1 y1 x2 y2 cx cy r rx ry fx fy fr dx dy rotate width height d points viewBox
    preserveAspectRatio pathLength transform gradientTransform gradientUnits spreadMethod offset
    patternUnits patternContentUnits patternTransform markerUnits markerWidth markerHeight orient
    refX refY clipPathUnits maskUnits maskContentUnits textLength lengthAdjust startOffset
    filterUnits primitiveUnits in in2 result mode type values operator k1 k2 k3 k4 stdDeviation
""".split())
_SVG_LOCAL_REF = re.compile(r"#[\w.:-]+")
_SVG_LOCAL_URL = re.compile(r"""url\(\s*['"]?#[\w.:-]+['"]?\s*\)""", re.I)
_SVG_IMAGE_DATA = re.compile(r"data:image/(?:png|jpeg|gif|webp);base64,([A-Za-z0-9+/=\s]+)", re.I)


def _safe_svg_value(value: str) -> bool:
    # CSS escapes and URL indirection are not needed for this static subset.
    if "\\" in value or "@" in value:
        return False
    return "(" not in value or bool(
        _SVG_LOCAL_URL.fullmatch(value.strip()) or
        re.fullmatch(r"[\w.,%+\-() ]+", value) and
        not re.search(r"\b(?:url|var|attr|image|expression)\b", value, re.I)
    )


def _static_svg_styles(root: ET.Element) -> Dict[ET.Element, str]:
    import cssselect2
    import tinycss2

    def clean(tokens):
        declarations = []
        for declaration in tinycss2.parse_declaration_list(tokens, skip_whitespace=True, skip_comments=True):
            if declaration.type != "declaration" or declaration.lower_name not in _SVG_PRESENTATION:
                continue
            value = tinycss2.serialize(declaration.value).strip()
            if value and ";" not in value and _safe_svg_value(value):
                declarations.append((declaration.lower_name, value, declaration.important))
        return declarations

    matcher = cssselect2.Matcher()
    stylesheets = "\n".join(
        node.text or "" for node in root.iter() if node.tag in ("style", f"{{{_SVG_NS}}}style")
    )
    for rule in tinycss2.parse_stylesheet(stylesheets, skip_whitespace=True, skip_comments=True):
        if rule.type != "qualified-rule":
            continue
        try:
            selectors = cssselect2.compile_selector_list(rule.prelude, namespaces={"svg": _SVG_NS})
        except cssselect2.SelectorError:
            continue
        declarations = clean(rule.content)
        for selector in selectors:
            if declarations and selector.pseudo_element is None:
                matcher.add_selector(selector, declarations)

    result = {}
    for element in cssselect2.ElementWrapper.from_xml_root(root).iter_subtree():
        selected = {}
        for _, _, _, declarations in matcher.match(element):
            for name, value, important in declarations:
                if important or not selected.get(name, ("", False))[1]:
                    selected[name] = (value, important)
        inline = element.etree_element.get("style")
        if inline:
            for name, value, important in clean(inline):
                if important or not selected.get(name, ("", False))[1]:
                    selected[name] = (value, important)
        if selected:
            result[element.etree_element] = ";".join(f"{key}:{value}" for key, (value, _) in selected.items())
    return result


def _safe_inline_image(value: str) -> bool:
    match = _SVG_IMAGE_DATA.fullmatch(value)
    if not match:
        return False
    try:
        from io import BytesIO
        from PIL import Image

        data = base64.b64decode(re.sub(r"\s+", "", match[1]), validate=True)
        with Image.open(BytesIO(data), formats=["PNG", "JPEG", "GIF", "WEBP"]) as img:
            _check_raster_size(*img.size)
        return True
    except Exception:
        return False


def sanitize_svg(svg_str: str) -> str:
    """Keep a static SVG subset, including local references and inline raster images."""
    text = (svg_str or "").strip()
    if len(text) > _MAX_SVG_CHARS:
        raise CircuitError("اندازهٔ SVG بیش از حد مجاز است")
    if re.search(r"<!\s*(?:DOCTYPE|ENTITY)\b", text, re.I):
        raise SecurityError("تعریف DTD یا ENTITY در SVG پشتیبانی نمی‌شود")
    try:
        root = ET.fromstring(text)
    except ET.ParseError as exc:
        raise CircuitError(f"ساختار XML تصویر SVG نامعتبر است: {exc}") from exc

    def local_tag(tag: str) -> str:
        namespaced = f"{{{_SVG_NS}}}"
        return tag[len(namespaced):] if tag.startswith(namespaced) else tag

    if local_tag(root.tag) != "svg":
        raise CircuitError("ریشهٔ ورودی باید یک عنصر SVG باشد")
    styles = _static_svg_styles(root) if re.search(r"<(?:\w+:)?style\b|\sstyle\s*=", text) else {}
    stack = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        if depth > 64:
            raise CircuitError("تودرتویی عناصر SVG بیش از حد مجاز است")
        node.tag = local_tag(node.tag)
        hyperlink = node.tag == "a"
        if hyperlink:
            node.tag = "g"
        href = node.get("href") or node.get(f"{{{_XLINK_NS}}}href") or ""
        attrs = {key: value for key, value in node.attrib.items()
                 if key in _SVG_ATTRS and _safe_svg_value(value)}
        style = styles.get(node)
        if style:
            attrs["style"] = style
        if not hyperlink and (_SVG_LOCAL_REF.fullmatch(href) or (node.tag == "image" and _safe_inline_image(href))):
            attrs["href"] = href
            attrs["xlink:href"] = href  # SVG 1.1 converters such as older CairoSVG versions.
        node.attrib.clear()
        node.attrib.update(attrs)
        for child in list(node):
            if local_tag(child.tag) not in _SVG_TAGS:
                node.remove(child)
            else:
                stack.append((child, depth + 1))

    root.set("xmlns", _SVG_NS)
    root.set("xmlns:xlink", _XLINK_NS)
    return ET.tostring(root, encoding="unicode")


def render_raw_svg(svg_code: str, dpi: int = 150) -> bytes:
    return svg_to_png(sanitize_svg(svg_code), dpi=dpi, css_pixels=True)


_DANGEROUS_TEX_CMDS = re.compile(
    r"\\(?:write18|immediate\s*\\write|openin|openout|read|input|include|"
    r"includegraphics|includepdf|lstinputlisting|verbatiminput|catcode|"
    r"ShellEscape|shellesc|directlua|luaexec|luadirect|filecontents|"
    r"InputIfFileExists|IfFileExists)\b",
    re.IGNORECASE,
)


_ADVANCED_TIKZ = re.compile(
    r"\\(?:foreach|tikzset|usetikzlibrary|def|gdef|newcommand|renewcommand|pgf\w+|matrix|tikz)\b"
    r"|\\begin\{(?:scope|matrix|axis|pgfonlayer)\}|\$\(|\b(?:decoration|pattern|path picture)\s*="
)


def compile_tikz_pdf(tex_code: str, timeout: int = 25) -> bytes:
    """Compile a standalone diagram with TeX and return its PDF."""
    text = (tex_code or "").strip()
    if not text:
        raise CircuitError("کد TikZ/LaTeX خالی است")
    fragment = re.fullmatch(
        r"(\\begin\{(?P<env>tikzpicture|circuitikz)\}[\s\S]*\\end\{(?P=env)\})[ \t]*\r?\n\s*\)",
        text,
    )
    if fragment:
        text = fragment[1]
    if _DANGEROUS_TEX_CMDS.search(text):
        raise SecurityError("دستور LaTeX خارج از محدودهٔ رندر مسدود شد")
    timeout = _number(timeout, "زمان کامپایل", positive=True)
    needs_persian = has_rtl(text)
    compiler = shutil.which("xelatex") or (None if needs_persian else shutil.which("pdflatex"))
    if compiler is None:
        raise CircuitError("کامپایلر XeLaTeX برای متن فارسی یافت نشد" if needs_persian
                           else "کامپایلر XeLaTeX/pdfLaTeX یافت نشد")
    if not re.search(r"\\documentclass\b", text):
        preamble = []
        while m := re.match(r"^\\(?:usepackage|usetikzlibrary|usepgfplotslibrary)\s*(?:\[[^\]]*\])?\s*\{[^}]+\}\s*", text):
            preamble.append(m[0])
            text = text[m.end():]
        if not re.search(r"\\begin\{(?:circuitikz|tikzpicture)\}|\\tikz\b", text):
            text = "\\begin{tikzpicture}\n" + text + "\n\\end{tikzpicture}"
        fa_preamble = ""
        if needs_persian:
            font = _find_persian_font_path()
            selected = (
                f"\\settextfont[Path={{{font.parent.as_posix()}/}}]{{{font.name}}}\n"
                if font is not None else "\\settextfont{Tahoma}\n"
            )
            fa_preamble = "\\usepackage{xepersian}\n" + selected
        text = (
            "\\documentclass[border=6pt]{standalone}\n"
            "\\usepackage{tikz}\n"
            "\\usepackage{circuitikz}\n"
            "\\usepackage{pgfplots}\n"
            "\\pgfplotsset{compat=1.18}\n"
            "\\usetikzlibrary{arrows.meta,positioning,decorations.pathreplacing,calc,shapes.geometric,patterns}\n"
            + "".join(preamble) + "\n" + fa_preamble
            + "\\begin{document}\n" + text + "\n\\end{document}\n"
        )
    try:
        with tempfile.TemporaryDirectory(prefix="sarv_tikz_") as folder:
            directory = Path(folder)
            (directory / "diagram.tex").write_text(text, encoding="utf-8")
            pdf = directory / "diagram.pdf"
            proc = subprocess.run(
                [compiler, "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", "diagram.tex"],
                env={**os.environ, "openin_any": "p", "openout_any": "p"},
                cwd=directory, capture_output=True, timeout=timeout,
            )
            if proc.returncode or not pdf.is_file():
                output = (proc.stdout + proc.stderr).decode("utf-8", "replace")
                detail = next((line for line in output.splitlines() if line.startswith("!")), "")
                raise CircuitError(f"کامپایل {Path(compiler).name} ناموفق بود: {detail[:280] or proc.returncode}")
            if pdf.stat().st_size > 32_000_000:
                raise CircuitError("حجم PDF کامپایل‌شده بیش از حد مجاز است")
            return pdf.read_bytes()
    except subprocess.TimeoutExpired as exc:
        raise CircuitError(f"کامپایل {Path(compiler).name} در زمان تعیین‌شده به پایان نرسید") from exc
    except OSError as exc:
        raise CircuitError(f"اجرای {Path(compiler).name} ناموفق بود: {exc}") from exc


def _tikz_pdf_graphic(pdf: bytes, dpi: float) -> Tuple[bytes, Optional[str]]:
    zoom = dpi / 72
    if pymupdf is not None:
        with pymupdf.open(stream=pdf, filetype="pdf") as doc:
            if len(doc) != 1:
                raise CircuitError("خروجی TikZ باید PDF تک‌صفحه‌ای باشد")
            page = doc[0]
            _check_raster_size(page.rect.width * zoom, page.rect.height * zoom)
            png = page.get_pixmap(matrix=pymupdf.Matrix(zoom, zoom), alpha=False).tobytes("png")
            _png_size(png)
            svg = sanitize_svg(page.get_svg_image(text_as_path=True))
            return png, svg
    info_tool, png_tool, svg_tool = (shutil.which(cmd) for cmd in ("pdfinfo", "pdftoppm", "pdftocairo"))
    if not info_tool or not png_tool:
        raise RasterizationError("تبدیل PDF تولیدشده به PyMuPDF یا ابزارهای Poppler نیاز دارد")
    try:
        with tempfile.TemporaryDirectory(prefix="sarv_pdf_") as folder:
            root = Path(folder)
            document = root / "diagram.pdf"
            document.write_bytes(pdf)
            env = {**os.environ, "LC_ALL": "C"}
            info = subprocess.run([info_tool, str(document)], capture_output=True, check=True, env=env, timeout=15)
            properties = info.stdout.decode("utf-8", "replace")
            pages = re.search(r"(?m)^Pages:\s*(\d+)", properties)
            size = re.search(r"(?m)^Page size:\s*([\d.]+)\s+x\s+([\d.]+)\s+pts", properties)
            if pages is None or pages[1] != "1" or size is None:
                raise CircuitError("خروجی TikZ باید PDF تک‌صفحه‌ای باشد")
            _check_raster_size(float(size[1]) * zoom, float(size[2]) * zoom)
            subprocess.run([png_tool, "-png", "-singlefile", "-r", str(dpi), str(document), str(root / "image")],
                           capture_output=True, check=True, env=env, timeout=20)
            data = (root / "image.png").read_bytes()
            _png_size(data)
            svg = None
            if svg_tool:
                try:
                    output = root / "image.svg"
                    subprocess.run([svg_tool, "-svg", str(document), str(output)],
                                   capture_output=True, check=True, env=env, timeout=20)
                    svg = sanitize_svg(output.read_text(encoding="utf-8"))
                except (OSError, subprocess.SubprocessError, CircuitError):
                    logger.debug("Poppler SVG conversion failed", exc_info=True)
            return data, svg
    except (OSError, subprocess.SubprocessError) as exc:
        raise RasterizationError(f"تبدیل PDF با Poppler ناموفق بود: {exc}") from exc


def _render_tikz_latex_with_info(tex_code: str, dpi: int = 200, timeout: int = 25,
                                allow_fallback: bool = True) -> Tuple[bytes, List[str], Optional[str]]:
    dpi = _number(dpi, "DPI", positive=True)
    try:
        png, svg = _tikz_pdf_graphic(compile_tikz_pdf(tex_code, timeout), dpi)
        return png, [], svg
    except SecurityError:
        raise
    except (RuntimeError, ValueError) as exc:
        if not allow_fallback:
            raise
        warning = str(exc)
    if _ADVANCED_TIKZ.search(tex_code or ""):
        raise CircuitError(warning)
    try:
        sch = parse_circuitikz(tex_code)
        svg = _outline_persian(schematic_to_svg(sch))
        return svg_to_png(svg, dpi), [warning + "؛ رندرر داخلی استفاده شد.", *sch.notes], svg
    except CircuitError as exc:
        raise CircuitError(f"{warning}؛ رندر داخلی نیز ناموفق بود: {exc}") from exc


def render_tikz_latex(tex_code: str, dpi: int = 200, timeout: int = 25, allow_fallback: bool = True) -> bytes:
    data, _, _ = _render_tikz_latex_with_info(tex_code, dpi=dpi, timeout=timeout, allow_fallback=allow_fallback)
    return data


# ----------------------------------------------------------------------------
# ۲۰. پنل ترکیبی (Composite — پشتیبانی از JSON منعطف و DSL متنی + کپشن فارسی)
# ----------------------------------------------------------------------------
def _caption_svg(text: str, width_pt: float) -> str:
    h_pt = max(28.0, _estimate_label_size(text, 11.5)[1] + 5)
    canvas = Svg(width_pt, h_pt)
    canvas.text(width_pt / 2.0, h_pt / 2 + 3, text, size=11.5, fill="#1e293b")
    return _outline_persian(canvas.finish())


def _embedded_panel(svg: str, index: str, x: int, y: int, width: int, height: int) -> str:
    root = ET.fromstring(svg)
    if "viewBox" not in root.attrib:
        opening = _SVG_OPEN_RE.search(_svg_viewport(svg, None))[0]
        tags = ET.fromstring(opening if opening.endswith("/>") else opening + "</svg>")
        root.set("viewBox", f"0 0 {tags.get('width')} {tags.get('height')}")
    ids = {node.get("id"): f"{index}_{node.get('id')}" for node in root.iter() if node.get("id")}
    for node in root.iter():
        node.tag = node.tag.rsplit("}", 1)[-1]
        if node.get("id"):
            node.set("id", ids[node.get("id")])
        for attr, value in list(node.attrib.items()):
            if attr in {"href", f"{{{_XLINK_NS}}}href"} and value.startswith("#") and value[1:] in ids:
                node.set(attr, "#" + ids[value[1:]])
            elif "url(" in value:
                node.set(attr, re.sub(r"url\(\s*['\"]?#([^)'\" ]+)['\"]?\s*\)",
                                      lambda m: f"url(#{ids.get(m[1], m[1])})", value))
    root.attrib.update(x=str(x), y=str(y), width=str(width), height=str(height))
    return ET.tostring(root, encoding="unicode")


def _parse_composite_text(raw: str) -> Dict[str, Any]:
    layout = "row"
    items: List[Dict[str, Any]] = []
    cur_item: Optional[Dict[str, Any]] = None
    for ln in raw.splitlines():
        s = ln.strip()
        if cur_item is None and re.match(r"^layout\s*[:=]\s*(row|col|grid)\s*$", s, re.I):
            layout = s.split(":", 1)[-1].split("=", 1)[-1].strip().lower()
            continue
        m_sep = re.match(r"^-{3,}\s*(?:item|panel)\s+(.*?)\s*-{3,}$", s, re.I)
        if m_sep:
            meta = m_sep.group(1)
            m_tag = re.search(r"\btag\s*=\s*([A-Za-z0-9_-]+)", meta, re.I)
            m_cap = re.search(r'\bcaption\s*=\s*"([^"]*)"', meta, re.I)
            cur_item = {
                "tag": (m_tag.group(1) if m_tag else "circuit").lower(),
                "caption": m_cap.group(1) if m_cap else "",
                "lines": [],
            }
            items.append(cur_item)
            continue
        if cur_item is not None:
            cur_item["lines"].append(ln)
    return {
        "layout": layout,
        "items": [{"tag": it["tag"], "caption": it["caption"], "code": "\n".join(it["lines"]).strip()} for it in items],
    }


def _render_composite_with_info(code: str, dpi: int, allow_unsafe_python: bool,
                                depth: int) -> Tuple[bytes, List[str], Optional[str]]:
    if depth >= 5:
        raise CircuitError("عمق پنل‌های تودرتوی composite بیش از حد مجاز است")
    if _pillow_image is None:
        raise RasterizationError("رندر پنل ترکیبی به Pillow نیاز دارد")
    raw = (code or "").strip()
    spec = _loads_tolerant_json(raw) if raw.startswith("{") else _parse_composite_text(raw)
    items = _records(spec, "items")
    if not items:
        raise CircuitError("بلوک composite شامل هیچ آیتمی نیست")

    plots_mod = _try_import("engine_plots_3d")
    plot_tags = getattr(plots_mod, "PLOT_FENCE_TAGS", frozenset())
    panels: List[Tuple[bytes, Optional[str], str, int, int]] = []
    warnings: List[str] = []
    input_pixels = 0
    for idx, it in enumerate(items, 1):
        tag = str(it.get("tag", "circuit")).lower()
        sub_code = str(it.get("code", ""))
        cap = str(it.get("caption", ""))
        try:
            if tag in plot_tags and (tag != "tikz" or re.search(r"\\addplot|\\begin\{axis\}", sub_code)):
                res = plots_mod.render(sub_code, tag, dpi=dpi, strict=True, allow_unsafe_python=allow_unsafe_python)
            else:
                res = render_circuit(sub_code, tag, dpi=dpi, strict=True,
                                     allow_unsafe_python=allow_unsafe_python, _composite_depth=depth + 1)
        except Exception as exc:
            raise CircuitError(f"پنل {idx} ({tag}): {exc}") from exc
        w, h = _png_size(res.png)
        input_pixels += w * h
        if input_pixels > _MAX_RASTER_PIXELS:
            raise RasterizationError("مجموع اندازهٔ پنل‌های composite بیش از حد مجاز است")
        panels.append((res.png, getattr(res, "svg", None), cap, w, h))
        warnings.extend(f"پنل {idx} ({tag}): {message}" for message in res.warnings)

    layout = str(spec.get("layout", "row")).lower()
    if layout not in {"row", "col", "grid"}:
        raise CircuitError(f"چیدمان «{layout}» در composite نامعتبر است")
    gap = 18
    cols = 1 if layout == "col" else (min(2, len(panels)) if layout == "grid" else len(panels))
    rows = math.ceil(len(panels) / cols)
    scale = dpi / 72
    cap_sizes = [_estimate_label_size(cap, 11.5) if cap else (0, 0) for _, _, cap, _, _ in panels]
    colw = [max(max(panels[i][3], math.ceil((cap_sizes[i][0] + 12) * scale))
                for i in range(c, len(panels), cols)) for c in range(cols)]
    rowh = [max(panels[i][4] + (math.ceil(max(28, cap_sizes[i][1] + 5) * scale) + 6
                               if panels[i][2] else 0)
                for i in range(r * cols, min((r + 1) * cols, len(panels)))) for r in range(rows)]
    width, height = sum(colw) + gap * (cols + 1), sum(rowh) + gap * (rows + 1)
    _check_raster_size(width, height)
    canvas = _pillow_image.new("RGB", (width, height), "white")
    vector_panels = [] if any(panel[1] for panel in panels) else None

    def paste(png: bytes, x: int, y: int, w: int, h: int, vector: Optional[str], ident: str) -> None:
        with _pillow_image.open(io.BytesIO(png)) as image:
            rgba = image.convert("RGBA")
            canvas.paste(rgba, (x, y), rgba)
        if vector_panels is not None:
            if vector:
                vector_panels.append(_embedded_panel(vector, ident, x, y, w, h))
            else:
                value = base64.b64encode(png).decode("ascii")
                vector_panels.append(f'<image x="{x}" y="{y}" width="{w}" height="{h}" '
                                     f'href="data:image/png;base64,{value}"/>')

    y = gap
    for r in range(rows):
        x = gap
        for c in range(cols):
            i = r * cols + c
            if i >= len(panels):
                break
            png, vector, caption, w, h = panels[i]
            paste(png, x + (colw[c] - w) // 2, y, w, h, vector, f"panel{i}")
            if caption:
                cap_svg = _caption_svg(caption, colw[c] / scale)
                cap_png = svg_to_png(cap_svg, dpi)
                cw, ch = _png_size(cap_png)
                paste(cap_png, x + (colw[c] - cw) // 2, y + h + 2, cw, ch, cap_svg, f"caption{i}")
            x += colw[c] + gap
        y += rowh[r] + gap
    output = io.BytesIO()
    canvas.save(output, format="PNG")
    svg = None
    if vector_panels is not None:
        svg = (f'<svg xmlns="{_SVG_NS}" width="{width / scale:.4f}" height="{height / scale:.4f}" '
               f'viewBox="0 0 {width} {height}"><rect width="{width}" height="{height}" fill="#ffffff"/>'
               + "".join(vector_panels) + "</svg>")
        if len(svg) > _MAX_SVG_CHARS:
            svg = None
            warnings.append("حجم نسخهٔ برداری پنل از محدودهٔ خروجی بیشتر است؛ تصویر PNG درج شد")
    return output.getvalue(), warnings, svg


def render_composite(code: str, dpi: int = 150) -> bytes:
    data, _, _ = _render_composite_with_info(code, dpi, False, 0)
    return data


# ----------------------------------------------------------------------------
# ۲۱. اجرای اختیاری کد مورداعتماد SchemDraw در فرایند جداگانه
# ----------------------------------------------------------------------------
_BANNED_SD_NAMES = frozenset({
    "eval", "exec", "compile", "open", "getattr", "setattr", "delattr",
    "globals", "locals", "vars", "breakpoint", "input", "__import__",
    "os", "sys", "subprocess", "shutil", "pathlib", "socket", "ctypes", "importlib",
})
_BANNED_SD_ATTRS = _BANNED_SD_NAMES | {"save", "savefig", "write", "writelines", "system", "popen", "remove", "unlink"}


def _validate_schemdraw_ast(py_code: str) -> ast.Module:
    try:
        tree = ast.parse(py_code, mode="exec")
    except SyntaxError as exc:
        raise CircuitError(f"خطای نحوی در کد SchemDraw: {exc}") from exc
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ("schemdraw", "numpy", "math"):
                    raise SecurityError(f"واردات غیرمجاز مسدود شد: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ("schemdraw", "numpy", "math"):
                raise SecurityError(f"واردات غیرمجاز مسدود شد: {node.module}")
        elif isinstance(node, ast.Attribute):
            if node.attr.startswith("_") or node.attr in _BANNED_SD_ATTRS:
                raise SecurityError(f"دسترسی به صفت محافظت‌شده مسدود شد: .{node.attr}")
        elif isinstance(node, ast.Name):
            if node.id.startswith("__") or node.id in _BANNED_SD_NAMES:
                raise SecurityError(f"شناسهٔ غیرمجاز مسدود شد: {node.id}")
    return tree


def _schemdraw_svg(py_code: str, allow_unsafe_python: bool) -> str:
    env_allow = os.environ.get("SARV_ALLOW_UNSAFE_PYTHON", "").strip().lower() in ("1", "true", "yes")
    if not (allow_unsafe_python or env_allow):
        raise SecurityError(
            "اجرای مستقیم کد پایتون SchemDraw به دلایل امنیتی غیرفعال است. "
            "از سینتکس امن circuitikz / blockdiag / spice / logic / ladder / svg استفاده کنید "
            "یا گزینهٔ allow_unsafe_python=True را صراحتاً فعال نمایید."
        )
    env = {**os.environ, "MPLBACKEND": "Agg"}
    try:
        proc = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--schemdraw-worker"],
            input=py_code.encode("utf-8"), capture_output=True, env=env, timeout=20,
        )
    except subprocess.TimeoutExpired as exc:
        raise CircuitError("اجرای SchemDraw از ۲۰ ثانیه بیشتر شد") from exc
    if proc.returncode:
        message = proc.stderr.decode("utf-8", "replace").strip().splitlines()
        reason = message[-1] if message else f"exit status {proc.returncode}"
        error_type = SecurityError if proc.returncode == 2 else CircuitError
        raise error_type(f"اجرای SchemDraw ناموفق بود: {reason[:400]}")
    return sanitize_svg(proc.stdout.decode("utf-8"))


def run_schemdraw(py_code: str, dpi: int = 150, allow_unsafe_python: bool = False) -> bytes:
    return svg_to_png(_schemdraw_svg(py_code, allow_unsafe_python), dpi)


def _schemdraw_worker(py_code: str) -> bytes:
    tree = _validate_schemdraw_ast(py_code)
    sd = _try_import("schemdraw")
    if sd is None:
        raise CircuitError("کتابخانهٔ schemdraw نصب نیست: pip install schemdraw")
    sd.use("svg")
    safe = {
        n: getattr(_builtins, n)
        for n in (
            "abs", "all", "any", "bool", "dict", "enumerate", "float", "int",
            "isinstance", "len", "list", "max", "min", "pow", "range", "round",
            "set", "sorted", "str", "sum", "tuple", "zip", "True", "False", "None",
        )
        if hasattr(_builtins, n)
    }

    def _imp(name, globals_=None, locals_=None, fromlist=(), level=0):
        root = name.split(".")[0]
        if root not in ("schemdraw", "numpy", "math"):
            raise ImportError(f"واردات مجاز نیست: {name}")
        mod = importlib.import_module(name)
        return importlib.import_module(root) if not fromlist else mod

    safe["__import__"] = _imp
    elm_mod = importlib.import_module("schemdraw.elements")
    ns: Dict[str, Any] = {
        "schemdraw": sd, "elm": elm_mod, "elements": elm_mod,
        "__builtins__": safe, "__name__": "__circuit__",
    }
    sd.show = lambda *a, **k: None
    exec(compile(tree, "<user_circuit>", "exec"), ns, ns)
    for value in ns.values():
        if isinstance(value, sd.Drawing):
            data = value.get_imagedata("svg")
            return data if isinstance(data, bytes) else str(data).encode("utf-8")
    raise CircuitError("هیچ schemdraw.Drawing در اسکریپت ساخته نشد")


# ----------------------------------------------------------------------------
# ۲۲. کارت خطای گرافیکی، دیسپچر هوشمند و پریست‌ها
# ----------------------------------------------------------------------------
def render_error_png(
    title: str,
    detail: str = "",
    snippet: str = "",
    width: int = 780,
    height: int = 400,
    dpi: int = 120,
) -> bytes:
    svg = Svg(width, height)
    svg.rect(0, 0, width, height, fill="#fef2f2", stroke=None, sw=0)
    svg.rect(0, 0, width, 56, fill="#dc2626", stroke=None, sw=0)
    svg.poly([(30, 13), (46, 42), (14, 42)], fill="#ffffff")
    svg.text(30, 37, "!", size=19, fill="#dc2626")
    svg.text(60, 36, title, size=16, fill="#ffffff", anchor="start")
    y = 90
    for line in textwrap.wrap(str(detail), width=80) or [""]:
        svg.text(34, y, line, size=12.5, fill="#7f1d1d", anchor="start")
        y += 21
        if y > height - 140:
            break
    if snippet:
        y += 6
        svg.rect(28, y - 17, width - 56, min(height - y - 18, 140), fill="#ffffff", stroke="#fca5a5", sw=1.2, rx=8)
        yy = y + 2
        for line in str(snippet).splitlines()[:7]:
            svg.text(40, yy, line[:105], size=10.5, fill="#991b1b", anchor="start")
            yy += 16
    svg.text(width - 18, height - 12, f"circuit-engine v{__version__}", size=10, fill="#b91c1c", anchor="end")
    return svg_to_png(svg.finish(), dpi)


@dataclass
class RenderResult:
    png: bytes
    kind: str
    warnings: List[str] = field(default_factory=list)
    meta: Dict[str, Any] = field(default_factory=dict)
    svg: Optional[str] = None

    def save(self, path: str) -> str:
        if not self.png:
            raise RasterizationError("ذخیرهٔ PNG ممکن نیست: " + " | ".join(self.warnings))
        with open(path, "wb") as fh:
            fh.write(self.png)
        return path

    @property
    def ok(self) -> bool:
        return self.kind != "error"


def _vector_result(svg: str, dpi: float, kind: str, warnings: Optional[List[str]] = None,
                   meta: Optional[Dict[str, Any]] = None) -> RenderResult:
    vector = _outline_persian(svg)
    notes = list(warnings or ())
    density = dpi
    if kind != "svg":
        vector = _svg_viewport(vector, None)
        opening = _SVG_OPEN_RE.search(vector)[0]
        dimensions = ET.fromstring(opening if opening.endswith("/>") else opening + "</svg>")
        width, height = (float(dimensions.get(axis)) for axis in ("width", "height"))
        scale = min(_MAX_RASTER_SIDE / max(width, height), math.sqrt(_MAX_RASTER_PIXELS / (width * height)))
        if dpi / 72 > scale:
            density = scale * 72 * 0.99
            notes.append(f"برای جا شدن تصویر PNG، وضوحِ نسخهٔ سازگار به {density:.0f} DPI تنظیم شد")
    return RenderResult(svg_to_png(vector, density, css_pixels=kind == "svg"), kind, notes, meta or {}, vector)


_CIRCUIT_TAG_ALIASES = {
    "circuitikz": "circuitikz", "circuit": "circuitikz", "tikz": "tikz-latex",
    "tikzpicture": "tikz-latex", "tex": "tikz-latex",
    "tikz-latex": "tikz-latex", "xelatex": "tikz-latex", "latex-tikz": "tikz-latex",
    "blockdiag": "blockdiag", "blockdiagram": "blockdiag", "block": "blockdiag",
    "sequential": "blockdiag", "control": "blockdiag",
    "svg": "svg", "pid": "pid", "physical": "svg", "pcb": "pcb",
    "spice": "spice", "netlist": "spice", "cir": "spice", "spice-sim": "spice-sim",
    "schemdraw": "schemdraw",
    "logic": "logic", "gates": "logic", "digital": "logic", "logic-sim": "logic-sim",
    "ladder": "ladder", "industrial": "ladder", "nema": "ladder", "ladder-sim": "ladder-sim",
    "phasor": "phasor",
    "wiring": "wiring", "harness": "wiring",
    "composite": "composite",
}


CIRCUIT_FENCE_TAGS = frozenset(_CIRCUIT_TAG_ALIASES) - {"tikz", "tikzpicture", "tex"}


def classify_circuit(code: str, tag: str = "") -> str:
    """Identify a supported circuit format or use a known explicit tag."""
    if tag is None:
        tag = ""
    if not isinstance(code, str) or not isinstance(tag, str):
        raise CircuitError("کد مدار و برچسب قالب باید رشتهٔ متنی باشند")
    t = tag.strip().lower()
    if t in _CIRCUIT_TAG_ALIASES:
        if t == "pid" and re.match(r"(?s)^\s*(?:(?:<\?xml[^?]*\?>|<!--.*?-->)\s*)*<(?:\w+:)?svg(?=\s|/?>)", code):
            return "svg"
        return _CIRCUIT_TAG_ALIASES[t]
    if t:
        raise CircuitError(f"برچسب «{t}» در موتور مدار پشتیبانی نمی‌شود")

    s = (code or "").strip()
    if re.match(r"^(?:(?:<\?xml[^?]*\?>|<!--.*?-->)\s*)*<(?:\w+:)?svg(?=\s|/?>)",
                s, re.I | re.S):
        return "svg"
    if s.startswith("{"):
        spec = _loads_tolerant_json(s)
        if "board" in spec and "nets" in spec:
            return "pcb"
        if "netlist" in spec:
            return "spice"
        if "items" in spec:
            return "composite"
        if {"vectors", "panels"}.intersection(spec):
            return "phasor"
        if {"boxes", "sums", "inputs", "outputs", "clocks"}.intersection(spec):
            return "blockdiag"
        if "blocks" in spec:
            blocks = _records(spec, "blocks")
            if any({"pins", "side", "col"}.intersection(b) for b in blocks):
                return "wiring"
            return "blockdiag"
    if re.search(r"\\documentclass\b", s) and re.search(r"\\begin\{(?:circuitikz|tikzpicture)\}", s):
        return "tikz-latex"
    if re.search(r"\\begin\{(?:circuitikz|tikzpicture)\}|^\s*\\(?:draw|path|node|coordinate|brace)\b", s, re.M):
        return "circuitikz"
    if re.search(r"^\s*(?:equipment|instrument)\s+[A-Za-z]", s, re.I | re.M):
        return "pid"
    if re.search(r"^\s*(?:box|sum)\s+[A-Za-z_]", s, re.I | re.M):
        return "blockdiag"
    if re.search(r"^\s*block\s+[A-Za-z0-9_-]+.*:", s, re.I | re.M):
        return "wiring"
    if re.search(rf"^\s*[^=\n]+=\s*{_NUMBER}\s*(?:@|\\angle|∠)\s*{_NUMBER}", s, re.M):
        return "phasor"
    if re.search(r"^\s*-{3,}\s*(?:item|panel)\s+", s, re.I | re.M):
        return "composite"
    if re.search(r"^\s*(?:import\s+schemdraw|from\s+schemdraw\b)|\b(?:schemdraw\.Drawing|elm\.\w+)", s, re.M):
        return "schemdraw"
    if re.search(r"^\s*(?:L[123]|24V|0V|N|PE)\s*--", s, re.I | re.M) or re.search(r"^\s*BRANCH\s*[:=(]", s, re.I | re.M):
        return "ladder"
    if re.search(r"^\s*(IN|OUT|INPUT|OUTPUT)\s+", s, re.I | re.M) or re.search(
        r"^\s*[A-Za-z_][\w'\[\]:/]*(?:\s*,\s*[A-Za-z_][\w'\[\]:/]*)*\s*=\s*[A-Za-z_][A-Za-z0-9_]*\s*\(",
        s,
        re.M,
    ):
        return "logic"
    if re.search(r"^[ \t]*[RCLDVIQMJUXSZEGHFK]\w*[ \t]+\S+[ \t]+\S+|^\s*\.(?:model|subckt|title)\b",
                 s, re.I | re.M):
        return "spice"
    raise CircuitError("قالب ورودی مدار/بلوک‌دیاگرام تشخیص داده نشد")


_SCHEMATIC_PARSERS = {
    "circuitikz": parse_circuitikz, "blockdiag": parse_blockdiag, "spice": parse_spice,
    "logic": parse_logic, "ladder": parse_ladder,
}


def render_circuit(
    code: str,
    tag: str = "",
    *,
    dpi: int = 150,
    strict: bool = False,
    allow_unsafe_python: bool = False,
    width: Optional[int] = None,
    height: Optional[int] = None,
    _composite_depth: int = 0,
    **kw,
) -> RenderResult:
    kind = ""
    try:
        kind = classify_circuit(code, tag)
        dpi = _number(dpi, "DPI", positive=True)
        parser = _SCHEMATIC_PARSERS.get(kind)
        if kind == "circuitikz" and _ADVANCED_TIKZ.search(code):
            data, warnings, svg = _render_tikz_latex_with_info(code, dpi=dpi, allow_fallback=False)
            return RenderResult(data, kind, warnings, svg=svg)
        if parser is not None:
            try:
                sch = parser(code)
            except CircuitError:
                if kind != "circuitikz" or not shutil.which("xelatex") and not shutil.which("pdflatex"):
                    raise
                data, warnings, svg = _render_tikz_latex_with_info(code, dpi=dpi, allow_fallback=False)
                return RenderResult(data, kind, warnings, svg=svg)
            return _vector_result(
                schematic_to_svg(sch), dpi, kind, sch.notes.copy(),
                {"comps": len(sch.comps), "blocks": len(sch.blocks), "wires": len(sch.wires)},
            )
        if kind == "pid":
            from circuit_pid import parse_pid

            sch = parse_pid(code)
            return _vector_result(schematic_to_svg(sch), dpi, kind, sch.notes.copy())
        if kind == "pcb":
            from circuit_pcb import pcb_svg

            result = CircuitEngine.route_pcb(code)
            warnings = [f"نت «{net}» به پد «{pad}» نرسید" for net, pad in result.unrouted]
            return _vector_result(pcb_svg(result), dpi, kind, warnings, {"board": result})
        if kind in {"logic-sim", "ladder-sim"}:
            from circuit_waveforms import waveform_svg

            result = CircuitEngine.simulate_logic(code) if kind == "logic-sim" else CircuitEngine.simulate_ladder(code)
            unit = "ns" if kind == "logic-sim" else "ms"
            svg = waveform_svg(result.waveforms(), result.title, unit, digital=True)
            return _vector_result(svg, dpi, kind, meta={"simulation": result})
        if kind == "spice-sim":
            from circuit_spice import FrequencyResult
            from circuit_waveforms import Waveform, waveform_svg

            result = simulate_spice(code)
            if isinstance(result, FrequencyResult):
                waves = []
                for name, values in result.signals.items():
                    waves.append(Waveform(
                        name, result.frequency, [20 * math.log10(max(abs(v), 1e-18)) for v in values], "dB",
                    ))
                    waves.append(Waveform(
                        f"∠ {name}", result.frequency, [math.degrees(math.atan2(v.imag, v.real)) for v in values], "°",
                    ))
                svg = waveform_svg(waves, "تحلیل فرکانسی SPICE", "Hz", log_x=True)
            else:
                waves = [Waveform(name, result.time, values, result.units[name])
                         for name, values in result.signals.items()]
                notes = [f"{name} = {value:.6g}" for name, value in result.measurements.items()]
                svg = waveform_svg(waves, "تحلیل گذرای SPICE", "s", notes=notes)
            return _vector_result(svg, dpi, kind, meta={"simulation": result})
        if kind == "phasor":
            src = build_phasor_svg(code, 760 if width is None else width, 380 if height is None else height)
            return _vector_result(src, dpi, kind)
        if kind == "wiring":
            return _vector_result(build_wiring_svg(code, 780 if width is None else width), dpi, kind)
        if kind == "svg":
            return _vector_result(sanitize_svg(code), dpi, kind)
        if kind == "tikz-latex":
            data, warnings, svg = _render_tikz_latex_with_info(code, dpi=dpi)
            return RenderResult(data, kind, warnings=warnings, svg=svg)
        if kind == "composite":
            data, warnings, svg = _render_composite_with_info(code, dpi, allow_unsafe_python, _composite_depth)
            return RenderResult(data, kind, warnings=warnings, svg=svg)
        if kind == "schemdraw":
            return _vector_result(_schemdraw_svg(code, allow_unsafe_python), dpi, kind)
        raise CircuitError(f"قالب نامعتبر: {kind}")
    except Exception as exc:
        logger.debug("render_circuit failed (%s)", kind or "classification", exc_info=True)
        if strict:
            raise
        warnings = [str(exc)]
        title = f"خطا در رندر {kind}" if kind else "تشخیص ناموفق"
        try:
            png = render_error_png(title, str(exc), str(code or "")[:400])
        except Exception as card_error:
            warnings.append(f"ساخت کارت خطا ناموفق بود: {card_error}")
            png = b""
        return RenderResult(png, "error", warnings)


# ----------------------------------------------------------------------------
# ۲۳. پریست‌های آماده (آزمایشگاه الکترونیک ۱ + مدار ترتیبی سنکرون)
# ----------------------------------------------------------------------------
def build_half_wave() -> Schematic:
    sch = Schematic()
    sch.title = "یک‌سوساز نیم‌موج"
    a, b = (0.0, 0.0), (0.0, -150.0)
    add_two_pin(sch, "AC", a, b, label="v_i(t)")
    t = (210.0, -150.0)
    add_two_pin(sch, "D", b, t, label="D_1 (1N4007)")
    r1 = (210.0, 0.0)
    add_two_pin(sch, "R", t, r1, label="R_L", value="1kΩ")
    sch.add_wire([r1, a])
    o1, o2 = (330.0, -150.0), (330.0, 0.0)
    sch.add_wire([t, o1])
    sch.add_wire([r1, o2])
    sch.open_dots.extend([o1, o2])
    sch.add_label((o1[0] + 28.0, o1[1] + 4.0), "+ v_o(t)", size=12.5, anchor="start", pinned=True)
    sch.add_label((o2[0] + 18.0, o2[1] + 4.0), "−", size=12.5, anchor="start", pinned=True)
    sch.grounds.append(a)
    return sch


def build_bridge() -> Schematic:
    sch = Schematic()
    sch.title = "یک‌سوساز پل (تمام‌موج)"
    P, N = (240.0, -60.0), (240.0, 260.0)
    A1, A2 = (110.0, 100.0), (370.0, 100.0)
    add_two_pin(sch, "D", A1, P, label="D_1")
    add_two_pin(sch, "D", A2, P, label="D_2")
    add_two_pin(sch, "D", N, A1, label="D_3")
    add_two_pin(sch, "D", N, A2, label="D_4")
    r1, r2 = (500.0, -60.0), (500.0, 260.0)
    sch.add_wire([P, r1])
    add_two_pin(sch, "R", r1, r2, label="R_L", value="1kΩ")
    sch.add_wire([r2, N])
    s1, s2 = (-60.0, -20.0), (-60.0, 220.0)
    sch.add_wire([A1, (-60.0, 100.0), s1])
    sch.add_wire([A2, (430.0, 100.0), (430.0, 340.0), (-60.0, 340.0), s2])
    add_two_pin(sch, "AC", s1, s2, label="v_i(t)", label_side=-1)
    sch.add_label((P[0] - 24.0, P[1] - 12.0), "+", size=14.0, pinned=True)
    sch.add_label((N[0] - 32.0, N[1] + 6.0), "−", size=14.0, pinned=True)
    sch.grounds.append(N)
    return sch


def build_sequential_circuit_preset() -> Schematic:
    """پریست آمادهٔ ساختار کلی مدار ترتیبی سنکرون (دقیقاً مطابق شکل استاندارد)."""
    dsl = """
    title: ساختار کلی مدار ترتیبی سنکرون
    box comb at (0, 1.9) w=250 h=84 color=blue : مدار ترکیبی \\\\ (AND, OR, XOR, ...)
    box ff   at (0, 0)   w=250 h=76 color=teal : فلیپ‌فلاپ‌ها \\\\ (حافظه ۱ بیتی)
    in  ورودی‌ها (x) -> comb.west:-0.25
    out comb.east:-0.25 -> خروجی‌ها (y)
    connect comb.east:0.25 -> ff.east : ورودی‌های تحریک \\\\ (D, T, J, K, ...) [route=right]
    connect ff.west -> comb.west:0.25 : حالت فعلی Q(t) [route=left]
    clock پالس ساعت (Clock) -> ff.south
    """
    return parse_blockdiag(dsl)


class CircuitEngine:
    """API عمومی کاملاً سازگار با نسخه‌های قبلی + متدهای تخصصی v4.0."""

    @staticmethod
    def has_rasterizer() -> bool:
        return any((pymupdf, resvg_py, cairosvg)) or bool(shutil.which("rsvg-convert"))

    @staticmethod
    def has_composite_backend() -> bool:
        return _pillow_image is not None

    @staticmethod
    def render_half_wave_preset() -> bytes:
        return render_schematic(build_half_wave())

    @staticmethod
    def render_full_wave_bridge_preset() -> bytes:
        return render_schematic(build_bridge())

    @staticmethod
    def render_sequential_preset(dpi: int = 150) -> bytes:
        return render_schematic(build_sequential_circuit_preset(), dpi=dpi)

    @staticmethod
    def render_blockdiag(code: str, dpi: int = 150) -> bytes:
        return render_schematic(parse_blockdiag(code), dpi=dpi)

    @staticmethod
    def has_spice_simulator() -> bool:
        return bool(shutil.which("ngspice") or shutil.which("ngspice_con"))

    simulate_spice = staticmethod(simulate_spice)

    @staticmethod
    def render_spice_netlist(netlist: str, dpi: int = 150) -> bytes:
        return render_schematic(parse_spice(netlist), dpi=dpi)

    @staticmethod
    def render_schemdraw(py_code: str, dpi: int = 150, allow_unsafe_python: bool = False) -> bytes:
        return run_schemdraw(py_code, dpi=dpi, allow_unsafe_python=allow_unsafe_python)

    @staticmethod
    def render_circuitikz(latex_code: str, dpi: int = 150) -> bytes:
        return render_schematic(parse_circuitikz(latex_code), dpi=dpi)

    @staticmethod
    def route_pcb(code: str):
        from circuit_pcb import route_pcb

        return route_pcb(code)

    @staticmethod
    def simulate_logic(dsl: str):
        from circuit_logic import simulate_logic

        return simulate_logic(dsl)

    @staticmethod
    def simulate_ladder(dsl: str):
        from circuit_ladder import simulate_ladder

        return simulate_ladder(dsl)

    @staticmethod
    def render_logic(dsl: str, dpi: int = 150) -> bytes:
        return render_schematic(parse_logic(dsl), dpi=dpi)

    @staticmethod
    def render_ladder(dsl: str, dpi: int = 150) -> bytes:
        return render_schematic(parse_ladder(dsl), dpi=dpi)

    @staticmethod
    def render_phasor(code: str, dpi: int = 150) -> bytes:
        return svg_to_png(build_phasor_svg(code), dpi=dpi)

    @staticmethod
    def render_wiring(code: str, dpi: int = 150) -> bytes:
        return svg_to_png(build_wiring_svg(code), dpi=dpi)

    @staticmethod
    def render_svg(svg_code: str, dpi: int = 150) -> bytes:
        return render_raw_svg(svg_code, dpi=dpi)

    compile_tikz_pdf = staticmethod(compile_tikz_pdf)

    @staticmethod
    def render_tikz_latex(tex_code: str, dpi: int = 200, allow_fallback: bool = True) -> bytes:
        return render_tikz_latex(tex_code, dpi=dpi, allow_fallback=allow_fallback)

    @staticmethod
    def render_composite(code: str, dpi: int = 150) -> bytes:
        return render_composite(code, dpi=dpi)

    @classmethod
    def render_any_circuit(
        cls,
        code: str,
        tag: str = "",
        dpi: int = 150,
        strict: bool = False,
        allow_unsafe_python: bool = False,
    ) -> bytes:
        return render_circuit(
            code, tag=tag, dpi=dpi, strict=strict, allow_unsafe_python=allow_unsafe_python
        ).png

    @staticmethod
    def render_result(code: str, tag: str = "", **kw) -> RenderResult:
        return render_circuit(code, tag, **kw)


# ----------------------------------------------------------------------------
# ۲۴. خودآزمایی جامع v4.0 (از جمله تست مدار ترتیبی سنکرون، بازخورد و امنیت)
# ----------------------------------------------------------------------------
def _self_test() -> None:
    lab = label_to_svg_text("R_{eq,P}", 0, 0)
    assert 'dy="4.0"' in lab and 'dy="-4.0"' in lab
    multi_lab = label_to_svg_text(r"\textbf{مدار ترکیبی}\\(AND, OR, XOR)", 0, 0)
    assert multi_lab.count("<text ") >= 2

    sch_ct = parse_circuitikz(r"""
    \begin{circuitikz}
      \draw (0,0) to[american voltage source, l=$V_s$, invert] (0,3)
            to[european resistor, l=$R_1$, v=$v_1$, i=$i_1$, o-o] (3,3)
            to[diode, l=$D_1$, mirror] (3,0) -- cycle;
      \node at (1.5, 1.5) {$V_{out}$};
    \end{circuitikz}
    """)
    assert len(sch_ct.comps) == 3 and len(sch_ct.open_dots) == 2
    assert any("V_{out}" in l.text for l in _normalize_labels(sch_ct.labels))

    sch_seq = build_sequential_circuit_preset()
    assert len(sch_seq.blocks) == 2 and len(sch_seq.wires) == 5 and len(sch_seq.dots) == 0

    sch_tikz_seq = parse_circuitikz(r"""
    \begin{tikzpicture}[>=Stealth, thick, box/.style={draw, rounded corners=4pt, fill=blue!6, minimum width=4.8cm, minimum height=1.5cm}]
      \node[box] (comb) at (0,2.8) {\textbf{مدار ترکیبی}\\(AND, OR, XOR, ...)};
      \node[box, fill=teal!6] (ff) at (0,0) {\textbf{فلیپ‌فلاپ‌ها}\\(حافظه ۱ بیتی)};
      \draw[->] (-4.2,3.1) -- node[above] {ورودی‌ها ($x$)} ([yshift=3mm]comb.west);
      \draw[->] ([yshift=3mm]comb.east) -- node[above] {خروجی‌ها ($y$)} (4.2,3.1);
      \draw[->] ([yshift=-3mm]comb.east) -- ++(1.1,0) |- node[pos=0.25, right] {ورودی‌های تحریک} (ff.east);
      \draw[->] (ff.west) -- ++(-1.1,0) |- node[pos=0.25, left] {حالت فعلی $Q(t)$} ([yshift=-3mm]comb.west);
      \draw[->] (0,-1.4) node[below] {پالس ساعت (Clock)} -- (ff.south);
    \end{tikzpicture}
    """)
    assert len(sch_tikz_seq.blocks) == 2 and any(w.arrow_end for w in sch_tikz_seq.wires)

    sch_sr = parse_logic("IN S_N, R_N, DATA/8\nQ = NAND(S_N, QN)\nQN = NAND(R_N, Q)\nOUT Q, QN")
    assert len(sch_sr.comps) == 2 and any(w.arrow_mid for w in sch_sr.wires)

    sch_sp = parse_spice(
        "* تقویت‌کننده و ترانس\n"
        ".model QMOD PNP\n"
        "V1 in 0\n+ SIN(0 5 1k)\n"
        "Q1 c in 0 QMOD\n"
        "E1 out 0 c 0 10\n"
        "L1 out 0 10m\n"
        "L2 s1 0 10m\n"
        "K1 L1 L2 0.99\n"
    )
    assert any(c.kind == "PNP" for c in sch_sp.comps)
    assert any(c.kind == "VCVS" for c in sch_sp.comps) and sch_sp.grounds

    sch_lad = parse_ladder(
        "L1 -- PB_NC(Stop) -- PB_NO(Start) -- COIL(M1) -- L2 ; Main\n"
        "BRANCH(Start): CONTACT_NO(M1) -- CONTACT_NC(OL)"
    )
    assert len(sch_lad.comps) == 5

    svg_ph = build_phasor_svg("title: تست\nV_t = 1.0 @ 0 [color=blue]\nI_a = 0.7 @ -30 [color=red]\nangle: -30 -> 0 : \\theta")
    assert "<svg" in svg_ph and "</svg>" in svg_ph
    svg_wr = build_wiring_svg(
        'title: آیفون\nblock PNL left "پنل" : 1, 2\nblock U1 right "واحد ۱" : 1, 2\nwire PNL.1 -> U1.1 : AUD'
    )
    assert "<svg" in svg_wr and "</svg>" in svg_wr

    cleaned = sanitize_svg('<svg xmlns="http://www.w3.org/2000/svg"><script>alert(1)</script><rect onload="x()" width="10" height="10"/></svg>')
    assert "script" not in cleaned and "onload" not in cleaned
    try:
        run_schemdraw("import schemdraw")
        raise AssertionError("SchemDraw default security block failed")
    except SecurityError:
        pass


if __name__ == "__main__":
    if sys.argv[1:] == ["--schemdraw-worker"]:
        try:
            sys.stdout.buffer.write(_schemdraw_worker(sys.stdin.buffer.read().decode("utf-8")))
        except CircuitError as exc:
            print(exc, file=sys.stderr)
            raise SystemExit(2 if isinstance(exc, SecurityError) else 1)
        raise SystemExit(0)

    logging.basicConfig(level=logging.INFO, format="%(levelname)s %(message)s")
    _self_test()
    print(f"circuit-engine v{__version__} — self-test: OK")

    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "demo_circuits_v4")
    os.makedirs(out, exist_ok=True)
    demos = {
        "v4_01_sequential_blockdiag.png": (
            "blockdiag",
            """title: ساختار کلی مدار ترتیبی سنکرون
box comb at (0, 1.9) w=250 h=84 color=blue : مدار ترکیبی \\\\ (AND, OR, XOR, ...)
box ff   at (0, 0)   w=250 h=76 color=teal : فلیپ‌فلاپ‌ها \\\\ (حافظه ۱ بیتی)
in  ورودی‌ها (x) -> comb.west:-0.25
out comb.east:-0.25 -> خروجی‌ها (y)
connect comb.east:0.25 -> ff.east : ورودی‌های تحریک \\\\ (D, T, J, K, ...) [route=right]
connect ff.west -> comb.west:0.25 : حالت فعلی Q(t) [route=left]
clock پالس ساعت (Clock) -> ff.south""",
        ),
        "v4_02_sequential_tikz.png": (
            "circuitikz",
            r"""\begin{tikzpicture}[>=Stealth, thick, box/.style={draw, rounded corners=4pt, fill=blue!6, minimum width=4.8cm, minimum height=1.5cm}]
  \node[box] (comb) at (0,2.8) {\textbf{مدار ترکیبی}\\(AND, OR, XOR, ...)};
  \node[box, fill=teal!6] (ff) at (0,0) {\textbf{فلیپ‌فلاپ‌ها}\\(حافظه ۱ بیتی)};
  \draw[->] (-4.2,3.1) -- node[above] {ورودی‌ها ($x$)} ([yshift=3mm]comb.west);
  \draw[->] ([yshift=3mm]comb.east) -- node[above] {خروجی‌ها ($y$)} (4.2,3.1);
  \draw[->] ([yshift=-3mm]comb.east) -- ++(1.2,0) |- node[pos=0.25, right] {ورودی‌های تحریک} (ff.east);
  \draw[->] (ff.west) -- ++(-1.2,0) |- node[pos=0.25, left] {حالت فعلی $Q(t)$} ([yshift=-3mm]comb.west);
  \draw[->] (0,-1.4) node[below] {پالس ساعت (Clock)} -- (ff.south);
\end{tikzpicture}""",
        ),
        "v4_03_circuit_vi_invert.png": (
            "circuitikz",
            r"""\begin{circuitikz}
  \draw (0,0) to[american voltage source, l=$V_s$, invert] (0,3)
        to[european resistor, l=$R_1$, v=$v_1$, i=$i_1$, o-o] (3.4,3)
        to[diode, l=$D_1$] (3.4,0) -- cycle;
  \node[ground] at (0,0) {};
\end{circuitikz}""",
        ),
        "v4_04_sr_latch_feedback.png": (
            "logic",
            "title: لچ SR با حلقه بازخورد\nIN S_N, R_N\nQ = NAND(S_N, QN)\nQN = NAND(R_N, Q)\nOUT Q, QN",
        ),
        "v4_05_spice_pnp_xformer.png": (
            "spice",
            ".model QPNP PNP\nV1 in 0 SIN(0 5 1k)\nR1 in b 10k\nQ1 c b 0 QPNP\n"
            "E1 out 0 c 0 5\nL1 out 0 10m\nL2 s1 0 10m\nK1 L1 L2 0.99\nRL s1 0 1k",
        ),
        "v4_06_phasor_text.png": (
            "phasor",
            "title: دیاگرام فازوری ژنراتور سنکرون\n"
            "panel: (الف) بار پس‌فاز\n"
            "V_t = 1.0 @ 0 [color=blue]\n"
            "I_a = 0.65 @ -35 [color=red]\n"
            "jX_s I_a = 0.55 @ 55 [from=(1.0, 0), dashed]\n"
            "E_a = 1.38 @ 19 [color=green]\n"
            "angle: -35 -> 0 : \\theta [r=34]\n"
            "angle: 0 -> 19 : \\delta [r=48]",
        ),
        "v4_07_wiring_2col.png": (
            "wiring",
            'title: سیم‌کشی دوستونه آیفون\n'
            'block PNL left "پنل ورودی" : 1, 2, 3, 4\n'
            'block U1 right "واحد ۱" : 1, 2, 3, 4\n'
            'block U2 right "واحد ۲" : 1, 2, 3, 4\n'
            'wire PNL.1 -> U1.1 : AUD [color=blue]\n'
            'wire PNL.2 -> U1.2 : GND [color=black]\n'
            'wire PNL.1 -> U2.1 : AUD [color=teal]\n'
            'wire PNL.3 -> U2.3 : LOCK [color=red]',
        ),
    }
    print(f"ساخت گالری تست v{__version__} در {out}")
    for fname, (tag, code) in demos.items():
        res = render_circuit(code, tag, dpi=150)
        if res.png:
            res.save(os.path.join(out, fname))
        print(f"  [{'OK ' if res.ok else 'ERR'}] {fname:32s} kind={res.kind}")
        for warning in res.warnings:
            print(f"      {warning}")
    print("پایان.")
