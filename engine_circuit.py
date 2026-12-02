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
import importlib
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
import threading
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple, Union

__version__ = "4.0.0"
__all__ = [
    "CircuitEngine",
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
cairosvg = _try_import("cairosvg")
_ar_shaper = _try_import("arabic_reshaper")
_bidi_algo = _try_import("bidi.algorithm")
_GET_DISPLAY = getattr(_bidi_algo, "get_display", None)


# ----------------------------------------------------------------------------
# ۲. استثناها و اعتبارسنجی خروجی PNG
# ----------------------------------------------------------------------------
class CircuitError(RuntimeError):
    """خطای سطح موتور مدار."""


class SecurityError(CircuitError):
    """خطای امنیتی هنگام مسدودسازی کد یا دستور ناامن."""


class RasterizationError(CircuitError):
    """خطای تبدیل SVG به تصویر PNG."""


def _png_size(data: bytes) -> Tuple[int, int]:
    if len(data) < 24 or data[:8] != b"\x89PNG\r\n\x1a\n":
        raise RasterizationError("خروجی شطرنجی‌سازی PNG معتبر نیست")
    return int.from_bytes(data[16:20], "big"), int.from_bytes(data[20:24], "big")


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
            f"@font-face{{"
            f"font-family:'{FONT_PRIMARY}';"
            f"src:url('data:font/ttf;base64,{b64}') format('truetype');"
            f"font-weight:bold;font-style:normal;}}"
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
    idx = svg_str.find(">")
    if idx == -1:
        return svg_str
    return svg_str[: idx + 1] + style_blk + svg_str[idx + 1 :]


def svg_to_png(svg_str: str, dpi: int = 150) -> bytes:
    """تبدیل SVG به PNG با کیفیت واقعی DPI و اولویت‌دهی فونت فارسی."""
    svg_ready = _inject_persian_font_if_needed(svg_str)
    zoom = float(dpi) / 72.0
    errs: List[str] = []

    backends: List[str] = (
        ["resvg", "pymupdf", "cairosvg", "rsvg"]
        if (has_rtl(svg_ready) and resvg_py is not None)
        else ["pymupdf", "resvg", "cairosvg", "rsvg"]
    )

    for bk in backends:
        if bk == "pymupdf" and pymupdf is not None:
            try:
                doc = pymupdf.open(stream=svg_ready.encode("utf-8"), filetype="svg")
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
                data = resvg_py.svg_to_bytes(svg_string=svg_ready, zoom=zoom)
                _png_size(data)
                return data
            except Exception as exc:
                errs.append(f"resvg_py: {exc}")
        elif bk == "cairosvg" and cairosvg is not None:
            try:
                data = cairosvg.svg2png(bytestring=svg_ready.encode("utf-8"), scale=zoom)
                _png_size(data)
                return data
            except Exception as exc:
                errs.append(f"cairosvg: {exc}")
        elif bk == "rsvg":
            try:
                proc = subprocess.run(
                    ["rsvg-convert", "-z", f"{zoom:.3f}", "-f", "png"],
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

    raise RasterizationError("هیچ backend شطرنجی‌سازی در دسترس نیست: " + " | ".join(errs))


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


def xesc(t: Any) -> str:
    return (
        str(t)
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
        return xesc(shape_text(clean))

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
        esc = xesc(shape_text(txt))
        attrs = ""
        if abs(dy) > 1e-9:
            attrs += f' dy="{dy:.1f}"'
        if abs(fs - size) > 1e-9:
            attrs += f' font-size="{fs:.1f}"'
        parts.append(f"<tspan{attrs}>{esc}</tspan>" if attrs else esc)
    return "".join(parts) or xesc(shape_text(s))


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
        body = s if raw else xesc(shape_text(s))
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
    ) -> None:
        clean = [(float(p[0]), float(p[1])) for p in pts]
        if len(clean) >= 2:
            self.wires.append(
                Wire(
                    clean,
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
    ux, uy, d = unit(a, b)
    if d < 1e-9:
        return math.hypot(p[0] - a[0], p[1] - a[1]) < eps
    t = ((p[0] - a[0]) * ux + (p[1] - a[1]) * uy) / d
    if not (-0.02 <= t <= 1.02):
        return False
    return math.hypot(p[0] - (a[0] + ux * d * t), p[1] - (a[1] + uy * d * t)) < eps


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


def compute_junctions(sch: Schematic) -> None:
    if not sch.auto_junctions:
        return
    deg: Dict[Pt, int] = {}
    touch: Dict[Pt, List[int]] = {}

    def bump(p: Pt, wid: int, n: int):
        sp = snap(p)
        deg[sp] = deg.get(sp, 0) + n
        touch.setdefault(sp, [])
        if wid not in touch[sp]:
            touch[sp].append(wid)

    active_wires = [(wi, w) for wi, w in enumerate(sch.wires) if not w.no_junction]
    segs = [(w.pts[i], w.pts[i + 1], wi) for wi, w in active_wires for i in range(len(w.pts) - 1)]
    for wi, w in active_wires:
        for i, p in enumerate(w.pts):
            n = (1 if i > 0 else 0) + (1 if i < len(w.pts) - 1 else 0)
            if n:
                bump(p, wi, n)

    ends = [(w.pts[0], wi) for wi, w in active_wires] + [(w.pts[-1], wi) for wi, w in active_wires]
    for c in sch.comps:
        for p in set(c.pins.values()):
            ends.append((p, -1))

    for p, wid in ends:
        for a, b, swid in segs:
            if swid == wid:
                continue
            if math.hypot(p[0] - a[0], p[1] - a[1]) < 0.9 or math.hypot(p[0] - b[0], p[1] - b[1]) < 0.9:
                continue
            if _pt_on_seg(p, a, b):
                bump(p, swid, 2)
                bump(p, wid if wid >= 0 else -2, 1)

    for c in sch.comps:
        for p in set(c.pins.values()):
            bump(p, -1, 1)

    open_snapped = {snap(op) for op in sch.open_dots}
    for p, dgr in deg.items():
        if p in open_snapped or _point_on_block_border(p, sch.blocks):
            continue
        wire_ids = [i for i in touch.get(p, []) if i >= 0]
        if dgr >= 3 and wire_ids:
            if p not in sch.dots:
                sch.dots.append(p)


def wire_nets(sch: Schematic) -> List[int]:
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

    seen: Dict[Pt, int] = {}
    for wi, w in enumerate(sch.wires):
        for p in w.pts:
            sp = snap(p)
            if sp in seen:
                union(seen[sp], wi)
            else:
                seen[sp] = wi

    segs = [(w.pts[i], w.pts[i + 1], wi) for wi, w in enumerate(sch.wires) for i in range(len(w.pts) - 1)]
    for wi, w in enumerate(sch.wires):
        for p in (w.pts[0], w.pts[-1]):
            for a, b, wj in segs:
                if wj == wi:
                    continue
                if math.hypot(p[0] - a[0], p[1] - a[1]) < 0.9 or math.hypot(p[0] - b[0], p[1] - b[1]) < 0.9:
                    continue
                if _pt_on_seg(p, a, b):
                    union(wi, wj)

    return [find(i) for i in range(len(sch.wires))]


def find_hops(sch: Schematic, nets: List[int]) -> List[Tuple[Pt, float]]:
    hops: List[Tuple[Pt, float]] = []
    segs = [(w.pts[i], w.pts[i + 1], wi) for wi, w in enumerate(sch.wires) for i in range(len(w.pts) - 1)]

    def inside_obstacle(p: Pt) -> bool:
        for c in sch.comps:
            x0, y0, x1, y1 = c.bbox
            if c.kind != "WIRE" and x0 - 3 <= p[0] <= x1 + 3 and y0 - 3 <= p[1] <= y1 + 3:
                return True
        for b in sch.blocks:
            x0, y0, x1, y1 = b.bbox
            if x0 - 3 <= p[0] <= x1 + 3 and y0 - 3 <= p[1] <= y1 + 3:
                return True
        return False

    for i in range(len(segs)):
        for j in range(i + 1, len(segs)):
            a1, a2, wi = segs[i]
            b1, b2, wj = segs[j]
            if nets[wi] == nets[wj]:
                continue
            p = seg_intersect(a1, a2, b1, b2)
            if p and not inside_obstacle(p):
                if all(math.hypot(p[0] - q[0], p[1] - q[1]) > 2.5 for q, _ in hops):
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
    compute_junctions(sch)
    nets = wire_nets(sch)
    hops = find_hops(sch, nets)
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
    for p in sch.dots + sch.open_dots:
        xs.extend([p[0] - 5.0, p[0] + 5.0])
        ys.extend([p[1] - 5.0, p[1] + 5.0])
    for g in sch.grounds:
        xs.extend([g[0] - 15.0, g[0] + 15.0])
        ys.extend([g[1], g[1] + 25.0])

    if not xs:
        xs, ys = [0.0, 120.0], [0.0, 100.0]

    pad = 42.0
    title_pad = 30.0 if sch.title else 0.0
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
    for p in sch.dots:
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
        tmp.text((min_x + max_x) / 2.0, min_y + 24.0, sch.title, size=15.5, halo=0)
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
def _m_bjt(loc: _Local, pnp: bool):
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
    loc.pins["collector"], loc.pins["base"], loc.pins["emitter"] = loc.pins["C"], loc.pins["B"], loc.pins["E"]


def _m_fet(loc: _Local, p_ch: bool = False, jfet: bool = False, igbt: bool = False):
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
    loc.L(10, 0, 10, 14)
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
    w = 36.0
    h = max(26.0, 12.0 * max(nin, 2))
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
    ys: List[float] = []
    for i in range(n_eff):
        y = 0.0 if n_eff == 1 else (-h / 2.0 + (i + 0.5) * h / n_eff)
        ys.append(y)
        if base in ("OR", "XOR"):
            t = (y + h / 2.0) / h
            attach_x = lead_x + 2.0 * (1.0 - t) * t * 11.0
        else:
            attach_x = lead_x
        loc.L(lead_x - 11.0, y, attach_x, y, sw=2.2)
        loc.pin(f"in{i + 1}", lead_x - 11.0, y)
    loc.pin("in", lead_x - 11.0, ys[0] if ys else 0.0)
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
) -> Comp:
    k_up = kind.upper().replace(" ", "_")
    drawer = TWO_PIN.get(k_up, TWO_PIN["WIRE"])
    tmp = Svg(10, 10)
    dash = "5,4" if dashed else None

    dp1, dp2 = (p2, p1) if invert else (p1, p2)
    bbox = drawer(tmp, dp1, dp2, dash, mirror)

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
) -> Comp:
    kind_u = kind.upper()
    loc = _Local(Svg(10, 10), center[0], center[1], rot=rot, xscale=xscale, yscale=yscale)
    if kind_u in GATE_SHAPES:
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
    depth = 0
    in_math = False
    i = start
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "\\" and i + 1 < n:
            i += 2
            continue
        if ch == "$" and open_ch != "$":
            in_math = not in_math
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return s[start + 1 : i], i + 1
        i += 1
    return s[start + 1 :], n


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
            elif ch == sep and depth == 0:
                part = "".join(buf).strip()
                if part:
                    out.append(part)
                buf.clear()
                i += 1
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


def _ct_kind(spec: str) -> Tuple[str, bool]:
    """تشخیص نوع قطعه از روی بخش‌های بدون مساویِ آپشن‌های `to[...]` یا `\node[...]`."""
    tokens = _split_top_level(spec)
    bare_parts: List[str] = []
    for tok in tokens:
        if "=" in tok:
            continue
        low = tok.strip().lower()
        if low in ("invert", "mirror", "dashed", "dotted", "thick", "very thick", "draw",
                   "*-*", "*-", "-*", "o-o", "o-", "-o", "*-o", "o-*", "->", "<-", "<->"):
            continue
        bare_parts.append(low)
    sc = " , ".join(bare_parts)
    if not sc:
        return "WIRE", False
    for pat, k in CT_TWO_PIN:
        if re.search(pat, sc):
            return k, False
    for pat, k in CT_MULTI:
        if re.search(pat, sc):
            return k, True
    return "WIRE", False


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
        elif k.startswith("v"):
            info["v_label"] = v
            if "_" in k:
                info["v_side"] = -1
            elif "^" in k:
                info["v_side"] = 1
            if "<" in k:
                info["v_invert"] = True
        elif k.startswith("i"):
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
    """استخراج جهت پیکان‌ها، ضخامت، رنگ و خط‌چین از `\draw[...]`."""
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
    """جداکردن دستورات TikZ (منتهی به `;`) بدون شکستن داخل آکولاد یا براکت."""
    stmts: List[str] = []
    buf: List[str] = []
    depth = 0
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch == "\\" and i + 1 < n:
            buf.append(ch)
            buf.append(text[i + 1])
            i += 2
            continue
        if ch in "{[(":
            depth += 1
        elif ch in "}])":
            depth = max(0, depth - 1)
        elif ch == ";" and depth == 0:
            st = "".join(buf).strip()
            if st:
                stmts.append(st)
            buf.clear()
            i += 1
            continue
        buf.append(ch)
        i += 1
    rem = "".join(buf).strip()
    if rem:
        stmts.append(rem)
    return stmts


def _extract_tikz_body_and_opts(code: str) -> Tuple[str, str]:
    clean_lines = [re.sub(r"(?<!\\)%.*$", "", ln).strip() for ln in (code or "").splitlines()]
    text = "\n".join(ln for ln in clean_lines if ln)
    m = re.search(r"\\begin\{(?:circuitikz|tikzpicture)\}\s*", text, re.I)
    begin_opts = ""
    if m:
        pos = m.end()
        if pos < len(text) and text[pos] == "[":
            begin_opts, pos = _read_balanced(text, pos, "[", "]")
        end_m = re.search(r"\\end\{(?:circuitikz|tikzpicture)\}", text[pos:], re.I)
        body = text[pos : pos + end_m.start()] if end_m else text[pos:]
        return body, begin_opts
    return text, ""


def parse_circuitikz(code: str) -> Schematic:
    """
    پارسر پیشرفتهٔ CircuiTikZ / TikZ نسخه 4.0:
      - نام‌های استاندارد طولانی (american voltage source، european resistor و...)
      - اعمال واقعی invert، mirror، v=، i=، o-o، *-* و -- cycle
      - پشتیبانی کامل از پیکان‌های \draw[->] و جعبه‌های بلوکی \node[draw/box] و rectangle
      - پشتیبانی از مختصات شیفت‌یافته مانند ([yshift=3mm]comb.west)
      - استخراج ایمن آکولادهای تودرتو و چندخطی (`\\`) در برچسب‌ها
    """
    sch = Schematic()
    body, begin_opts = _extract_tikz_body_and_opts(code)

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
    created_cids: Set[str] = set()

    def expand_node_opts(raw_opts: str) -> str:
        expanded: List[str] = []
        for t in _split_top_level(raw_opts):
            low = t.strip().lower()
            if "=" not in t and low in custom_styles:
                expanded.append(custom_styles[low])
            expanded.append(t)
        return ", ".join(expanded)

    def resolve_base_point(inner: str) -> Optional[Pt]:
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
                pt = _parse_xy_raw(s, scale=scale)
        if pt is None:
            return None
        return (pt[0] + dx_u, pt[1] + dy_u)

    def resolve_coord(raw_inner: str, cur_px: Pt, rel_mode: int = 0) -> Optional[Pt]:
        s = raw_inner.strip()
        # بررسی تقاطع عمود `(A |- B)` و `(A -| B)` در سطح بالا
        p: Optional[Pt] = None
        m_perp = re.match(r"^(.+?)\s*(\|-|-\|)\s*(.+)$", s)
        if m_perp:
            pa = resolve_base_point(m_perp.group(1))
            pb = resolve_base_point(m_perp.group(3))
            if pa and pb:
                p = (pa[0], pb[1]) if m_perp.group(2) == "|-" else (pb[0], pa[1])
        else:
            p = resolve_base_point(s)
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
            created_cids.add(cid)
        return bx

    def is_box_node_opts(opts_str: str) -> bool:
        full = expand_node_opts(opts_str).lower()
        return any(k in full for k in ("draw", "rectangle", "box", "minimum width", "rounded corners"))

    def place_edge_label(p1: Pt, p2: Pt, opts_str: str, label_txt: str):
        if not label_txt.strip():
            return
        low = opts_str.lower()
        m_pos = re.search(r"\bpos\s*=\s*([0-9.]+)", low)
        frac = float(m_pos.group(1)) if m_pos else 0.5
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

    statements = _split_tikz_statements(body)

    # ---- پاس اول: پیش‌اسکن `\coordinate` و `\node` مستقل (برای رفع ارجاعات جلو-به-عقب) ----
    for stmt in statements:
        s = stmt.strip()
        if s.startswith(r"\coordinate"):
            m_c = re.match(r"^\\coordinate\s*(?:\[[^\]]*\])?\s*\(([^)]+)\)\s*at\s*\(", s)
            if m_c:
                cname = m_c.group(1).strip()
                c_inner, _ = _read_balanced(s, m_c.end() - 1, "(", ")")
                pt = resolve_base_point(c_inner)
                if pt:
                    named_pts[cname] = pt
        elif s.startswith(r"\node"):
            pos = 5
            n = len(s)
            opts_str, nm, at_inner, label_txt = "", "", "", ""
            while pos < n:
                while pos < n and s[pos].isspace():
                    pos += 1
                if pos >= n:
                    break
                if s[pos] == "[":
                    opts_str, pos = _read_balanced(s, pos, "[", "]")
                elif s[pos] == "(":
                    nm, pos = _read_balanced(s, pos, "(", ")")
                    nm = nm.strip()
                elif s.startswith("at", pos) and (pos + 2 < n and not s[pos + 2].isalnum()):
                    pos += 2
                    while pos < n and s[pos].isspace():
                        pos += 1
                    if pos < n and s[pos] == "(":
                        at_inner, pos = _read_balanced(s, pos, "(", ")")
                elif s[pos] == "{":
                    label_txt, pos = _read_balanced(s, pos, "{", "}")
                    break
                else:
                    pos += 1
            if at_inner:
                pt_px = resolve_coord(at_inner, (0.0, 0.0), 0)
                if pt_px is not None:
                    low_o = expand_node_opts(opts_str).lower()
                    kind, is_multi = _ct_kind(opts_str)
                    if "ground" in low_o or re.search(r"\bgnd\b", low_o):
                        sch.grounds.append(pt_px)
                        if nm:
                            named_pts[nm] = _inv_u(pt_px)
                    elif is_multi and (not nm or nm not in created_cids):
                        mr = re.search(r"rotate\s*=\s*(-?\d+(?:\.\d+)?)", low_o)
                        rot = float(mr.group(1)) if mr else 0.0
                        xs_m = -1.0 if "xscale=-1" in low_o.replace(" ", "") else 1.0
                        ys_m = -1.0 if "yscale=-1" in low_o.replace(" ", "") else 1.0
                        lab_m = re.search(r"\bl\s*=\s*(?:\$([^$]*)\$|\{([^}]*)\})", opts_str)
                        lab = (lab_m.group(1) or lab_m.group(2) or label_txt or nm) if lab_m else (label_txt or nm)
                        c = add_multi(sch, kind, pt_px, rot=rot, cid=nm, label=lab, xscale=xs_m, yscale=ys_m)
                        if nm:
                            comps_by_id[nm] = c
                            named_pts[nm] = _inv_u(pt_px)
                            created_cids.add(nm)
                    elif is_box_node_opts(opts_str) and (not nm or nm not in created_cids):
                        make_block_node(nm, pt_px, opts_str, label_txt)
                    else:
                        if nm:
                            named_pts[nm] = _inv_u(pt_px)
                        if label_txt.strip():
                            oy = -10.0
                            if "below" in low_o:
                                oy = 18.0
                            elif "above" in low_o:
                                oy = -14.0
                            sch.add_label((pt_px[0], pt_px[1] + oy), label_txt.strip(), size=12.5, pinned=True)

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
                        if b_lbl:
                            sch.labels.append(b_lbl)
            continue

        if not (s.startswith(r"\draw") or s.startswith(r"\path")):
            continue

        pos = 5
        n = len(s)
        while pos < n and s[pos].isspace():
            pos += 1
        draw_opts = ""
        if pos < n and s[pos] == "[":
            draw_opts, pos = _read_balanced(s, pos, "[", "]")
        style = _parse_draw_style(draw_opts)

        cur: Optional[Pt] = None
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
                p = resolve_coord(c_inner, cur or (0.0, 0.0), rel_mode)
                if p is None:
                    mode, to_spec = None, ""
                    pending_edge_nodes.clear()
                    continue

                if cur is not None and mode is not None:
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
                    elif mode == "wire":
                        w_obj = Wire(
                            [cur, p],
                            dashed=style["dashed"],
                            color=style["color"],
                            sw=style["sw"],
                            no_junction=bool(style["arrow_end"] or style["arrow_start"]),
                        )
                        sch.wires.append(w_obj)
                        drawn_wires_in_stmt.append(w_obj)
                        for eo, elbl in pending_edge_nodes:
                            place_edge_label(cur, p, eo, elbl)
                    elif mode in ("|-", "-|"):
                        mid = (cur[0], p[1]) if mode == "|-" else (p[0], cur[1])
                        w_obj = Wire(
                            [cur, mid, p],
                            dashed=style["dashed"],
                            color=style["color"],
                            sw=style["sw"],
                            no_junction=bool(style["arrow_end"] or style["arrow_start"]),
                        )
                        sch.wires.append(w_obj)
                        drawn_wires_in_stmt.append(w_obj)
                        for eo, elbl in pending_edge_nodes:
                            # اگر pos < 0.5 روی بازوی اول وگرنه روی بازوی دوم قرار می‌گیرد
                            m_p = re.search(r"pos\s*=\s*([0-9.]+)", eo.lower())
                            pv = float(m_p.group(1)) if m_p else 0.5
                            if pv <= 0.5:
                                place_edge_label(cur, mid, re.sub(r"pos\s*=\s*[0-9.]+", f"pos={pv * 2:.2f}", eo), elbl)
                            else:
                                place_edge_label(mid, p, re.sub(r"pos\s*=\s*[0-9.]+", f"pos={(pv - 0.5) * 2:.2f}", eo), elbl)
                    elif mode == "to":
                        tinfo = _parse_to_spec(to_spec)
                        seg_dash = style["dashed"] or tinfo["dashed"]
                        if tinfo["is_multi"]:
                            mid_pt = ((cur[0] + p[0]) / 2.0, (cur[1] + p[1]) / 2.0)
                            c = add_multi(sch, tinfo["kind"], mid_pt, label=tinfo["label"])
                            pa = min(c.pins.values(), key=lambda q: math.hypot(q[0] - cur[0], q[1] - cur[1]))
                            pb = min(c.pins.values(), key=lambda q: math.hypot(q[0] - p[0], q[1] - p[1]))
                            sch.add_wire([cur, pa], dashed=seg_dash, color=style["color"], sw=style["sw"])
                            sch.add_wire([pb, p], dashed=seg_dash, color=style["color"], sw=style["sw"])
                        else:
                            add_two_pin(
                                sch,
                                tinfo["kind"],
                                cur,
                                p,
                                label=tinfo["label"],
                                label_side=tinfo["label_side"],
                                dashed=seg_dash,
                                invert=tinfo["invert"],
                                mirror=tinfo["mirror"],
                                v_label=tinfo["v_label"],
                                v_side=tinfo["v_side"],
                                v_invert=tinfo["v_invert"],
                                i_label=tinfo["i_label"],
                                i_side=tinfo["i_side"],
                                i_invert=tinfo["i_invert"],
                                i_pos=tinfo["i_pos"],
                            )
                        if tinfo["start_dot"] and cur not in sch.dots:
                            sch.dots.append(cur)
                        if tinfo["end_dot"] and p not in sch.dots:
                            sch.dots.append(p)
                        if tinfo["start_open"] and cur not in sch.open_dots:
                            sch.open_dots.append(cur)
                        if tinfo["end_open"] and p not in sch.open_dots:
                            sch.open_dots.append(p)
                    mode, to_spec = None, ""
                    pending_edge_nodes.clear()

                if start_pt is None:
                    start_pt = p
                if rel_mode != 1 or cur is None:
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
            if re.match(r"to(?![A-Za-z0-9_])", s[pos:]):
                pos += 2
                while pos < n and s[pos].isspace():
                    pos += 1
                to_spec = ""
                if pos < n and s[pos] == "[":
                    to_spec, pos = _read_balanced(s, pos, "[", "]")
                mode = "to"
                continue
            if re.match(r"rectangle(?![A-Za-z0-9_])", s[pos:], re.I):
                mode = "rect"
                pos += 9
                continue
            if re.match(r"cycle(?![A-Za-z0-9_])", s[pos:], re.I):
                pos += 5
                if cur is not None and start_pt is not None and mode is not None:
                    w_obj = Wire([cur, start_pt], dashed=style["dashed"], color=style["color"], sw=style["sw"])
                    sch.wires.append(w_obj)
                    drawn_wires_in_stmt.append(w_obj)
                    cur = start_pt
                    mode = None
                continue

            # ۳. گرهٔ میانی `node[opts] (nm) {text}`
            if re.match(r"\\?node(?![A-Za-z0-9_])", s[pos:]):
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

                if mode in ("wire", "|-", "-|"):
                    # برچسب متصل به خطِ در حال رسم (مثل `-- node[above] {ورودی} (x,y)`)
                    pending_edge_nodes.append((n_opts, n_lbl))
                elif cur is not None:
                    low_o = expand_node_opts(n_opts).lower()
                    kind, is_multi = _ct_kind(n_opts)
                    if "ground" in low_o or re.search(r"\bgnd\b", low_o):
                        sch.grounds.append(cur)
                    elif is_multi:
                        if not n_id or n_id not in created_cids:
                            mr = re.search(r"rotate\s*=\s*(-?\d+(?:\.\d+)?)", low_o)
                            rot = float(mr.group(1)) if mr else 0.0
                            c = add_multi(sch, kind, cur, rot=rot, cid=n_id, label=n_lbl or n_id)
                            if n_id:
                                comps_by_id[n_id] = c
                                named_pts[n_id] = _inv_u(cur)
                                created_cids.add(n_id)
                    elif is_box_node_opts(n_opts):
                        if not n_id or n_id not in created_cids:
                            make_block_node(n_id, cur, n_opts, n_lbl)
                    elif n_lbl.strip():
                        oy = 18.0 if "below" in low_o else (-14.0 if "above" in low_o else -10.0)
                        ox = 12.0 if "right" in low_o else (-12.0 if "left" in low_o else 0.0)
                        anc = "start" if "right" in low_o else ("end" if "left" in low_o else "middle")
                        sch.add_label((cur[0] + ox, cur[1] + oy), n_lbl.strip(), size=12.0, anchor=anc, pinned=True)
                continue

            # ۴. مختصات نام‌دار میانی `coordinate (nm)`
            if re.match(r"coordinate(?![A-Za-z0-9_])", s[pos:]):
                pos += 10
                while pos < n and s[pos].isspace():
                    pos += 1
                if pos < n and s[pos] == "(":
                    cname, pos = _read_balanced(s, pos, "(", ")")
                    if cname.strip() and cur is not None:
                        named_pts[cname.strip()] = _inv_u(cur)
                continue

            pos += 1

        # اعمال پیکان‌های `\draw[->]` / `\draw[<-]` / `\draw[<->]` روی ابتدا و انتهای مسیر
        if drawn_wires_in_stmt:
            if style["arrow_start"]:
                drawn_wires_in_stmt[0].arrow_start = True
            if style["arrow_end"]:
                drawn_wires_in_stmt[-1].arrow_end = True

    if not sch.comps and not sch.blocks and not sch.wires and not sch.extra_svg:
        raise CircuitError("هیچ دستور \\draw/\\node قابل‌تجزیه‌ای در کد circuitikz/tikz یافت نشد")
    return sch


# ----------------------------------------------------------------------------
# ۱۳. موتور اختصاصی بلوک‌دیاگرام سیستمی، کنترلی و دیجیتال (blockdiag)
# ----------------------------------------------------------------------------
def _loads_tolerant_json(raw: str) -> Dict[str, Any]:
    """خواندن انعطاف‌پذیر JSON (حذف کامنت‌های // و کامای اضافی انتهایی)."""
    s = re.sub(r"//[^\n]*", "", raw or "")
    s = re.sub(r",\s*([}\]])", r"\1", s)
    return json.loads(s)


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
    if r == "direct" or (abs(p1[0] - p2[0]) < 1.5 and r == "auto") or (abs(p1[1] - p2[1]) < 1.5 and r == "auto"):
        pts = [p1, p2]
        mid = ((p1[0] + p2[0]) / 2.0, (p1[1] + p2[1]) / 2.0 - 10.0)
        return pts, mid, "middle"

    all_x0 = min((b.x for b in blocks), default=min(p1[0], p2[0]))
    all_x1 = max((b.x + b.w for b in blocks), default=max(p1[0], p2[0]))
    all_y0 = min((b.y for b in blocks), default=min(p1[1], p2[1]))
    all_y1 = max((b.y + b.h for b in blocks), default=max(p1[1], p2[1]))

    if r == "auto":
        if side1 in ("east", "right", "e") and side2 in ("east", "right", "e"):
            r = "right"
        elif side1 in ("west", "left", "w") and side2 in ("west", "left", "w"):
            r = "left"
        elif side1 in ("north", "top", "n") and side2 in ("north", "top", "n"):
            r = "top"
        elif side1 in ("south", "bottom", "s") and side2 in ("south", "bottom", "s"):
            r = "bottom"

    if r == "right":
        rx = max(p1[0], p2[0], all_x1) + margin
        pts = [p1, (rx, p1[1]), (rx, p2[1]), p2]
        return pts, (rx + 12.0, (p1[1] + p2[1]) / 2.0 + 4.0), "start"

    if r == "left":
        lx = min(p1[0], p2[0], all_x0) - margin
        pts = [p1, (lx, p1[1]), (lx, p2[1]), p2]
        return pts, (lx - 12.0, (p1[1] + p2[1]) / 2.0 + 4.0), "end"

    if r == "top":
        ty = min(p1[1], p2[1], all_y0) - margin
        pts = [p1, (p1[0], ty), (p2[0], ty), p2]
        return pts, ((p1[0] + p2[0]) / 2.0, ty - 12.0), "middle"

    if r == "bottom":
        by = max(p1[1], p2[1], all_y1) + margin
        pts = [p1, (p1[0], by), (p2[0], by), p2]
        return pts, ((p1[0] + p2[0]) / 2.0, by + 20.0), "middle"

    # حالت پیش‌فرض L یا Z
    if side1 in ("east", "right", "e", "west", "left", "w") and side2 in ("north", "top", "n", "south", "bottom", "s"):
        pts = [p1, (p2[0], p1[1]), p2]
        return pts, ((p1[0] + p2[0]) / 2.0, p1[1] - 12.0), "middle"
    if side1 in ("north", "top", "n", "south", "bottom", "s") and side2 in ("east", "right", "e", "west", "left", "w"):
        pts = [p1, (p1[0], p2[1]), p2]
        return pts, (p1[0] + 10.0, (p1[1] + p2[1]) / 2.0), "start"
    mx = (p1[0] + p2[0]) / 2.0
    pts = [p1, (mx, p1[1]), (mx, p2[1]), p2]
    return pts, (mx, (p1[1] + p2[1]) / 2.0 - 10.0), "middle"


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
        parts = ref.strip().split(":")
        base = parts[0].strip()
        off = float(parts[1]) if len(parts) > 1 and re.fullmatch(r"[+-]?\d*\.?\d+", parts[1].strip()) else 0.0
        if "." in base:
            nid, side = base.split(".", 1)
            nid, side = nid.strip(), side.strip().lower()
        else:
            nid, side = base, default_side
        if nid in blocks:
            return blocks[nid].anchor(side, off), side
        if nid in sums:
            pt = sums[nid].pins.get(side) or sums[nid].pins.get(side[0].upper()) or sums[nid].pins["W"]
            return pt, side
        raise CircuitError(f"بلوک یا گره «{nid}» در blockdiag تعریف نشده است")

    def add_external_stub(port_ref: str, label: str, incoming: bool, default_side: str, stub_len: float = 82.0, bus: str = ""):
        pt, side = resolve_port(port_ref, default_side=default_side)
        dirs = {
            "west": (-1.0, 0.0), "left": (-1.0, 0.0), "w": (-1.0, 0.0),
            "east": (1.0, 0.0), "right": (1.0, 0.0), "e": (1.0, 0.0),
            "north": (0.0, -1.0), "top": (0.0, -1.0), "n": (0.0, -1.0),
            "south": (0.0, 1.0), "bottom": (0.0, 1.0), "s": (0.0, 1.0),
        }
        dx, dy = dirs.get(side, (-1.0, 0.0) if incoming else (1.0, 0.0))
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

    # ---- حالت JSON ----
    if raw.startswith("{"):
        spec = _loads_tolerant_json(raw)
        sch.title = str(spec.get("title", ""))
        for b in (spec.get("boxes") or spec.get("blocks") or []):
            cid = str(b["id"])
            txt = str(b.get("text") or b.get("label") or cid)
            est_w, est_h = _estimate_label_size(txt, 13.0)
            bw = float(b.get("w") or max(est_w + 38.0, 150.0))
            bh = float(b.get("h") or max(est_h + 24.0, 62.0))
            at = b.get("at") or [0.0, 0.0]
            cx, cy = float(at[0]) * grid_x, -float(at[1]) * grid_y
            fill, stroke = _parse_box_theme(str(b.get("color", "blue")))
            bx = BlockBox(cid=cid, x=cx - bw / 2.0, y=cy - bh / 2.0, w=bw, h=bh, text=txt, fill=fill, stroke=stroke)
            sch.blocks.append(bx)
            blocks[cid] = bx
        for sm in (spec.get("sums") or []):
            cid = str(sm["id"])
            at = sm.get("at") or [0.0, 0.0]
            c = add_multi(sch, "SUM", (float(at[0]) * grid_x, -float(at[1]) * grid_y), cid=cid)
            sums[cid] = c
        for inp in (spec.get("inputs") or []):
            add_external_stub(str(inp["to"]), str(inp.get("label", "")), True, "west", bus=str(inp.get("bus", "")))
        for outp in (spec.get("outputs") or []):
            add_external_stub(str(outp["from"]), str(outp.get("label", "")), False, "east", bus=str(outp.get("bus", "")))
        for clk in (spec.get("clocks") or []):
            add_external_stub(str(clk["to"]), str(clk.get("label", "Clock")), True, "south", stub_len=56.0)
        for cn in (spec.get("connections") or []):
            p1, s1 = resolve_port(str(cn["from"]), "east")
            p2, s2 = resolve_port(str(cn["to"]), "west")
            pts, lpt, lanc = _route_block_connection(p1, s1, p2, s2, sch.blocks, route=str(cn.get("route", "auto")))
            sch.add_wire(pts, arrow_end=True, dashed=bool(cn.get("dashed", False)), bus_width=str(cn.get("bus", "")), no_junction=True)
            if cn.get("label"):
                sch.add_label(lpt, str(cn["label"]), size=11.5, anchor=lanc, bg="#ffffff", pinned=True)
        if not sch.blocks and not sums:
            raise CircuitError("بلوک blockdiag هیچ جعبه‌ای ندارد")
        return sch

    # ---- حالت DSL متنی ساده ----
    auto_row = 0.0
    for raw_ln in raw.splitlines():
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
            est_w, est_h = _estimate_label_size(txt, 13.0)
            bw = max(est_w + 40.0, 170.0)
            bh = max(est_h + 24.0, 62.0)
            m_w = re.search(r"\bw\s*=\s*([0-9.]+)", meta, re.I)
            m_h = re.search(r"\bh\s*=\s*([0-9.]+)", meta, re.I)
            if m_w:
                bw = float(m_w.group(1))
            if m_h:
                bh = float(m_h.group(1))
            m_at = re.search(r"at\s*\(\s*([+-]?\d*\.?\d+)\s*,\s*([+-]?\d*\.?\d+)\s*\)", meta, re.I)
            if m_at:
                cx, cy = float(m_at.group(1)) * grid_x, -float(m_at.group(2)) * grid_y
            else:
                cx, cy = 0.0, auto_row * 130.0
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
            m_at = re.search(r"at\s*\(\s*([+-]?\d*\.?\d+)\s*,\s*([+-]?\d*\.?\d+)\s*\)", meta, re.I)
            cx, cy = (float(m_at.group(1)) * grid_x, -float(m_at.group(2)) * grid_y) if m_at else (0.0, 0.0)
            sums[cid] = add_multi(sch, "SUM", (cx, cy), cid=cid)
            continue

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
        m_cn = re.match(r"^(?:connect\s+)?([^\s]+)\s*->\s*([^\s:\[]+)(.*)$", s, re.I)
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
            p1, s1 = resolve_port(src_ref, "east")
            p2, s2 = resolve_port(dst_ref, "west")
            pts, lpt, lanc = _route_block_connection(p1, s1, p2, s2, sch.blocks, route=route)
            sch.add_wire(pts, arrow_end=True, dashed=dashed, bus_width=m_bus.group(1) if m_bus else "", no_junction=True)
            if lbl:
                sch.add_label(lpt, lbl, size=11.5, anchor=lanc, bg="#ffffff", pinned=True)
            continue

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
        return m_sl.group(1).strip(), m_sl.group(2).strip()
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
    if is_feedback or sp[0] >= ep[0] - 8.0:
        out_x = sp[0] + 22.0 + (fb_idx % 5) * 11.0
        in_x = ep[0] - 24.0 - (fb_idx % 5) * 11.0
        use_top = (sp[1] + ep[1]) / 2.0 < (global_y0 + global_y1) / 2.0 - 15.0
        y_chan = (global_y0 - 34.0 - fb_idx * 16.0) if use_top else (global_y1 + 34.0 + fb_idx * 16.0)
        return [sp, (out_x, sp[1]), (out_x, y_chan), (in_x, y_chan), (in_x, ep[1]), ep]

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
    return [sp, (out_x, sp[1]), (out_x, yc_safe), (in_x, yc_safe), (in_x, ep[1]), ep]


def parse_logic(text: str) -> Schematic:
    """
    پارسر ارتقایافتهٔ مدارهای منطقی (نسخه 4.0):
      - پشتیبانی کامل از حلقه‌های بازخورد (SR Latch، شمارنده‌های بازخوردی، مدارهای ترتیبی)
      - پشتیبانی از باس‌های چندبیتی (`A/8`، `DATA[7:0]`)
      - پشتیبانی از آرگومان‌های نام‌دار (`DFF(D=X, CLK=CLK, RST_N=1)`) و موقعیتی
      - مسیریابی عمودبرهم بدون عبور از روی بدنهٔ گیت‌های میانی
    """
    sch = Schematic()
    inputs: List[str] = []
    outputs: List[str] = []
    bus_widths: Dict[str, str] = {}
    stmts: List[Dict[str, Any]] = []
    flat_counter = [0]

    for line in (text or "").splitlines():
        s = line.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue
        s = s.split("#")[0].strip()
        if not s:
            continue
        m_t = re.match(r"^title\s*[:=]\s*(.+)$", s, re.I)
        if m_t:
            sch.title = m_t.group(1).strip()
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
                base, bw = _split_bus_token(tok)
                if base not in inputs:
                    inputs.append(base)
                if bw:
                    bus_widths[base] = bw
            continue

        m_out = re.match(r"^OUT(?:PUT)?\s+(.+)$", s, re.I)
        if m_out:
            for raw_tok in m_out.group(1).split(","):
                tok = raw_tok.strip()
                if not tok:
                    continue
                base, bw = _split_bus_token(tok)
                if base not in outputs:
                    outputs.append(base)
                if bw:
                    bus_widths[base] = bw
            continue

        m_eq = re.match(r"^([A-Za-z_][\w'\[\]:/]*(?:\s*,\s*[A-Za-z_][\w'\[\]:/]*)*)\s*=\s*(.+)$", s)
        if m_eq:
            lhs: List[str] = []
            for raw_l in m_eq.group(1).split(","):
                base, bw = _split_bus_token(raw_l.strip())
                lhs.append(base)
                if bw:
                    bus_widths[base] = bw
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
        base, bw = _split_bus_token(s)
        if bw and base not in bus_widths:
            bus_widths[base] = bw
        return pin_ov, base, bw

    def tok_kind(t: str) -> Tuple[str, Any]:
        if "." in t:
            a, b = t.split(".", 1)
            return "pin", (a.strip(), b.strip())
        if t.upper() in ("0", "1", "GND", "VCC", "VDD", "HIGH", "LOW"):
            return "const", t
        return "sig", t

    parsed_stmts: List[Dict[str, Any]] = []
    defined_sigs: Set[str] = set(inputs)
    defined_cids: Set[str] = set()

    for st in stmts:
        mfun = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\s*\((.*)\)$", st["rhs"], re.S)
        if mfun:
            fname = mfun.group(1).upper()
            raw_args = [a.strip() for a in mfun.group(2).split(",") if a.strip()]
        else:
            fname = "BUF"
            raw_args = [st["rhs"].strip()]
        bindings = [split_arg_binding(a) for a in raw_args]
        cid = st["lhs"][0]
        defined_cids.add(cid)
        for o in st["lhs"]:
            defined_sigs.add(o)
        parsed_stmts.append({
            "fname": fname,
            "bindings": bindings,
            "outs": st["lhs"],
            "at": st["at"],
            "id": cid,
        })

    for ps in parsed_stmts:
        for _, base_tok, _ in ps["bindings"]:
            k, v = tok_kind(base_tok)
            if k == "sig" and v not in defined_sigs:
                raise CircuitError(f"سیگنال تعریف‌نشده در DSL منطقی: «{v}»")
            if k == "pin" and v[0] not in defined_cids:
                raise CircuitError(f"بلوک تعریف‌نشده در DSL منطقی: «{v[0]}»")

    sig_rank: Dict[str, int] = {inp: 0 for inp in inputs}
    placed: Dict[str, Dict[str, Any]] = {}
    order: List[Dict[str, Any]] = []
    pending = list(parsed_stmts)

    def dep_rank(base_tok: str) -> Optional[int]:
        k, v = tok_kind(base_tok)
        if k == "const":
            return 0
        if k == "sig":
            return sig_rank.get(v)
        if k == "pin":
            rec = placed.get(v[0])
            return rec["rank"] if rec is not None else None
        return 0

    while pending:
        progressed = False
        nxt: List[Dict[str, Any]] = []
        for ps in pending:
            ranks = [dep_rank(b[1]) for b in ps["bindings"]]
            if all(r is not None for r in ranks):
                r_val = max((r + 1 for r in ranks if r is not None), default=1)
                rec = dict(ps)
                rec["rank"] = max(1, r_val)
                order.append(rec)
                placed[rec["id"]] = rec
                for o in rec["outs"]:
                    sig_rank[o] = rec["rank"]
                progressed = True
            else:
                nxt.append(ps)
        pending = nxt

        if not progressed and pending:
            def _cycle_seed_key(ps: Dict[str, Any]) -> Tuple[int, int]:
                is_seq = 0 if ps["fname"] in _SEQ_LOGIC_ICS else 1
                known_cnt = sum(1 for b in ps["bindings"] if dep_rank(b[1]) is not None)
                return (is_seq, -known_cnt)

            best_idx = min(range(len(pending)), key=lambda idx: _cycle_seed_key(pending[idx]))
            chosen = pending.pop(best_idx)
            known_r = [dep_rank(b[1]) for b in chosen["bindings"] if dep_rank(b[1]) is not None]
            r_val = max((r + 1 for r in known_r), default=1)
            rec = dict(chosen)
            rec["rank"] = max(1, r_val)
            order.append(rec)
            placed[rec["id"]] = rec
            for o in rec["outs"]:
                sig_rank[o] = rec["rank"]

    cols: Dict[int, List[Dict[str, Any]]] = {}
    for rec in order:
        cols.setdefault(rec["rank"], []).append(rec)

    X_STEP, Y_STEP = 235.0, 138.0
    for r in sorted(cols):
        lst = cols[r]
        for i, rec in enumerate(lst):
            rec["pos"] = (
                (rec["at"][0] * X_STEP, -rec["at"][1] * Y_STEP)
                if rec["at"]
                else (r * X_STEP, (i - (len(lst) - 1) / 2.0) * Y_STEP)
            )

    in_y = {name: (-95.0, (i - (len(inputs) - 1) / 2.0) * 68.0) for i, name in enumerate(inputs)}
    all_r = max((rec["rank"] for rec in order), default=1)
    out_y = {name: (all_r * X_STEP + 145.0, (i - (len(outputs) - 1) / 2.0) * 68.0) for i, name in enumerate(outputs)}

    sig_pt: Dict[str, Pt] = {}
    sig_owner_idx: Dict[str, int] = {}
    comp_bboxes: List[Tuple[float, float, float, float]] = []

    for rec_idx, rec in enumerate(order):
        fn = rec["fname"]
        bindings = rec["bindings"]
        nin = len(bindings)
        if fn in GATE_SHAPES:
            c = add_multi(sch, fn, rec["pos"], cid=rec["id"], nin=max(nin, 1))
            left_pins = [p for p in c.pins if p.startswith("in") and p != "in"] or ["in"]
            right_pins = ["out"]
        elif fn in IC_DEFS:
            c = add_multi(sch, fn, rec["pos"], cid=rec["id"])
            left_pins = list(IC_DEFS[fn][1]) + list(IC_DEFS[fn][3]) + list(IC_DEFS[fn][4])
            right_pins = list(IC_DEFS[fn][2])
        else:
            p_left = [b[0] if b[0] else f"I{k + 1}" for k, b in enumerate(bindings)] or ["IN"]
            p_right = list(rec["outs"])
            c = add_multi(sch, "IC", rec["pos"], cid=rec["id"], title=fn, pins_left=p_left, pins_right=p_right)
            left_pins = p_left
            right_pins = p_right

        rec["comp"] = c
        rec["comp_idx"] = rec_idx
        comp_bboxes.append(c.bbox)

        pin_args: List[Tuple[str, str]] = []
        used_pos = 0
        for pin_ov, base_tok, _ in bindings:
            if pin_ov and pin_ov in c.pins:
                tp = pin_ov
            elif pin_ov and pin_ov.upper() in c.pins:
                tp = pin_ov.upper()
            else:
                tp = left_pins[used_pos] if used_pos < len(left_pins) else f"in{used_pos + 1}"
                used_pos += 1
            pin_args.append((tp, base_tok))
        rec["pin_args"] = pin_args

        for k, o in enumerate(rec["outs"]):
            pn = right_pins[k] if k < len(right_pins) else "out"
            sig_pt[o] = c.pins.get(pn, rec["pos"])
            sig_owner_idx[o] = rec_idx

    all_y0 = min((b[1] for b in comp_bboxes), default=-60.0)
    all_y1 = max((b[3] for b in comp_bboxes), default=60.0)

    def src_info(tok: str) -> Tuple[Optional[Pt], Optional[int], int]:
        k, v = tok_kind(tok)
        if k == "sig":
            if v in sig_pt:
                owner = sig_owner_idx[v]
                return sig_pt[v], owner, order[owner]["rank"]
            return None, None, 0
        if k == "pin":
            rec = placed.get(v[0])
            if rec and "comp" in rec:
                pt = rec["comp"].pins.get(v[1]) or rec["comp"].pins.get(v[1].upper())
                return pt, rec["comp_idx"], rec["rank"]
        return None, None, 0

    track_idx = 0
    fb_idx = 0

    for rec in order:
        c = rec["comp"]
        dst_idx = rec["comp_idx"]
        dst_rank = rec["rank"]
        for tp, a in rec["pin_args"]:
            if tp not in c.pins:
                continue
            ep = c.pins[tp]
            k, v = tok_kind(a)
            if k == "const":
                sch.add_wire([(ep[0] - 20.0, ep[1]), ep])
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
            )
            if is_fb:
                fb_idx += 1
            else:
                track_idx += 1

    for idx_i, (name, p) in enumerate(in_y.items()):
        bw = bus_widths.get(name, "")
        targets = [
            (rec["comp"].pins[tp], rec["comp_idx"])
            for rec in order
            for tp, a in rec["pin_args"]
            if tok_kind(a) == ("sig", name) and tp in rec["comp"].pins
        ]
        lbl_txt = f"{name}[{bw}]" if bw else name
        sch.add_label((p[0] - 14.0, p[1] + 4.0), lbl_txt, size=12.0, anchor="end", pinned=True)
        if not targets:
            continue
        hubx = p[0] + 36.0 + idx_i * 14.0
        if len(targets) == 1 and abs(targets[0][0][1] - p[1]) < 1.5 and not _seg_hits_any_bbox(p, targets[0][0], comp_bboxes, {targets[0][1]}):
            sch.add_wire([p, targets[0][0]], sw=3.0 if bw else 2.2, bus_width=bw)
        else:
            sch.add_wire([p, (hubx, p[1])], sw=3.0 if bw else 2.2, bus_width=bw)
            for t_pt, t_idx in targets:
                sub_path = _route_logic_wire((hubx, p[1]), t_pt, comp_bboxes, {t_idx}, False, track_idx, fb_idx, all_y0, all_y1)
                sch.add_wire(sub_path, sw=3.0 if bw else 2.2)
                track_idx += 1

    for name, p in out_y.items():
        bw = bus_widths.get(name, "")
        sp, src_idx, _ = src_info(name)
        if sp is None and name in in_y:
            sp, src_idx = in_y[name], None
        if sp is not None:
            ignore = {src_idx} if src_idx is not None else set()
            path = _route_logic_wire(sp, p, comp_bboxes, ignore, False, track_idx, fb_idx, all_y0, all_y1)
            sch.add_wire(path, sw=3.0 if bw else 2.2, arrow_end=True, bus_width=bw, no_junction=True)
            track_idx += 1
        lbl_txt = f"{name}[{bw}]" if bw else name
        sch.add_label((p[0] + 14.0, p[1] + 4.0), lbl_txt, size=12.0, anchor="start", pinned=True)

    return sch


# ----------------------------------------------------------------------------
# ۱۵. پارسر ارتقایافتهٔ SPICE Netlist (ادامهٔ خط +، .model، منابع ۴گرهی، ترانس K و زمین بدون برخورد)
# ----------------------------------------------------------------------------
SPICE_TWO: Dict[str, str] = {
    "R": "R", "C": "C", "L": "L", "D": "D", "V": "V", "I": "I",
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


def _merge_spice_lines(netlist: str) -> List[str]:
    """ادغام خطوط ادامه‌دار SPICE (شروع‌شده با `+`) و حذف توضیحات `*` و `;`."""
    merged: List[str] = []
    for raw in (netlist or "").splitlines():
        s = raw.strip()
        if not s or s.startswith("*") or s.startswith(";"):
            continue
        if ";" in s:
            s = s.split(";", 1)[0].strip()
        if not s:
            continue
        if s.startswith("+") and merged:
            merged[-1] = merged[-1] + " " + s[1:].strip()
        else:
            merged.append(s)
    return merged


def _spice_split_tokens(line: str) -> List[str]:
    """توکن‌ایز خط SPICE با حفظ پرانتزها مانند `SIN(0 10 1k)` به‌عنوان یک توکن."""
    toks: List[str] = []
    buf: List[str] = []
    depth = 0
    for ch in line:
        if ch == "(":
            depth += 1
            buf.append(ch)
        elif ch == ")":
            depth = max(0, depth - 1)
            buf.append(ch)
        elif ch.isspace() and depth == 0:
            if buf:
                toks.append("".join(buf))
                buf.clear()
        else:
            buf.append(ch)
    if buf:
        toks.append("".join(buf))
    return toks


def parse_spice(netlist: str) -> Schematic:
    """
    پارسر ارتقایافتهٔ SPICE Netlist (نسخه 4.0):
      - پشتیبانی از ادامهٔ خط با `+` و دستورات `.model`
      - تشخیص خودکار قطبیت `PNP`/`PMOS`/`PJFET` و دیودهای `ZENER`/`LED`/`SCHOTTKY`
      - پشتیبانی دقیق از منابع وابستهٔ ۴گرهی (`E`, `G`) و جریان-کنترل (`H`, `F`)
      - پشتیبانی از ترانسفورماتور و کوپلاژ مغناطیسی (`K1 L1 L2 0.99`)
      - جانمایی هوشمند نماد زمین بدون برخورد با بدنهٔ قطعات
    """
    sch = Schematic()
    lines = _merge_spice_lines(netlist)
    models: Dict[str, str] = {}
    couplings: List[Tuple[str, str, str]] = []
    items: List[Dict[str, Any]] = []

    for idx_ln, s in enumerate(lines):
        if s.startswith("."):
            m_mod = re.match(r"^\.model\s+(\S+)\s+([A-Za-z0-9_]+)", s, re.I)
            if m_mod:
                models[m_mod.group(1).lower()] = m_mod.group(2).upper()
            continue

        parts = _spice_split_tokens(s)
        if len(parts) < 3:
            if idx_ln == 0 and not sch.title:
                sch.title = s
            continue

        name = parts[0]
        letter = name[0].upper()
        rest = parts[1:]

        if letter == "K" and len(rest) >= 3:
            couplings.append((rest[0].upper(), rest[1].upper(), rest[-1]))
            continue

        nodes: List[str] = []
        value = ""
        kind = "R"

        if letter in SPICE_CTRL4:
            if len(rest) >= 5:
                nodes = [rest[0], rest[1]]
                nc_p, nc_m = rest[2], rest[3]
                gain = " ".join(rest[4:])
                kind = SPICE_CTRL4[letter]
                value = f"{gain}·V({nc_p},{nc_m})"
            else:
                nodes = rest[:2]
                kind = SPICE_CTRL4[letter]
                value = " ".join(rest[2:])
        elif letter in SPICE_CTRL_I:
            if letter == "F" and not (len(rest) >= 4 and rest[2].upper().startswith("V")):
                nodes = rest[:2]
                kind = "FUSE"
                value = " ".join(rest[2:])
            else:
                nodes = rest[:2]
                kind = SPICE_CTRL_I[letter]
                vref = rest[2] if len(rest) >= 3 else "V?"
                gain = " ".join(rest[3:]) if len(rest) >= 4 else "1"
                value = f"{gain}·I({vref})"
        elif letter in SPICE_TWO:
            nodes = rest[:2]
            value = " ".join(rest[2:]) if len(rest) >= 3 else ""
            kind = SPICE_TWO[letter]
            if letter == "V":
                if re.search(r"\b(SIN|AC)\b", s, re.I):
                    kind = "AC"
                elif re.search(r"\b(PULSE|SQUARE)\b", s, re.I):
                    kind = "PULSE"
            elif letter == "D":
                m_type = models.get((rest[2] if len(rest) >= 3 else "").lower(), "")
                if re.search(r"\b(ZENER|BZX|1N47)\b", s, re.I) or "ZENER" in m_type:
                    kind = "ZENER"
                elif re.search(r"\b(LED)\b", s, re.I) or "LED" in m_type:
                    kind = "LED"
                elif re.search(r"\b(SCHOTTKY|1N5819|BAT\d+)\b", s, re.I):
                    kind = "SCHOTTKY"
        elif letter in SPICE_MULTI:
            default_kind, pnames = SPICE_MULTI[letter]
            npins = len(pnames)
            if letter == "M" and len(rest) >= 5 and (
                rest[4].lower() in models or _PMOS_HINTS.search(rest[4]) or re.search(r"nmos|nfet|irf|2n7000|bs170", rest[4], re.I)
            ):
                nodes = rest[:3]
                model_tok = rest[4]
                value = " ".join(rest[4:])
            else:
                nodes = rest[:npins]
                model_tok = rest[npins] if len(rest) > npins else ""
                value = " ".join(rest[npins:]) if len(rest) > npins else ""

            m_type = models.get(model_tok.lower(), "")
            kind = default_kind
            if letter == "Q" and (m_type == "PNP" or _PNP_HINTS.search(s)):
                kind = "PNP"
            elif letter == "M" and (m_type == "PMOS" or _PMOS_HINTS.search(s)):
                kind = "PMOS"
            elif letter == "J" and (m_type == "PJFET" or _PJFET_HINTS.search(s)):
                kind = "PJFET"
        else:
            if idx_ln == 0 and not sch.title:
                sch.title = s
            continue

        items.append({"kind": kind, "cid": name, "value": value, "nodes": nodes, "letter": letter})

    if not items:
        raise CircuitError("نت‌لیست SPICE خالی یا نامعتبر است")

    nets_of: Dict[str, List[str]] = {}
    for it in items:
        for nd in it["nodes"]:
            nets_of.setdefault(nd, []).append(it["cid"])

    src_net = next((it["nodes"][0] for it in items if it["letter"] in ("V", "I")), items[0]["nodes"][0])
    rank: Dict[str, int] = {src_net: 0}
    frontier = [src_net]
    while frontier:
        nf = []
        for nd in frontier:
            for cid in nets_of.get(nd, []):
                it = next(i for i in items if i["cid"] == cid)
                for m_nd in it["nodes"]:
                    if m_nd not in rank:
                        rank[m_nd] = rank[nd] + 1
                        nf.append(m_nd)
        frontier = nf
    for nd in nets_of:
        rank.setdefault(nd, max(rank.values(), default=0) + 1)

    coupled_secondaries: Dict[str, Tuple[str, str]] = {}
    coupled_primaries: Set[str] = set()
    for l1, l2, kval in couplings:
        coupled_secondaries[l2] = (l1, kval)
        coupled_primaries.add(l1)

    for it in items:
        ra, rb = rank.get(it["nodes"][0], 0), rank.get(it["nodes"][-1], 0)
        it["col"] = (ra + rb) / 2.0
        cid_u = it["cid"].upper()
        it["vert"] = (ra == rb) or (cid_u in coupled_primaries) or (cid_u in coupled_secondaries)

    cols: Dict[float, List[Dict[str, Any]]] = {}
    for it in items:
        if it["cid"].upper() in coupled_secondaries:
            continue
        cols.setdefault(it["col"], []).append(it)

    X_SP, Y_SP = 200.0, 140.0
    pos: Dict[str, Pt] = {}
    for col in sorted(cols):
        lst = sorted(cols[col], key=lambda i: (rank.get(i["nodes"][0], 0), i["cid"]))
        for r_i, it in enumerate(lst):
            pos[it["cid"]] = (col * X_SP, (r_i - (len(lst) - 1) / 2.0) * Y_SP)

    item_by_u = {it["cid"].upper(): it for it in items}
    for l2_u, (l1_u, _) in coupled_secondaries.items():
        if l1_u in item_by_u and l2_u in item_by_u:
            p_l1 = pos[item_by_u[l1_u]["cid"]]
            pos[item_by_u[l2_u]["cid"]] = (p_l1[0] + 72.0, p_l1[1])
        elif l2_u in item_by_u:
            pos[item_by_u[l2_u]["cid"]] = (X_SP, 0.0)

    nets: Dict[str, List[Tuple[Pt, str, str]]] = {}
    comp_by_u: Dict[str, Comp] = {}

    for it in items:
        cx, cy = pos[it["cid"]]
        if it["letter"] in SPICE_MULTI:
            _, pnames = SPICE_MULTI[it["letter"]]
            c = add_multi(sch, it["kind"], (cx, cy), cid=it["cid"], label=it["cid"], value=it["value"])
            comp_by_u[it["cid"].upper()] = c
            for pname, nd in zip(pnames, it["nodes"]):
                nets.setdefault(nd, []).append((c.pins[pname], it["cid"], pname))
        else:
            p1, p2 = ((cx, cy - 48.0), (cx, cy + 48.0)) if it["vert"] else ((cx - 56.0, cy), (cx + 56.0, cy))
            is_sec = it["cid"].upper() in coupled_secondaries
            is_pri = it["cid"].upper() in coupled_primaries
            c = add_two_pin(
                sch,
                it["kind"],
                p1,
                p2,
                cid=it["cid"],
                label=it["cid"],
                value=it["value"],
                label_side=(-1 if is_pri else 1),
                mirror=is_sec,
            )
            comp_by_u[it["cid"].upper()] = c
            nets.setdefault(it["nodes"][0], []).append((p1, it["cid"], "1"))
            if len(it["nodes"]) > 1:
                nets.setdefault(it["nodes"][1], []).append((p2, it["cid"], "2"))

    for l1_u, l2_u, kval in couplings:
        if l1_u in comp_by_u and l2_u in comp_by_u:
            c1, c2 = comp_by_u[l1_u], comp_by_u[l2_u]
            mx = (c1.pins["a"][0] + c2.pins["a"][0]) / 2.0
            y_top = min(c1.pins["a"][1], c2.pins["a"][1]) + 14.0
            y_bot = max(c1.pins["b"][1], c2.pins["b"][1]) - 14.0
            core_svg = Svg(10, 10)
            core_svg.line(mx - 3.5, y_top, mx - 3.5, y_bot, sw=2.0)
            core_svg.line(mx + 3.5, y_top, mx + 3.5, y_bot, sw=2.0)
            core_svg.circle(c1.pins["a"][0] - 10.0, y_top + 4.0, 2.5, fill=INK, stroke=INK, sw=1)
            core_svg.circle(c2.pins["a"][0] + 10.0, y_top + 4.0, 2.5, fill=INK, stroke=INK, sw=1)
            sch.extra_svg.extend(core_svg.body)
            sch.add_label((mx, y_top - 14.0), f"k = {kval}", size=10.5, fill="#1e3a8a", pinned=True)

    segs: List[Tuple[Pt, Pt, str]] = []

    def _d_ps(p: Pt, a: Pt, b: Pt) -> float:
        vx, vy = b[0] - a[0], b[1] - a[1]
        L = vx * vx + vy * vy
        t = 0.0 if L < 1e-9 else clamp(((p[0] - a[0]) * vx + (p[1] - a[1]) * vy) / L, 0.0, 1.0)
        return math.hypot(p[0] - (a[0] + vx * t), p[1] - (a[1] + vy * t))

    def _hits(a: Pt, b: Pt, node: str) -> bool:
        for c in sch.comps:
            x0, y0, x1, y1 = c.bbox
            for t in (0.2, 0.4, 0.6, 0.8):
                qx, qy = a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t
                if x0 - 4.0 < qx < x1 + 4.0 and y0 - 4.0 < qy < y1 + 4.0:
                    return True
        for p, q, nd in segs:
            if nd == node:
                continue
            for t in (0.2, 0.5, 0.8):
                if _d_ps((a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t), p, q) < 6.0:
                    return True
        return False

    def _route(a: Pt, b: Pt, node: str) -> List[Pt]:
        cands = [[a, (b[0], a[1]), b], [a, (a[0], b[1]), b]]
        for s_off in (38, -38, 68, -68, 105, -105):
            cands.append([a, (a[0] + s_off, a[1]), (a[0] + s_off, b[1]), b])
            cands.append([a, (a[0], a[1] + s_off), (b[0], a[1] + s_off), b])
        best, best_key = None, None
        for cand in cands:
            crosses = sum(1 for k in range(len(cand) - 1) if _hits(cand[k], cand[k + 1], node))
            length = sum(
                abs(cand[k + 1][0] - cand[k][0]) + abs(cand[k + 1][1] - cand[k][1])
                for k in range(len(cand) - 1)
            )
            key = (crosses, length, len(cand))
            if best_key is None or key < best_key:
                best, best_key = cand, key
        return best or [a, b]

    def _emit(path: List[Pt], node: str) -> None:
        sch.add_wire(path)
        for k in range(len(path) - 1):
            segs.append((path[k], path[k + 1], node))

    def _ground_spot_free(q: Pt) -> bool:
        gx, gy = q
        for c in sch.comps:
            x0, y0, x1, y1 = c.bbox
            if x0 - 6.0 < gx + 15.0 and gx - 15.0 < x1 + 6.0 and y0 - 6.0 < gy + 24.0 and gy - 4.0 < y1 + 6.0:
                return False
        for a, b, nd in segs:
            if nd in ("0", "gnd", "GND"):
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
            hub = (hx, hy)
            for p, _, _ in pts:
                if abs(p[0] - hub[0]) < 1.0 and abs(p[1] - hub[1]) < 1.0:
                    continue
                _emit(_route(p, hub, node), node)
        else:
            hub = pts[0][0]

        if node in ("0", "gnd", "GND"):
            anchor_g = max((p for p, _, _ in pts), key=lambda q: q[1])
            gp: Optional[Pt] = None
            for dx, dy in ((0.0, 28.0), (0.0, 48.0), (-42.0, 28.0), (42.0, 28.0), (0.0, 70.0)):
                cand_g = (anchor_g[0] + dx, anchor_g[1] + dy)
                if _ground_spot_free(cand_g):
                    gp = cand_g
                    break
            if gp is None:
                gp = (anchor_g[0], max(anchor_g[1] + 28.0, max_comp_y + 24.0))
            if abs(gp[0] - anchor_g[0]) > 1.0:
                _emit([anchor_g, (gp[0], anchor_g[1]), gp], node)
            else:
                _emit([anchor_g, gp], node)
            sch.grounds.append(gp)

    return sch


# ----------------------------------------------------------------------------
# ۱۶. پارسر ارتقایافتهٔ نردبان کنترل صنعتی NEMA/IEC (parse_ladder)
# ----------------------------------------------------------------------------
def parse_ladder(code: str) -> Schematic:
    """
    سینتکس نردبانی کنترل صنعتی NEMA/IEC (نسخه 4.0):
      title: مدار فرمان راه‌انداز موتور (self-hold)
      L1 -- PB_NC(Stop) -- PB_NO(Start) // CONTACT_NO(M1) -- COIL(M1) -- OL_HEATER(OL) -- L2 ; Main
      L1 -- CONTACT_NO(M1) -- TD_NO(1TD) -- COIL(M2) -- L2 ; Timer Stage
      BRANCH(Start): CONTACT_NO(M1) -- CONTACT_NC(M2)
    """
    sch = Schematic()
    rungs: List[Tuple[List[List[List[Tuple[str, str]]]], str]] = []

    alias_map: Dict[str, str] = {
        "NO": "CONTACT_NO", "NC": "CONTACT_NC", "START": "PB_NO",
        "STOP": "PB_NC", "OL": "OL_HEATER", "TD": "TD_NO",
        "M": "COIL", "CR": "COIL", "LAMP": "LAMP", "PL": "LAMP",
    }

    def parse_series_chain(expr: str) -> List[Tuple[str, str]]:
        s = expr.strip()
        if s.startswith("(") and s.endswith(")"):
            s = s[1:-1].strip()
        chain: List[Tuple[str, str]] = []
        for tok in re.split(r"\s*(?:--|\+)\s*", s):
            tok = tok.strip()
            if not tok or tok.upper() in ("L1", "L2", "N", "PE"):
                continue
            m = re.match(r"^([A-Za-z0-9_]+)\s*(?:\(([^)]*)\))?$", tok)
            if m:
                chain.append((m.group(1).upper(), (m.group(2) or m.group(1)).strip()))
        return chain

    def parse_parallel_slot(slot_str: str) -> List[List[Tuple[str, str]]]:
        s = slot_str.strip()
        if s.startswith("[") and s.endswith("]"):
            s = s[1:-1].strip()
        branches: List[List[Tuple[str, str]]] = []
        for alt in s.split("//"):
            ch = parse_series_chain(alt)
            if ch:
                branches.append(ch)
        return branches

    for raw in (code or "").splitlines():
        s = raw.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue
        m_t = re.match(r"^title\s*[:=]\s*(.+)$", s, re.I)
        if m_t:
            sch.title = m_t.group(1).strip()
            continue

        note = ""
        if ";" in s:
            s, note = s.split(";", 1)
            s, note = s.strip(), note.strip()
        if not s:
            continue

        m_b = re.match(r"^BRANCH\s*(?:\(([^)]*)\))?\s*[:=]\s*(.+)$", s, re.I)
        if m_b and rungs:
            target_lbl = (m_b.group(1) or "").strip()
            branch_chains = parse_parallel_slot(m_b.group(2))
            if not branch_chains:
                continue
            prev_slots = rungs[-1][0]
            idx = None
            if target_lbl:
                for si, slot in enumerate(prev_slots):
                    if any(lbl == target_lbl for ch in slot for _, lbl in ch):
                        idx = si
                        break
            if idx is None:
                for si, slot in enumerate(prev_slots):
                    if any(k in ("PB_NO", "START", "PUSH") for ch in slot for k, _ in ch):
                        idx = si
                        break
            if idx is None:
                idx = min(1, len(prev_slots) - 1)
            prev_slots[idx].extend(branch_chains)
            continue

        raw_slots: List[str] = []
        buf: List[str] = []
        depth = 0
        i_s, n_s = 0, len(s)
        while i_s < n_s:
            if s[i_s] in "[(":
                depth += 1
            elif s[i_s] in "])":
                depth = max(0, depth - 1)
            if depth == 0 and s.startswith("--", i_s):
                part = "".join(buf).strip()
                if part:
                    raw_slots.append(part)
                buf.clear()
                i_s += 2
                continue
            buf.append(s[i_s])
            i_s += 1
        tail = "".join(buf).strip()
        if tail:
            raw_slots.append(tail)

        slots: List[List[List[Tuple[str, str]]]] = []
        for rs in raw_slots:
            if rs.upper() in ("L1", "L2", "N", "PE"):
                continue
            brs = parse_parallel_slot(rs)
            if brs:
                slots.append(brs)
        if slots:
            rungs.append((slots, note))

    if not rungs:
        raise CircuitError("مدار نردبانی کنترل صنعتی خالی است")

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
    sch.add_label((x_l1, y_top - 14.0), "L1", size=13.5, pinned=True)
    sch.add_label((x_l2, y_top - 14.0), "L2", size=13.5, pinned=True)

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
                for ci, (k_raw, lbl) in enumerate(chain):
                    kind = alias_map.get(k_raw, k_raw)
                    if kind not in TWO_PIN:
                        kind = "CONTACT_NO"
                    add_two_pin(sch, kind, (x1 + ci * c_step, y_line), (x1 + (ci + 1) * c_step, y_line), label=lbl)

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

    for ln in raw.splitlines():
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
            r"^angle\s*[:=]\s*([+-]?\d*\.?\d+)\s*(?:->|to|:)\s*([+-]?\d*\.?\d+)"
            r"(?:\s*[:=]\s*([^\[]+))?(?:\s*\[([^\]]*)\])?$",
            s,
            re.I,
        )
        if m_ang:
            p = ensure_panel()
            a_opts = m_ang.group(4) or ""
            m_rad = re.search(r"\br(?:adius)?\s*=\s*([0-9.]+)", a_opts, re.I)
            p["angles"].append({
                "from": float(m_ang.group(1)),
                "to": float(m_ang.group(2)),
                "label": (m_ang.group(3) or "θ").strip(),
                "radius": float(m_rad.group(1)) if m_rad else 36.0,
            })
            continue

        m_vec = re.match(
            r"^(.+?)\s*=\s*([0-9.]+)\s*(?:@|\\angle|∠)\s*([+-]?[0-9.]+)\s*(?:°|deg)?(?:\s*\[([^\]]*)\])?$",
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
            m_fr = re.search(r"\bfrom\s*=\s*\(\s*([+-]?\d*\.?\d+)\s*,\s*([+-]?\d*\.?\d+)\s*\)", v_opts, re.I)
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

    return title, panels


def build_phasor_svg(code: str, width: int = 760, height: int = 380) -> str:
    """رندرر دیاگرام فازوری با پشتیبانی از JSON منعطف، DSL متنی، چندپنلی و فونت فارسی."""
    raw = (code or "").strip()
    if raw.startswith("{"):
        spec = _loads_tolerant_json(raw)
        panels = spec.get("panels") or [{
            "caption": str(spec.get("caption", "")),
            "vectors": spec.get("vectors", []),
            "angles": spec.get("angles", []),
        }]
        title = str(spec.get("title", ""))
    else:
        title, panels = _parse_phasor_text(raw)

    if not any(p.get("vectors") for p in panels):
        raise CircuitError("هیچ بردار فازوری در بلوک phasor تعریف نشده است")

    n_p = len(panels)
    pw = max(290.0, float(width) / max(n_p, 1))
    W = pw * n_p
    H = float(height) + (30.0 if title else 0.0)
    svg = Svg(W, H)

    if title:
        svg.text(W / 2.0, 26.0, title, size=15.0, fill=INK)

    for idx, pspec in enumerate(panels):
        vecs = pspec.get("vectors") or []
        ox_panel = idx * pw
        pts: List[Pt] = [(0.0, 0.0)]
        resolved: List[Tuple[Pt, Pt, str, str, bool]] = []

        for vi, v in enumerate(vecs):
            mag = float(v.get("mag", 1.0))
            ang = math.radians(float(v.get("deg", 0.0)))
            fr = v.get("from", [0.0, 0.0])
            x0, y0 = float(fr[0]), float(fr[1])
            x1, y1 = x0 + mag * math.cos(ang), y0 + mag * math.sin(ang)
            pts.extend([(x0, y0), (x1, y1)])
            c_in = v.get("color")
            if c_in and str(c_in).lower() in _STROKE_COLORS:
                col = _STROKE_COLORS[str(c_in).lower()]
            else:
                col = str(c_in) if c_in else _PHASOR_PALETTE[vi % len(_PHASOR_PALETTE)]
            resolved.append(((x0, y0), (x1, y1), str(v.get("label", "")), col, bool(v.get("dashed", False))))

        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        span_x = max(max(xs) - min(xs), 1e-3)
        span_y = max(max(ys) - min(ys), 1e-3)
        pad_x = 68.0
        top_off = 38.0 if title else 18.0
        bot_off = 44.0
        scale = max(12.0, min((pw - 2.0 * pad_x) / span_x, (H - top_off - bot_off - 40.0) / span_y))
        cx = ox_panel + pw / 2.0 - ((min(xs) + max(xs)) / 2.0) * scale
        cy = top_off + (H - top_off - bot_off) / 2.0 + ((min(ys) + max(ys)) / 2.0) * scale

        def to_px(pt: Pt) -> Pt:
            return (cx + pt[0] * scale, cy - pt[1] * scale)

        svg.line(ox_panel + 20.0, cy, ox_panel + pw - 20.0, cy, stroke="#e2e8f0", sw=1.0, dash="4,3")
        svg.line(cx, top_off + 10.0, cx, H - bot_off, stroke="#e2e8f0", sw=1.0, dash="4,3")
        if idx > 0:
            svg.line(ox_panel, top_off + 8.0, ox_panel, H - 14.0, stroke="#cbd5e1", sw=1.0, dash="4,4")

        for a_spec in (pspec.get("angles") or []):
            a1 = math.radians(float(a_spec.get("from", 0.0)))
            a2 = math.radians(float(a_spec.get("to", 30.0)))
            r_arc = float(a_spec.get("radius", 36.0))
            p_a1 = (cx + r_arc * math.cos(a1), cy - r_arc * math.sin(a1))
            p_a2 = (cx + r_arc * math.cos(a2), cy - r_arc * math.sin(a2))
            diff = a2 - a1
            large = 1 if abs(diff) > math.pi else 0
            sweep = 0 if diff > 0 else 1
            svg.arc(p_a1[0], p_a1[1], p_a2[0], p_a2[1], r_arc, sweep=sweep, large=large, stroke="#64748b", sw=1.5)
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
            svg.line(sp0[0], sp0[1], sp1[0], sp1[1], stroke=col, sw=2.5, dash="5,4" if dashed else None)
            ang = math.atan2(sp1[1] - sp0[1], sp1[0] - sp0[0])
            svg.arrow(sp1[0], sp1[1], ang, length=8.5, color=col)
            if lbl:
                lx = sp1[0] + 16.0 * math.cos(ang)
                ly = sp1[1] + 16.0 * math.sin(ang) + 4.0
                anc = "start" if math.cos(ang) > 0.35 else ("end" if math.cos(ang) < -0.35 else "middle")
                lbl_items.append(LabelItem(pt=(lx, ly), text=lbl, size=12.0, anchor=anc, fill=col, halo=2.5))

        for it in _resolve_label_collisions(lbl_items):
            svg.body.append(
                label_to_svg_text(it.text, it.pt[0], it.pt[1], size=it.size, anchor=it.anchor, fill=it.fill, halo=it.halo)
            )

        cap = str(pspec.get("caption", ""))
        if cap:
            svg.text(ox_panel + pw / 2.0, H - 14.0, cap, size=12.0, fill="#334155")

    return svg.finish()


# ----------------------------------------------------------------------------
# ۱۸. موتور سیم‌کشی کانال‌محور تک‌ستونه و دوستونه (Wiring Harness)
# ----------------------------------------------------------------------------
def _parse_wiring_text(raw: str) -> Dict[str, Any]:
    """پارسر سینتکس متنی ساده برای سیم‌کشی کانال‌محور (پشتیبانی از ۱ یا ۲ ستون)."""
    spec: Dict[str, Any] = {"title": "", "blocks": [], "connections": []}
    for ln in raw.splitlines():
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
    return spec


def build_wiring_svg(code: str, width: int = 780) -> str:
    """رندرر سیم‌کشی ترمینال-به-ترمینال کانال‌محور (تک‌ستونه و دوستونه)."""
    raw = (code or "").strip()
    spec = _loads_tolerant_json(raw) if raw.startswith("{") else _parse_wiring_text(raw)
    blocks = spec.get("blocks") or []
    conns = spec.get("connections") or []
    if not blocks:
        raise CircuitError("بلوک wiring حداقل به یک بلوک ترمینال نیاز دارد")

    title = str(spec.get("title", ""))
    pin_pitch = 24.0
    block_gap = 28.0
    box_w = 188.0
    n_tracks = max(len(conns), 1)
    track_gap = 16.0
    channel_w = max(90.0, n_tracks * track_gap + 56.0)

    left_blocks = [b for b in blocks if str(b.get("side") or b.get("col") or "right").lower() in ("left", "l", "0")]
    right_blocks = [b for b in blocks if b not in left_blocks]
    two_col = bool(left_blocks and right_blocks)

    y_start = 56.0 if title else 24.0
    pin_pos: Dict[str, Pt] = {}
    pin_side: Dict[str, str] = {}
    boxes_geom: List[Tuple[float, float, float, float, str, str, List[Tuple[str, float]]]] = []

    if two_col:
        x_left = 34.0
        x_chan_start = x_left + box_w + 26.0
        x_right = x_chan_start + channel_w + 18.0
        W = max(float(width), x_right + box_w + 38.0)

        yl = y_start
        for b in left_blocks:
            pins = [str(p) for p in (b.get("pins") or [])]
            bh = max(52.0, len(pins) * pin_pitch + 30.0)
            pys: List[Tuple[str, float]] = []
            for pi, pn in enumerate(pins):
                py = yl + 28.0 + pi * pin_pitch
                key = f"{b['id']}.{pn}"
                pin_pos[key] = (x_left + box_w, py)
                pin_side[key] = "left"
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
                pin_side[key] = "right"
                pys.append((pn, py))
            boxes_geom.append((x_right, yr, box_w, bh, str(b.get("title") or b["id"]), "right", pys))
            yr += bh + block_gap

        H = max(yl, yr) + 20.0
    else:
        x_box = channel_w + 48.0
        W = max(float(width), x_box + box_w + 56.0)
        y_cur = y_start
        for b in blocks:
            pins = [str(p) for p in (b.get("pins") or [])]
            bh = max(52.0, len(pins) * pin_pitch + 30.0)
            pys = []
            for pi, pn in enumerate(pins):
                py = y_cur + 28.0 + pi * pin_pitch
                key = f"{b['id']}.{pn}"
                pin_pos[key] = (x_box, py)
                pin_side[key] = "right"
                pys.append((pn, py))
            boxes_geom.append((x_box, y_cur, box_w, bh, str(b.get("title") or b["id"]), "right", pys))
            y_cur += bh + block_gap
        H = y_cur + 20.0
        x_chan_start = x_box - 28.0

    svg = Svg(W, H)
    if title:
        svg.text(W / 2.0, 26.0, title, size=15.0, fill=INK)

    lbl_items: List[LabelItem] = []
    for ti, cn in enumerate(conns):
        k1, k2 = str(cn.get("from", "")), str(cn.get("to", ""))
        p1, p2 = pin_pos.get(k1), pin_pos.get(k2)
        if not p1 or not p2:
            continue
        c_raw = cn.get("color")
        col = _STROKE_COLORS.get(str(c_raw).lower(), str(c_raw)) if c_raw else _PHASOR_PALETTE[ti % len(_PHASOR_PALETTE)]
        tx = (x_chan_start + ti * track_gap) if two_col else (x_chan_start - ti * track_gap)
        svg.path(
            f"M {p1[0]:.1f} {p1[1]:.1f} L {tx:.1f} {p1[1]:.1f} "
            f"L {tx:.1f} {p2[1]:.1f} L {p2[0]:.1f} {p2[1]:.1f}",
            stroke=col, sw=2.1,
        )
        svg.circle(p1[0], p1[1], 3.3, fill=col, stroke=col, sw=1.0)
        svg.circle(p2[0], p2[1], 3.3, fill=col, stroke=col, sw=1.0)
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
_DANGEROUS_SVG_TAGS = re.compile(
    r"<\s*(?:script|foreignObject|iframe|object|embed|meta)\b[\s\S]*?"
    r"</\s*(?:script|foreignObject|iframe|object|embed|meta)\s*>|"
    r"<\s*(?:script|foreignObject|iframe|object|embed|meta)\b[^>]*/?>",
    re.IGNORECASE,
)
_DANGEROUS_SVG_ATTRS = re.compile(
    r"\s+on[a-zA-Z]+\s*=\s*(?:\"[^\"]*\"|'[^']*'|[^\s>]+)",
    re.IGNORECASE,
)
_EXTERNAL_HREF_RE = re.compile(
    r"\s+(?:xlink:)?href\s*=\s*(\"|')\s*(?:javascript:|data:text/html|https?:|file:|//)[^\"']*\1",
    re.IGNORECASE,
)


def sanitize_svg(svg_str: str) -> str:
    """پاک‌سازی کامل SVG از XXE، XSS و SSRF پیش از تبدیل به PNG."""
    s = (svg_str or "").strip()
    if "<svg" not in s.lower():
        raise CircuitError("ورودی شامل تگ معتبر <svg> نیست")
    s = re.sub(r"<!DOCTYPE[\s\S]*?(?:\[[\s\S]*?\]\s*)?>", "", s, flags=re.IGNORECASE)
    s = re.sub(r"<!ENTITY[\s\S]*?>", "", s, flags=re.IGNORECASE)
    s = re.sub(r"<\?xml-stylesheet[\s\S]*?\?>", "", s, flags=re.IGNORECASE)
    s = _DANGEROUS_SVG_TAGS.sub("", s)
    s = _DANGEROUS_SVG_ATTRS.sub("", s)
    s = _EXTERNAL_HREF_RE.sub("", s)
    s = re.sub(r"url\(\s*['\"]?\s*(?:https?:|file:|//)[^)]*\)", "none", s, flags=re.IGNORECASE)
    return s


def render_raw_svg(svg_code: str, dpi: int = 150) -> bytes:
    return svg_to_png(sanitize_svg(svg_code), dpi=dpi)


_DANGEROUS_TEX_CMDS = re.compile(
    r"\\(?:write18|immediate\s*\\write|openin|openout|read|input|include|"
    r"includegraphics|includepdf|lstinputlisting|verbatiminput|catcode|"
    r"ShellEscape|shellesc|directlua|luaexec|luadirect|filecontents|"
    r"InputIfFileExists|IfFileExists)\b",
    re.IGNORECASE,
)


def _render_tikz_latex_with_info(
    tex_code: str,
    dpi: int = 200,
    timeout: int = 25,
    allow_fallback: bool = True,
) -> Tuple[bytes, List[str]]:
    """کامپایلر امن XeLaTeX/TikZ با پشتیبانی فارسی و fallback خودکار به رندرر داخلی."""
    if _DANGEROUS_TEX_CMDS.search(tex_code or ""):
        raise SecurityError("دستور LaTeX ناامن (\\write18 / \\input / \\openin ...) مسدود شد")

    warnings: List[str] = []
    needs_persian = has_rtl(tex_code)
    compiler = shutil.which("xelatex") or (None if needs_persian else shutil.which("pdflatex"))

    if compiler and pymupdf is not None:
        body = (tex_code or "").strip()
        if r"\documentclass" not in body:
            fa_preamble = ""
            if needs_persian:
                fa_font = "Tahoma"
                fpath = _find_persian_font_path()
                if fpath is not None and "vazir" in fpath.name.lower():
                    fa_font = "Vazirmatn"
                fa_preamble = (
                    "\\usepackage{xepersian}\n"
                    f"\\settextfont{{{fa_font}}}\n"
                )
            body = (
                "\\documentclass[border=6pt]{standalone}\n"
                "\\usepackage{tikz}\n"
                "\\usepackage{circuitikz}\n"
                "\\usepackage{pgfplots}\n"
                "\\pgfplotsset{compat=1.18}\n"
                "\\usetikzlibrary{arrows.meta,positioning,decorations.pathreplacing,calc,shapes.geometric,patterns}\n"
                f"{fa_preamble}"
                "\\begin{document}\n"
                f"{body}\n"
                "\\end{document}\n"
            )
        try:
            with tempfile.TemporaryDirectory(prefix="sarv_tikz_") as td:
                tex_path = Path(td) / "diagram.tex"
                pdf_path = Path(td) / "diagram.pdf"
                tex_path.write_text(body, encoding="utf-8")
                proc = subprocess.run(
                    [compiler, "-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", "diagram.tex"],
                    cwd=td,
                    capture_output=True,
                    timeout=timeout,
                )
                if proc.returncode == 0 and pdf_path.is_file():
                    zoom = float(dpi) / 72.0
                    doc = pymupdf.open(str(pdf_path))
                    try:
                        pix = doc[0].get_pixmap(matrix=pymupdf.Matrix(zoom, zoom), alpha=False)
                        data = pix.tobytes("png")
                    finally:
                        doc.close()
                    _png_size(data)
                    return data, warnings
                err_tail = (proc.stdout or proc.stderr).decode("utf-8", "replace")[-300:]
                warnings.append(
                    f"کامپایل {Path(compiler).name} ناموفق بود؛ تلاش با رندرر داخلی: "
                    f"{err_tail.splitlines()[-1] if err_tail else ''}"
                )
        except Exception as exc:
            warnings.append(f"خطای اجرای TeX ({exc})؛ استفاده از رندرر برداری داخلی.")
    else:
        if not allow_fallback:
            raise CircuitError("کامپایلر XeLaTeX/pdfLaTeX روی سیستم یافت نشد")
        warnings.append("XeLaTeX روی سیستم نصب نیست؛ نمودار با رندرر برداری داخلی (v4.0) رسم شد.")

    if allow_fallback:
        sch = parse_circuitikz(tex_code)
        return render_schematic(sch, dpi=dpi), warnings
    raise CircuitError("کامپایل TikZ/LaTeX ناموفق بود")


def render_tikz_latex(tex_code: str, dpi: int = 200, timeout: int = 25, allow_fallback: bool = True) -> bytes:
    data, _ = _render_tikz_latex_with_info(tex_code, dpi=dpi, timeout=timeout, allow_fallback=allow_fallback)
    return data


# ----------------------------------------------------------------------------
# ۲۰. پنل ترکیبی (Composite — پشتیبانی از JSON منعطف و DSL متنی + کپشن فارسی)
# ----------------------------------------------------------------------------
def _caption_png(text: str, width_px: int, dpi: int) -> bytes:
    w_pt = max(64.0, width_px * 72.0 / max(dpi, 1))
    s = Svg(w_pt, 28)
    s.text(w_pt / 2.0, 18.0, text, size=11.5, fill="#1e293b")
    return svg_to_png(s.finish(), dpi)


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


def render_composite(code: str, dpi: int = 150) -> bytes:
    if pymupdf is None:
        raise RasterizationError("رندر پنل ترکیبی نیازمند PyMuPDF است")
    raw = (code or "").strip()
    spec = _loads_tolerant_json(raw) if raw.startswith("{") else _parse_composite_text(raw)
    items = spec.get("items") or []
    if not items:
        raise CircuitError("بلوک composite شامل هیچ آیتمی نیست")

    plots_mod = _try_import("engine_plots_3d")
    plot_tags = {
        "plot2d", "plot", "pgfplots", "plot3d", "plot3d-implicit", "implicit3d",
        "plot-polar", "polar", "plot-multi", "multi", "plot-oblique", "oblique",
        "mermaid", "flowchart", "fsm", "dot",
    }
    pngs: List[Tuple[bytes, str]] = []
    for it in items:
        tag = str(it.get("tag", "circuit")).lower()
        sub_code = str(it.get("code", ""))
        cap = str(it.get("caption", ""))
        if tag in plot_tags and plots_mod is not None:
            res = plots_mod.render(sub_code, tag, dpi=dpi, strict=True)
            pngs.append((res.png, cap))
        else:
            res = render_circuit(sub_code, tag, dpi=dpi, strict=True)
            pngs.append((res.png, cap))

    layout = str(spec.get("layout", "row")).lower()
    pixmaps = [pymupdf.Pixmap(p) for p, _ in pngs]
    gap = 18
    has_cap = any(c for _, c in pngs)
    cap_h = int(round(28 * dpi / 72.0)) + 6 if has_cap else 0
    cols = 1 if layout == "col" else (2 if layout == "grid" else len(pixmaps))
    rows = math.ceil(len(pixmaps) / max(cols, 1))
    colw = [max(pixmaps[r * cols + c].width for r in range(rows) if r * cols + c < len(pixmaps)) for c in range(cols)]
    rowh = [max(pixmaps[r * cols + c].height for c in range(cols) if r * cols + c < len(pixmaps)) + cap_h for r in range(rows)]
    W = sum(colw) + gap * (cols + 1)
    H = sum(rowh) + gap * (rows + 1)

    doc = pymupdf.open()
    try:
        page = doc.new_page(width=W, height=H)
        page.draw_rect(pymupdf.Rect(0, 0, W, H), color=None, fill=(1, 1, 1))
        y = gap
        for r in range(rows):
            x = gap
            for c in range(cols):
                idx = r * cols + c
                if idx >= len(pixmaps):
                    break
                pm = pixmaps[idx]
                px = x + (colw[c] - pm.width) / 2.0
                page.insert_image(pymupdf.Rect(px, y, px + pm.width, y + pm.height), pixmap=pm)
                cap_txt = pngs[idx][1]
                if cap_txt:
                    cpm = pymupdf.Pixmap(_caption_png(cap_txt, colw[c], dpi))
                    cpx = x + (colw[c] - cpm.width) / 2.0
                    cpy = y + pm.height + 2
                    page.insert_image(pymupdf.Rect(cpx, cpy, cpx + cpm.width, cpy + cpm.height), pixmap=cpm)
                x += colw[c] + gap
            y += rowh[r] + gap
        data = page.get_pixmap(matrix=pymupdf.Matrix(1, 1), alpha=False).tobytes("png")
    finally:
        doc.close()
    _png_size(data)
    return data


# ----------------------------------------------------------------------------
# ۲۱. اجرای کنترل‌شدهٔ SchemDraw (غیرفعال به‌صورت پیش‌فرض — ایمن در برابر RCE)
# ----------------------------------------------------------------------------
_BANNED_SD_NAMES = frozenset({
    "eval", "exec", "compile", "open", "getattr", "setattr", "delattr",
    "globals", "locals", "vars", "breakpoint", "input", "__import__",
    "os", "sys", "subprocess", "shutil", "pathlib", "socket", "ctypes", "importlib",
})
_BANNED_SD_ATTRS = _BANNED_SD_NAMES | {"save", "savefig", "write", "writelines", "system", "popen", "remove", "unlink"}
_SD_LOCK = threading.RLock()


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


def run_schemdraw(py_code: str, dpi: int = 150, allow_unsafe_python: bool = False) -> bytes:
    env_allow = os.environ.get("SARV_ALLOW_UNSAFE_PYTHON", "").strip().lower() in ("1", "true", "yes")
    if not (allow_unsafe_python or env_allow):
        raise SecurityError(
            "اجرای مستقیم کد پایتون SchemDraw به دلایل امنیتی غیرفعال است. "
            "از سینتکس امن circuitikz / blockdiag / spice / logic / ladder / svg استفاده کنید "
            "یا گزینهٔ allow_unsafe_python=True را صراحتاً فعال نمایید."
        )
    sd = _try_import("schemdraw")
    if sd is None:
        raise CircuitError("کتابخانهٔ schemdraw نصب نیست: pip install schemdraw")
    _mpl = _try_import("matplotlib")
    if _mpl is not None:
        try:
            _mpl.use("Agg")
        except Exception:
            pass
    tree = _validate_schemdraw_ast(py_code)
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
    with _SD_LOCK:
        old_show = getattr(sd, "show", None)
        sd.show = lambda *a, **k: None
        try:
            exec(compile(tree, "<user_circuit>", "exec"), ns, ns)
            for v in list(ns.values()):
                if isinstance(v, sd.Drawing):
                    data = v.get_imagedata("svg")
                    return svg_to_png(data.decode("utf-8") if isinstance(data, bytes) else str(data), dpi)
            raise CircuitError("هیچ schemdraw.Drawing در اسکریپت ساخته نشد")
        finally:
            if old_show is not None:
                sd.show = old_show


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

    def save(self, path: str) -> str:
        with open(path, "wb") as fh:
            fh.write(self.png)
        return path

    @property
    def ok(self) -> bool:
        return self.kind != "error"


def classify_circuit(code: str, tag: str = "") -> str:
    """تشخیص هوشمند قالب مدار/بلوک‌دیاگرام حتی بدون تگ زبان صریح."""
    t = (tag or "").strip().lower()
    tm = {
        "circuitikz": "circuitikz", "circuit": "circuitikz", "tikz": "circuitikz", "tex": "circuitikz",
        "tikz-latex": "tikz-latex", "xelatex": "tikz-latex", "latex-tikz": "tikz-latex",
        "blockdiag": "blockdiag", "blockdiagram": "blockdiag", "block": "blockdiag",
        "sequential": "blockdiag", "control": "blockdiag",
        "svg": "svg", "pid": "svg", "physical": "svg",
        "spice": "spice", "netlist": "spice", "cir": "spice",
        "schemdraw": "schemdraw",
        "logic": "logic", "gates": "logic", "digital": "logic",
        "ladder": "ladder", "industrial": "ladder", "nema": "ladder",
        "phasor": "phasor",
        "wiring": "wiring", "harness": "wiring",
        "composite": "composite",
    }
    if t in tm:
        return tm[t]

    s = (code or "").strip()
    low = s.lower()
    if "<svg" in low and "</svg>" in low:
        return "svg"
    if r"\begin{circuitikz}" in s or r"\begin{tikzpicture}" in s or (r"\draw" in s and any(k in s for k in ("to[", "--", "|-", "-|", "rectangle"))):
        return "circuitikz"
    if re.search(r"^\s*(?:box|sum)\s+[A-Za-z_]", s, re.I | re.M) or (s.startswith("{") and ('"boxes"' in s or '"clocks"' in s)):
        return "blockdiag"
    if re.search(r"^\s*block\s+[A-Za-z0-9_-]+.*:", s, re.I | re.M) or (s.startswith("{") and '"blocks"' in s and '"connections"' in s):
        return "wiring"
    if re.search(r"^\s*[^=\n]+=\s*[0-9.]+\s*(?:@|\\angle|∠)\s*[+-]?[0-9.]+", s, re.M) or (s.startswith("{") and '"vectors"' in s):
        return "phasor"
    if re.search(r"^\s*-{3,}\s*(?:item|panel)\s+", s, re.I | re.M) or (s.startswith("{") and '"items"' in s):
        return "composite"
    if "schemdraw" in s or "elm." in s:
        return "schemdraw"
    if re.search(r"^\s*L1\s*--", s, re.I | re.M) or re.search(r"^\s*BRANCH\s*[:=(]", s, re.I | re.M):
        return "ladder"
    if re.search(r"^\s*(IN|OUT|INPUT|OUTPUT)\s+", s, re.I | re.M) or re.search(
        r"^\s*[A-Za-z_][\w'\[\]:/]*(?:\s*,\s*[A-Za-z_][\w'\[\]:/]*)*\s*=\s*[A-Za-z_][A-Za-z0-9_]*\s*\(",
        s,
        re.M,
    ):
        return "logic"
    if re.findall(r"^[RCLDVIQMJUXSZEGHFK]\w*\s+\S+\s+\S+", s, re.I | re.M) or re.search(r"^\s*\.model\b", s, re.I | re.M):
        return "spice"
    raise CircuitError("قالب ورودی مدار/بلوک‌دیاگرام تشخیص داده نشد")


def render_circuit(
    code: str,
    tag: str = "",
    *,
    dpi: int = 150,
    strict: bool = False,
    allow_unsafe_python: bool = False,
    width: Optional[int] = None,
    height: Optional[int] = None,
    **kw,
) -> RenderResult:
    try:
        kind = classify_circuit(code, tag)
    except CircuitError as exc:
        if strict:
            raise
        return RenderResult(render_error_png("تشخیص ناموفق", str(exc), (code or "")[:400]), "error", [str(exc)])

    try:
        if kind == "circuitikz":
            sch = parse_circuitikz(code)
            return RenderResult(render_schematic(sch, dpi), kind, meta={"comps": len(sch.comps), "blocks": len(sch.blocks), "wires": len(sch.wires)})
        if kind == "blockdiag":
            sch = parse_blockdiag(code)
            return RenderResult(render_schematic(sch, dpi), kind, meta={"blocks": len(sch.blocks), "wires": len(sch.wires)})
        if kind == "spice":
            sch = parse_spice(code)
            return RenderResult(render_schematic(sch, dpi), kind, meta={"comps": len(sch.comps), "wires": len(sch.wires)})
        if kind == "logic":
            sch = parse_logic(code)
            return RenderResult(render_schematic(sch, dpi), kind, meta={"comps": len(sch.comps), "wires": len(sch.wires)})
        if kind == "ladder":
            sch = parse_ladder(code)
            return RenderResult(render_schematic(sch, dpi), kind, meta={"comps": len(sch.comps)})
        if kind == "phasor":
            return RenderResult(svg_to_png(build_phasor_svg(code, width or 760, height or 380), dpi), kind)
        if kind == "wiring":
            return RenderResult(svg_to_png(build_wiring_svg(code, width or 780), dpi), kind)
        if kind == "svg":
            return RenderResult(render_raw_svg(code, dpi=dpi), kind)
        if kind == "tikz-latex":
            data, warns = _render_tikz_latex_with_info(code, dpi=dpi, allow_fallback=True)
            return RenderResult(data, kind, warnings=warns)
        if kind == "composite":
            return RenderResult(render_composite(code, dpi=dpi), kind)
        if kind == "schemdraw":
            return RenderResult(run_schemdraw(code, dpi=dpi, allow_unsafe_python=allow_unsafe_python), kind)
        raise CircuitError(f"قالب نامعتبر: {kind}")
    except Exception as exc:
        logger.exception("render_circuit failed (%s)", kind)
        if strict:
            raise
        return RenderResult(render_error_png(f"خطا در رندر {kind}", str(exc), (code or "")[:400]), "error", [str(exc)])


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
    def render_spice_netlist(netlist: str, dpi: int = 150) -> bytes:
        return render_schematic(parse_spice(netlist), dpi=dpi)

    @staticmethod
    def render_schemdraw(py_code: str, dpi: int = 150, allow_unsafe_python: bool = False) -> bytes:
        return run_schemdraw(py_code, dpi=dpi, allow_unsafe_python=allow_unsafe_python)

    @staticmethod
    def render_circuitikz(latex_code: str, dpi: int = 150) -> bytes:
        return render_schematic(parse_circuitikz(latex_code), dpi=dpi)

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
        res.save(os.path.join(out, fname))
        print(f"  [{'OK ' if res.ok else 'ERR'}] {fname:32s} kind={res.kind}")
    print("پایان.")