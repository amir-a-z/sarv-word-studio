# -*- coding: utf-8 -*-
r"""
============================================================================
موتور رندر نمودار — Chart Rendering Engine  (engine_plots_3d.py)
نسخه 3.0.0 — بازسازی کامل، یکپارچه و دیباگ‌شده (هسته v2 + ارتقاهای v3)
============================================================================
این فایل، جایگزین نهایی و سالمِ هر دو نسخه قبلی (v2.0.0 و پیش‌نویس به‌هم‌ریخته v3)
است. تمام خرابی‌های نگارشی پیش‌نویس (شناسه‌های **init**/*، رجکس‌های شکسته،
b"\x89PNG..." چندخطی، _png_size بدون برش بایت، توابع گم‌شده و ...) رفع شده و
خروجی با خودآزمایی واقعی (گالری دمو) اعتبارسنجی می‌شود.

بخش‌ها:
 1) هسته ریاضی امن: توکنایزر + پارسر بازگشتی + عبارت کامپایل‌شده (بدون eval)
 2) پیش‌پردازنده LaTeX (\frac, \sqrt, \pi, ضرب ضمنی، یونیکد) + قالب‌بندی متن
    فارسی (arabic-reshaper + python-bidi) + رندر ریاضی سبک با tspan
 3) بوم SVG (escape خودکار، فلش، halo، کادر برچسب، clip)
 4) خروجی SVG و PNG با خط لولهٔ مشترک موتور مدار
 5) حل‌کننده ضدتداخل برچسب‌ها (دفع تکرارشونده) + برچسب درون‌منحنی
 6) رندرر 2بعدی PGFPlots: مجانب فرد/زوج/مرز دامنه، مقیاس مقاوم، log، پارامتری،
    مختصات/جدول، محورهای مرکزی، legend، خطوط مرجع
 7) منحنی قطبی با تشخیص خودکار دوره گویا (sin(2.4θ) → 10π)
 8) چندپنلی همگام (plot-multi) و محورهای مایل (plot-oblique)
 9) سه‌بعدی: صریح/پارامتری/منحنی + ضمنی F(x,y,z)=0 با Kuhn Marching Tetrahedra،
    الگوریتم نقاش، سایه‌روزی لامبرت، colormap، colorbar، جعبه محورها، equal-aspect
10) فلوچارت Mermaid/DOT + ماشین حالت Mealy/Moore (FSM): حالت اولیه/پذیرنده،
    یال‌های رفت‌وبرگشت تفکیک‌شده، حلقه خودی چسبیده به گره، ادغام برچسب یال‌ها
11) اجرای Matplotlib: غیرفعال به‌صورت پیش‌فرض (opt-in)، ممیزی AST، قفل سراسری،
    حالت subprocess ایزوله با timeout، پشتیبانی OO Figure
12) دیسپچر هوشمند + کارت خطای گرافیکی (هرگز crash نمی‌کند)

API سازگار عقب‌رو 100%:
  Diagram3DEngine.render_pgfplots_2d / render_3d_surface / render_flowchart_mermaid
  Diagram3DEngine.render_python_matplotlib / render_any_plot_or_3d
  PlotAnd3DEngine (نام مستعار)، safe_eval، SAFE_FUNCTIONS
API جدید v3:
  render_polar / render_multi_panel / render_oblique / render_implicit_3d / render_fsm
  render(code, block_tag) → RenderResult

وابستگی‌ها: PyMuPDF (اصلی)؛ matplotlib+numpy (اختیاری، بخش 11)؛
arabic-reshaper+python-bidi (اختیاری، متن فارسی)؛ resvg_py/cairosvg/rsvg-convert
(اختیاری، fallback شطرنجی‌سازی).
============================================================================
"""
from __future__ import annotations

import ast
import builtins as _builtins
import collections
import csv
import fractions
import importlib
import io
import json
import logging
import math
import os
import re
import subprocess
import sys
import tempfile
import textwrap
import threading
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from circuit_routing import crosses_rect

__version__ = "3.0.0"
__all__ = [
    "Diagram3DEngine", "PlotAnd3DEngine", "safe_eval", "SAFE_FUNCTIONS",
    "compile_expression", "CompiledExpression", "RenderResult", "render",
    "RenderError", "EvalError", "SecurityError", "RasterizationError",
    "svg_to_png", "classify_code",
    "render_plot2d", "render_polar", "render_surface3d", "render_flowchart",
    "run_matplotlib",
    "build_plot2d_svg", "build_polar_svg", "build_multi_panel_svg",
    "build_oblique_svg", "build_3d_svg", "build_flowchart_svg",
    "__version__",
]

logger = logging.getLogger("chart_engine")
if not logger.handlers:
    logger.addHandler(logging.NullHandler())

# ----------------------------------------------------------------------------
# واردات اختیاری (هرگز در زمان import crash نمی‌کنیم)
# ----------------------------------------------------------------------------
def _try_import(*names: str):
    for n in names:
        try:
            return importlib.import_module(n)
        except Exception:
            continue
    return None

_ar_shaper = _try_import("arabic_reshaper")
_bidi_algo = _try_import("bidi.algorithm")
_GET_DISPLAY: Optional[Callable[[str], str]] = getattr(_bidi_algo, "get_display", None)

# ----------------------------------------------------------------------------
# ابزارهای متن: escape، تشخیص RTL، شکل‌دهی فارسی، ریاضی سبک
# ----------------------------------------------------------------------------
_RTL_RE = re.compile(
    "[\u0590-\u05FF\u0600-\u06FF\u0750-\u077F\u08A0-\u08FF"
    "\uFB50-\uFDFF\uFE70-\uFEFF]"
)


def has_rtl(text: Any) -> bool:
    return bool(_RTL_RE.search(str(text)))


def shape_text(text: Any) -> str:
    """متن فارسی/عربی را برای رندررهای SVG بدون shaping آماده می‌کند."""
    s = str(text)
    if not has_rtl(s):
        return s
    if _ar_shaper is not None and _GET_DISPLAY is not None:
        try:
            return _GET_DISPLAY(_ar_shaper.reshape(s))
        except Exception:
            logger.debug("shaping failed for %r", s, exc_info=True)
    return s


def xesc(text: Any) -> str:
    """escape امن XML."""
    return (str(text).replace("&", "&amp;").replace("<", "&lt;")
            .replace(">", "&gt;").replace('"', "&quot;"))


def _strip_tex_line_comments(code: str) -> str:
    r"""حذف توضیحات % در LaTeX (با احترام به \% escape شده)."""
    out: List[str] = []
    for ln in str(code).splitlines():
        bs, cut = 0, len(ln)
        for i, ch in enumerate(ln):
            if ch == "\\":
                bs += 1
                continue
            if ch == "%" and bs % 2 == 0:
                cut = i
                break
            bs = 0
        out.append(ln[:cut])
    return "\n".join(out)


_MATH_CMD_MAP = {
    "pi": "π", "theta": "θ", "alpha": "α", "beta": "β", "gamma": "γ",
    "delta": "δ", "phi": "φ", "varphi": "φ", "lambda": "λ", "mu": "μ",
    "nu": "ν", "xi": "ξ", "rho": "ρ", "sigma": "σ", "tau": "τ", "chi": "χ",
    "psi": "ψ", "omega": "ω", "Delta": "Δ", "Omega": "Ω", "Sigma": "Σ",
    "cdot": "·", "times": "×", "div": "÷", "pm": "±", "mp": "∓",
    "infty": "∞", "leq": "≤", "geq": "≥", "neq": "≠", "approx": "≈",
    "propto": "∝", "degree": "°",
    "ln": "ln", "log": "log", "sin": "sin", "cos": "cos", "tan": "tan",
    "exp": "exp", "min": "min", "max": "max",
    "left": "", "right": "", "quad": "  ", "qquad": "    ",
}


def _math_plain(s: Any) -> str:
    """تبدیل نمادهای رایج LaTeX در «برچسب» به یونیکد (بدون تفسیر ریاضی)."""
    s = str(s)
    s = re.sub(r"\\sqrt\s*\{([^{}]*)\}", r"√(\1)", s)
    s = re.sub(r"\\(?:d|t)?frac\s*\{([^{}]*)\}\s*\{([^{}]*)\}", r"(\1)/(\2)", s)
    s = re.sub(r"\\([A-Za-z]+)", lambda m: _MATH_CMD_MAP.get(m.group(1), m.group(1)), s)
    s = re.sub(r"\\[,;:! ]", " ", s)
    s = s.replace("$", "").replace("\\%", "%").replace("\\", "")
    return s


def _visible_text_len(s: Any) -> int:
    """طول تقریبی «متن قابل‌مشاهده» برای تخمین عرض کادرها/legend."""
    t = _math_plain(s)
    t = re.sub(r"[{}^_]", "", t)
    return max(1, len(t))


def format_svg_math_tspan(s: Any, size: float = 11.0, *, shape_rtl: bool = True) -> str:
    """رندر ریاضی سبک: توان/زیرنویس با tspan (dy عددی، سازگار با MuPDF/Cairo).

    پشتیبانی: ^{...}، ^c، _{...}، _c، نمادهای یونیکد _math_plain، متن فارسی.
    خروجی، XML داخلیِ معتبر برای <text> است (escape شده).
    """
    src = _math_plain(s)
    segs: List[Tuple[str, float, float]] = []   # (text, dy, font_size)
    buf: List[str] = []
    pending = 0.0

    def flush(dy: float = 0.0) -> None:
        nonlocal pending
        if buf:
            segs.append(("".join(buf), dy, size))
            buf.clear()
        elif abs(dy) > 1e-9:
            segs.append(("", dy, size))
        pending = 0.0

    i, n = 0, len(src)
    while i < n:
        ch = src[i]
        if ch in "^_" and i + 1 < n:
            j = i + 1
            if src[j] == "{":
                try:
                    grp, j2 = _match_brace(src, j)
                except EvalError:
                    buf.append(ch)
                    i += 1
                    continue
            else:
                grp, j2 = src[j], j + 1
            flush(pending)
            d = -0.40 * size if ch == "^" else 0.28 * size
            segs.append((grp, d, size * 0.72))
            pending = -d
            i = j2
            continue
        if ch in "{}":
            i += 1
            continue
        buf.append(ch)
        i += 1
    flush(pending)

    out: List[str] = []
    for text, dy, fs in segs:
        if not text and abs(dy) < 1e-9:
            continue
        esc = xesc(shape_text(text) if shape_rtl else text)
        attrs = ""
        if abs(dy) > 1e-9:
            attrs += f' dy="{dy:.1f}"'
        if abs(fs - size) > 1e-9:
            attrs += f' font-size="{fs:.1f}"'
        out.append(f"<tspan{attrs}>{esc}</tspan>" if attrs else esc)
    return "".join(out) or xesc(shape_text(s) if shape_rtl else s)


# ----------------------------------------------------------------------------
# خطاهای دامنه
# ----------------------------------------------------------------------------
class EvalError(ValueError):
    """خطای عمومی ارزیابی عبارت ریاضی."""


class RenderError(RuntimeError):
    """خطای سطح رندر (پیام فارسی قابل‌نمایش در کارت خطا)."""


class SecurityError(RenderError):
    """خطای سیاست امنیتی (سندباکس پایتون)."""


class RasterizationError(RenderError):
    """خطای شطرنجی‌سازی SVG→PNG."""


# ----------------------------------------------------------------------------
# جدول توابع/ثابت‌ها با بررسی تعداد آرگومان
# ----------------------------------------------------------------------------
def _sign(x: float) -> float:
    return math.copysign(1.0, x) if x else 0.0


def _sinc(x: float) -> float:
    return 1.0 if x == 0.0 else math.sin(x) / x


def _log_n(x: float, base: float = math.e) -> float:
    return math.log(x, base)


def _sec(x: float) -> float:
    c = math.cos(x)
    if c == 0.0:
        raise ZeroDivisionError()
    return 1.0 / c


def _csc(x: float) -> float:
    s = math.sin(x)
    if s == 0.0:
        raise ZeroDivisionError()
    return 1.0 / s


def _cot(x: float) -> float:
    t = math.tan(x)
    if t == 0.0:
        raise ZeroDivisionError()
    return 1.0 / t


FUNCTIONS: Dict[str, Tuple[Callable[..., float], int, int]] = {
    "sin": (math.sin, 1, 1), "cos": (math.cos, 1, 1), "tan": (math.tan, 1, 1),
    "asin": (math.asin, 1, 1), "acos": (math.acos, 1, 1), "atan": (math.atan, 1, 1),
    "arcsin": (math.asin, 1, 1), "arccos": (math.acos, 1, 1), "arctan": (math.atan, 1, 1),
    "atan2": (math.atan2, 2, 2),
    "sec": (_sec, 1, 1), "csc": (_csc, 1, 1), "cot": (_cot, 1, 1),
    "sinh": (math.sinh, 1, 1), "cosh": (math.cosh, 1, 1), "tanh": (math.tanh, 1, 1),
    "asinh": (math.asinh, 1, 1), "acosh": (math.acosh, 1, 1), "atanh": (math.atanh, 1, 1),
    "exp": (math.exp, 1, 1),
    "ln": (math.log, 1, 1),
    "log": (_log_n, 1, 2),          # log(x)=طبیعی، log(x,b)=پایه b
    "log10": (math.log10, 1, 1), "log2": (math.log2, 1, 1),
    "sqrt": (math.sqrt, 1, 1), "cbrt": (lambda v: math.copysign(abs(v) ** (1 / 3), v), 1, 1),
    "abs": (abs, 1, 1), "fabs": (math.fabs, 1, 1),
    "floor": (math.floor, 1, 1), "ceil": (math.ceil, 1, 1), "trunc": (math.trunc, 1, 1),
    "round": (round, 1, 2),
    "sign": (_sign, 1, 1), "sgn": (_sign, 1, 1),
    "min": (min, 2, 64), "max": (max, 2, 64),
    "pow": (math.pow, 2, 2), "mod": (math.fmod, 2, 2),
    "hypot": (math.hypot, 2, 2),
    "deg": (math.degrees, 1, 1), "rad": (math.radians, 1, 1),
    "sinc": (_sinc, 1, 1),
    "gamma": (math.gamma, 1, 1), "erf": (math.erf, 1, 1),
    "factorial": (math.factorial, 1, 1),
}

CONSTANTS: Dict[str, float] = {
    "pi": math.pi, "e": math.e, "tau": math.tau,
    "inf": math.inf, "infinity": math.inf, "nan": math.nan,
    "true": 1.0, "false": 0.0,
}

# جدول سازگاری عقب‌رو (معنی‌های نسخه‌های قبلی حفظ شده‌اند)
SAFE_FUNCTIONS: Dict[str, Any] = {
    "sin": math.sin, "cos": math.cos, "tan": math.tan,
    "asin": math.asin, "acos": math.acos, "atan": math.atan,
    "sinh": math.sinh, "cosh": math.cosh, "tanh": math.tanh,
    "exp": math.exp, "log": math.log10, "ln": math.log,
    "sqrt": math.sqrt, "abs": abs, "floor": math.floor, "ceil": math.ceil,
    "pi": math.pi, "e": math.e,
}


# ----------------------------------------------------------------------------
# توکنایزر + پارسر عبارت ریاضی
# ----------------------------------------------------------------------------
class _Kind:
    NUM, NAME, OP, END = "num", "name", "op", "end"


@dataclass(frozen=True)
class _Tok:
    kind: str
    value: str
    pos: int


_TOKEN_RE = re.compile(r"""
    (?P<ws>\s+)
  | (?P<num>\d+\.\d*(?:[eE][+-]?\d+)? |\.\d+(?:[eE][+-]?\d+)? |\d+(?:[eE][+-]?\d+)?)
  | (?P<name>[A-Za-z_][A-Za-z_0-9]*)
  | (?P<op>\*\*|//|[-+*/%,()^]|\|)
""", re.VERBOSE)

_UNICODE_OPS = {"−": "-", "–": "-", "—": "-", "×": "*", "·": "*", "÷": "/", "★": "**"}


def _tokenize(src: str) -> List[_Tok]:
    out: List[_Tok] = []
    i, n = 0, len(src)
    while i < n:
        ch = src[i]
        if ch in _UNICODE_OPS:
            out.append(_Tok(_Kind.OP, _UNICODE_OPS[ch], i))
            i += 1
            continue
        m = _TOKEN_RE.match(src, i)
        if not m:
            raise EvalError(f"نویسه‌ی نامجاز در عبارت ریاضی: {ch!r} (موقعیت {i})")
        if m.lastgroup == "ws":
            i = m.end()
            continue
        out.append(_Tok(m.lastgroup, m.group(), i))
        i = m.end()
    out.append(_Tok(_Kind.END, "", n))
    return out


@dataclass(frozen=True)
class _Num:
    value: float


@dataclass(frozen=True)
class _Var:
    name: str


@dataclass(frozen=True)
class _Bin:
    op: str
    left: Any
    right: Any


@dataclass(frozen=True)
class _Un:
    op: str
    operand: Any


@dataclass(frozen=True)
class _Call:
    name: str
    args: Tuple[Any, ...]


class _Parser:
    """پارسر بازگشتی با اولویت استاندارد و ضرب ضمنی صحیح (2pi، 1e-3، log10(x))."""

    def __init__(self, toks: List[_Tok]):
        self.t = toks
        self.i = 0

    def peek(self) -> _Tok:
        return self.t[self.i]

    def next(self) -> _Tok:
        tok = self.t[self.i]
        self.i += 1
        return tok

    def expect_op(self, *vals: str) -> _Tok:
        tok = self.peek()
        if tok.kind != _Kind.OP or tok.value not in vals:
            raise EvalError(f"انتظار {'/'.join(vals)} بود، یافت شد: {tok.value!r}")
        return self.next()

    def parse_expr(self) -> Any:
        node = self.parse_term()
        while True:
            tok = self.peek()
            if tok.kind == _Kind.OP and tok.value in ("+", "-"):
                self.next()
                node = _Bin(tok.value, node, self.parse_term())
            else:
                return node

    def parse_term(self) -> Any:
        node = self.parse_unary()
        while True:
            tok = self.peek()
            if tok.kind == _Kind.OP and tok.value in ("*", "/", "//", "%"):
                self.next()
                node = _Bin(tok.value, node, self.parse_unary())
            elif self._starts_atom(tok):
                node = _Bin("*", node, self.parse_unary())   # ضرب ضمنی
            else:
                return node

    def _starts_atom(self, tok: _Tok) -> bool:
        if tok.kind == _Kind.NUM:
            return True
        if tok.kind == _Kind.OP and tok.value == "(":
            return True
        if tok.kind == _Kind.NAME:
            return True
        return False

    def parse_unary(self) -> Any:
        tok = self.peek()
        if tok.kind == _Kind.OP and tok.value in ("+", "-"):
            self.next()
            return _Un(tok.value, self.parse_unary())
        return self.parse_power()

    def parse_power(self) -> Any:
        base = self.parse_atom()
        tok = self.peek()
        if tok.kind == _Kind.OP and tok.value in ("^", "**"):
            self.next()
            return _Bin("**", base, self.parse_unary())
        return base

    def parse_atom(self) -> Any:
        tok = self.next()
        if tok.kind == _Kind.NUM:
            return _Num(float(tok.value))
        if tok.kind == _Kind.OP and tok.value == "(":
            node = self.parse_expr()
            self.expect_op(")")
            return node
        if tok.kind == _Kind.NAME:
            name = tok.value.lower()
            nxt = self.peek()
            if nxt.kind == _Kind.OP and nxt.value == "(":
                if name not in FUNCTIONS:
                    raise EvalError(f"تابع ناشناخته: {name}")
                self.next()
                args: List[Any] = []
                if not (self.peek().kind == _Kind.OP and self.peek().value == ")"):
                    args.append(self.parse_expr())
                    while self.peek().kind == _Kind.OP and self.peek().value == ",":
                        self.next()
                        args.append(self.parse_expr())
                self.expect_op(")")
                return _Call(name, tuple(args))
            return _Var(name)
        raise EvalError(f"توکن غیرمنتظره: {tok.value!r}")


# ----------------------------------------------------------------------------
# پیش‌پردازنده LaTeX
# ----------------------------------------------------------------------------
_GREEK = {
    "alpha": "alpha", "beta": "beta", "gamma": "gamma", "delta": "delta",
    "theta": "theta", "lambda": "lambda", "mu": "mu", "nu": "nu", "xi": "xi",
    "rho": "rho", "sigma": "sigma", "tau": "tau", "phi": "phi", "chi": "chi",
    "psi": "psi", "omega": "omega", "pi": "pi", "Pi": "pi",
}

_CMD_REPLACE = {
    r"\left": " ", r"\right": " ", r"\,": " ", r"\;": " ", r"\:": " ", r"\!": " ",
    r"\cdot": "*", r"\times": "*", r"\div": "/", r"\pm": "+", r"\mp": "-",
    r"\ast": "*", r"\star": "*",
}


def _match_brace(s: str, i: int) -> Tuple[str, int]:
    """محتوای گروه {...} شروع‌شده در s[i]=='{' و اندیس بعد از آن."""
    if i >= len(s) or s[i] != "{":
        raise EvalError("انتظار '{' بود")
    depth, j = 0, i
    while j < len(s):
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise EvalError("گروه '{...}' بسته نشده است")


def _replace_groups(s: str, cmd: str, wrapper: Callable[[List[str]], str],
                    n_groups: int, optional: bool = False) -> str:
    limit = 200
    while cmd in s and limit > 0:
        limit -= 1
        i = s.index(cmd)
        j = i + len(cmd)
        groups: List[str] = []
        if optional and j < len(s) and s[j] == "[":
            k = s.index("]", j)
            groups.append(s[j + 1:k])
            j = k + 1
        try:
            for _ in range(n_groups):
                g, j = _match_brace(s, j)
                groups.append(g)
        except EvalError:
            break
        s = s[:i] + wrapper(groups) + s[j:]
    return s


def latex_to_expr(src: str) -> str:
    """تبدیل عبارت LaTeX به عبارت ریاضی قابل‌ارزیابی (مقاوم)."""
    s = src.strip()
    s = _strip_tex_line_comments(s)
    for k, v in _CMD_REPLACE.items():
        s = s.replace(k, v)
    s = _replace_groups(s, r"\frac", lambda g: f"(({g[0]})/({g[1]}))", 2)
    s = _replace_groups(s, r"\dfrac", lambda g: f"(({g[0]})/({g[1]}))", 2)
    s = _replace_groups(s, r"\tfrac", lambda g: f"(({g[0]})/({g[1]}))", 2)
    s = _replace_groups(s, r"\sqrt", lambda g: (f"(({g[1]})**(1/({g[0]})))" if len(g) == 2
                                              else f"sqrt({g[0]})"), 1, optional=True)
    for cmd in (r"\mathrm", r"\mathit", r"\operatorname", r"\mathbf", r"\text"):
        s = _replace_groups(s, cmd, lambda g: f"({g[0]})", 1)
    s = re.sub(r"_\{([^{}]*)\}",
               lambda m: ("_" + m.group(1) if re.fullmatch(r"\w+", m.group(1)) else ""), s)
    guard = 0
    while "{" in s and guard < 200:
        guard += 1
        i = s.find("{")
        try:
            g, j = _match_brace(s, i)
        except EvalError:
            raise EvalError("گروه '{...}' بسته نشده است") from None
        s = s[:i] + "(" + g + ")" + s[j:]
    s = re.sub(r"\\([A-Za-z]+)", lambda m: _GREEK.get(m.group(1), m.group(1)), s)
    s = s.replace("\\", "")
    return s


_EXPR_PREFIX_RE = re.compile(r"^\s*(?:r|y|z|f|g|h)\b\s*(?:\([^()]*\))?\s*=\s*(?!=)", re.I)


def normalize_expression(src: str) -> str:
    s = str(src).strip()
    # فقط اگر آکولادها «کل» عبارت را در بر گرفته باشند باز می‌کنیم
    while len(s) >= 2 and s[0] == "{" and s[-1] == "}":
        try:
            _, end = _match_brace(s, 0)
        except EvalError:
            break
        if end != len(s):
            break
        s = s[1:-1].strip()
    # حذف پیشوندهای y=, z=, f(x)=, f(x,y)=, r=, r(theta)= و ...
    m = _EXPR_PREFIX_RE.match(s)
    if m:
        s = s[m.end():].strip()
    if "\\" in s or "^{" in s or "_{" in s:
        s = latex_to_expr(s)
    return s


# ----------------------------------------------------------------------------
# عبارت کامپایل‌شده + ارزیاب (با cache)
# ----------------------------------------------------------------------------
class _Domain(Exception):
    pass


class CompiledExpression:
    __slots__ = ("source", "root", "_vars", "_degrees")

    def __init__(self, source: str, root: Any, used_vars: Tuple[str, ...], degrees: bool):
        self.source = source
        self.root = root
        self._vars = used_vars
        self._degrees = degrees

    @property
    def variables(self) -> Tuple[str, ...]:
        return self._vars

    def evaluate(self, env: Dict[str, float], nan_on_error: bool = False) -> float:
        try:
            val = self._ev(self.root, env)
        except _Domain:
            if nan_on_error:
                return math.nan
            raise EvalError(f"خطای دامنه در عبارت: {self.source}") from None
        except EvalError:
            if nan_on_error:
                return math.nan
            raise
        except Exception as exc:
            if nan_on_error:
                return math.nan
            raise EvalError(f"خطای ارزیابی: {exc}") from exc
        if isinstance(val, complex):
            if nan_on_error:
                return math.nan
            raise EvalError("نتیجه‌ی مختلط (ریشه‌ی زوج از عدد منفی؟)")
        return float(val)

    def _ev(self, node: Any, env: Dict[str, float]) -> float:
        cls = node.__class__
        if cls is _Num:
            return node.value
        if cls is _Var:
            name = node.name
            if name in env:
                return float(env[name])
            if name in CONSTANTS:
                return CONSTANTS[name]
            raise EvalError(f"متغیر ناشناخته: {name}")
        if cls is _Un:
            v = self._ev(node.operand, env)
            return -v if node.op == "-" else v
        if cls is _Bin:
            a = self._ev(node.left, env)
            b = self._ev(node.right, env)
            op = node.op
            if op == "+":
                return a + b
            if op == "-":
                return a - b
            if op == "*":
                return a * b
            if op == "/":
                if b == 0.0:
                    raise _Domain()
                return a / b
            if op == "//":
                if b == 0.0:
                    raise _Domain()
                return math.floor(a / b)
            if op == "%":
                if b == 0.0:
                    raise _Domain()
                return math.fmod(a, b)
            if op == "**":
                if a == 0.0 and b < 0:
                    raise _Domain()
                if a < 0 and b != int(b):
                    raise _Domain()
                try:
                    r = a ** b
                except OverflowError:
                    return math.inf if a > 0 or int(b) % 2 == 0 else -math.inf
                if isinstance(r, complex):
                    raise _Domain()
                if math.isnan(r) and not (math.isnan(a) or math.isnan(b)):
                    raise _Domain()
                return r
            raise EvalError(f"عملگر پشتیبانی‌نشده: {op}")
        if cls is _Call:
            fn, lo, hi = FUNCTIONS[node.name]
            if not (lo <= len(node.args) <= hi):
                raise EvalError(f"تعداد آرگومان نامجاز برای {node.name}: {len(node.args)}")
            args = [self._ev(a, env) for a in node.args]
            try:
                if self._degrees and node.name in {"sin", "cos", "tan", "sec", "csc", "cot"}:
                    args[0] = math.radians(args[0])
                value = float(fn(*args))
                if self._degrees and node.name in {"asin", "acos", "atan", "atan2"}:
                    value = math.degrees(value)
                return value
            except ZeroDivisionError:
                raise _Domain() from None
            except ValueError:
                raise _Domain() from None
            except OverflowError:
                return math.inf
        raise EvalError("گره‌ی نامعتبر در درخت عبارت")

    def call(self, *args: float, **kw: float) -> float:
        env = dict(kw)
        for name, val in zip(self._vars, args):
            env[name] = val
        return self.evaluate(env)


_COMPILE_CACHE: Dict[Tuple[str, bool], CompiledExpression] = {}


def compile_expression(src: str, *, degrees: bool = False) -> CompiledExpression:
    """کامپایل یک‌باره عبارت (با cache)."""
    key = (str(src), degrees)
    hit = _COMPILE_CACHE.get(key)
    if hit is not None:
        return hit
    norm = normalize_expression(key[0])
    if not norm:
        raise EvalError("عبارت ریاضی خالی است")
    toks = _tokenize(norm)
    parser = _Parser(toks)
    root = parser.parse_expr()
    if parser.peek().kind != _Kind.END:
        raise EvalError(f"ادامه‌ی غیرمنتظره پس از پایان عبارت: {parser.peek().value!r}")
    used: List[str] = []

    def walk(nd: Any) -> None:
        c = nd.__class__
        if c is _Var:
            if nd.name not in used and nd.name not in CONSTANTS:
                used.append(nd.name)
        elif c is _Bin:
            walk(nd.left)
            walk(nd.right)
        elif c is _Un:
            walk(nd.operand)
        elif c is _Call:
            for a in nd.args:
                walk(a)

    walk(root)
    comp = CompiledExpression(key[0], root, tuple(used), degrees)
    if len(_COMPILE_CACHE) > 4096:
        _COMPILE_CACHE.clear()
    _COMPILE_CACHE[key] = comp
    return comp


def safe_eval(expr: str, vars_dict: Dict[str, float]) -> float:
    """API سازگار با موتور قبلی: ارزیابی امن عبارت با متغیرها."""
    return compile_expression(expr).evaluate(dict(vars_dict), nan_on_error=False)


# ----------------------------------------------------------------------------
# ابزارهای عددی/رنگی مشترک
# ----------------------------------------------------------------------------
def clamp(v: float, lo: float, hi: float) -> float:
    return lo if v < lo else hi if v > hi else v


def nice_ticks(lo: float, hi: float, max_ticks: int = 8) -> Tuple[List[float], float]:
    """تیک‌های «خوش‌عدد» (الگوریتم 1-2-5)."""
    if not (math.isfinite(lo) and math.isfinite(hi)):
        lo, hi = -1.0, 1.0
    span = hi - lo
    if span <= 0:
        span = 1.0
        lo, hi = lo - 0.5, hi + 0.5
    raw = span / max(1, max_ticks)
    mag = 10.0 ** math.floor(math.log10(raw))
    norm = raw / mag
    step = mag * (1.0 if norm < 1.5 else 2.0 if norm < 3.5 else 5.0 if norm < 7.5 else 10.0)
    start = math.ceil(lo / step - 1e-9) * step
    ticks: List[float] = []
    v = start
    while v <= hi + step * 1e-6 and len(ticks) < 64:
        ticks.append(round(v, 12) if abs(v) < 1e12 else v)
        v += step
    return ticks, step


def fmt_num(v: float, step: float) -> str:
    if v == 0:
        return "0"
    if not math.isfinite(v):
        return "inf" if v > 0 else "-inf"
    av = abs(v)
    if av >= 1e6 or av < 1e-4:
        mant, _, exp = f"{v:.3e}".partition("e")
        mant = mant.rstrip("0").rstrip(".")
        exp = exp.replace("+", "").lstrip("0") or "0"
        if exp.startswith("-"):
            exp = "-" + exp[1:].lstrip("0")
        return f"{mant}e{exp}"
    dec = 0 if step >= 1 else min(6, int(math.ceil(-math.log10(step))))
    s = f"{v:.{dec}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return s or "0"


def percentile(sorted_vals: Sequence[float], q: float) -> float:
    if not sorted_vals:
        return math.nan
    k = (len(sorted_vals) - 1) * q
    f = math.floor(k)
    c = min(f + 1, len(sorted_vals) - 1)
    return sorted_vals[f] + (sorted_vals[c] - sorted_vals[f]) * (k - f)


def robust_range(values: Sequence[float], pad_frac: float = 0.08,
                 clip_outliers: bool = True) -> Tuple[float, float, bool]:
    """بازه‌ی مقاوم به دورافتاده‌ها (مجانب‌ها) با برش صدکی."""
    vals = sorted(v for v in values if math.isfinite(v))
    if not vals:
        return -1.0, 1.0, False
    lo, hi = vals[0], vals[-1]
    clipped = False
    if clip_outliers and len(vals) >= 12:
        p02, p98 = percentile(vals, 0.02), percentile(vals, 0.98)
        full = hi - lo
        core = p98 - p02
        if core > 0 and full > 6.0 * core:
            lo, hi = p02, p98
            clipped = True
    if hi - lo < 1e-9:
        mid = (hi + lo) / 2.0
        lo, hi = mid - 1.0, mid + 1.0
    pad = (hi - lo) * pad_frac
    return lo - pad, hi + pad, clipped


_HEX_RE = re.compile(r"^#?([0-9a-fA-F]{6})$")

NAMED_COLORS: Dict[str, str] = {
    "red": "#d55e00", "blue": "#0072b2", "green": "#009e73", "black": "#0f172a",
    "orange": "#e69f00", "purple": "#cc79a7", "violet": "#7c3aed", "brown": "#92400e",
    "pink": "#db2777", "cyan": "#56b4e9", "gray": "#64748b", "grey": "#64748b",
    "yellow": "#ca8a04", "magenta": "#c026d3", "teal": "#0d9488", "indigo": "#4f46e5",
    "white": "#ffffff", "darkgray": "#334155", "lightgray": "#cbd5e1",
}

# پالت علمی Okabe-Ito (مقاوم در برابر کوررنگی و خوانا در چاپ)
PALETTE: List[str] = [
    "#0072b2",  # Blue
    "#d55e00",  # Vermilion
    "#009e73",  # Bluish green
    "#cc79a7",  # Reddish purple
    "#e69f00",  # Orange
    "#56b4e9",  # Sky blue
    "#0f172a",  # Ink
    "#7c3aed",  # Violet
]


def hex_rgb(h: str) -> Tuple[int, int, int]:
    h = h.lstrip("#")
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def rgb_hex(r: float, g: float, b: float) -> str:
    return "#{:02x}{:02x}{:02x}".format(
        int(clamp(round(r), 0, 255)),
        int(clamp(round(g), 0, 255)),
        int(clamp(round(b), 0, 255)),
    )


def to_hex(color: Optional[str], idx: int = 0) -> str:
    """نام رنگ / Hex / ترکیب xcolor (مثل green!60!black) → Hex."""
    if not color:
        return PALETTE[idx % len(PALETTE)]
    c = color.strip().lower()
    if c in NAMED_COLORS:
        return NAMED_COLORS[c]
    m = _HEX_RE.match(c)
    if m:
        return "#" + m.group(1)
    if "!" in c:
        parts = [p.strip() for p in c.split("!") if p.strip()]
        if len(parts) >= 2 and parts[0] in NAMED_COLORS:
            try:
                pct = clamp(float(parts[1]), 0.0, 100.0) / 100.0
                c2_name = parts[2] if len(parts) >= 3 else "white"
                c2_hex = NAMED_COLORS.get(c2_name, "#ffffff")
                r1, g1, b1 = hex_rgb(NAMED_COLORS[parts[0]])
                r2, g2, b2 = hex_rgb(c2_hex)
                return rgb_hex(
                    r1 * pct + r2 * (1.0 - pct),
                    g1 * pct + g2 * (1.0 - pct),
                    b1 * pct + b2 * (1.0 - pct),
                )
            except ValueError:
                pass
    return PALETTE[idx % len(PALETTE)]


_VIRIDIS = [(68, 1, 84), (59, 82, 139), (33, 145, 140), (94, 201, 98), (253, 231, 37)]
_PLASMA = [(13, 8, 135), (126, 3, 168), (204, 71, 120), (248, 149, 64), (240, 249, 33)]
_COOLWARM = [(59, 76, 192), (141, 176, 254), (221, 221, 221), (244, 154, 123), (180, 4, 38)]
_COLORMAPS = {"viridis": _VIRIDIS, "plasma": _PLASMA, "coolwarm": _COOLWARM}


def colormap(t: float, name: str = "viridis") -> Tuple[int, int, int]:
    stops = _COLORMAPS.get(str(name).lower(), _VIRIDIS)
    t = clamp(t, 0.0, 1.0) * (len(stops) - 1)
    i = int(math.floor(t))
    j = min(i + 1, len(stops) - 1)
    f = t - i
    a, b = stops[i], stops[j]
    return (
        int(a[0] + (b[0] - a[0]) * f),
        int(a[1] + (b[1] - a[1]) * f),
        int(a[2] + (b[2] - a[2]) * f),
    )


# ----------------------------------------------------------------------------
# بوم SVG
# ----------------------------------------------------------------------------
class SVG:
    def __init__(
        self,
        width: float,
        height: float,
        bg: str = "#ffffff",
        font: str = "Tahoma, 'Segoe UI', Arial, sans-serif",
        *,
        shape_rtl: bool = False,
    ):
        self.w = float(width)
        self.h = float(height)
        self.bg = bg
        self.font = font
        self.shape_rtl = shape_rtl
        self.body: List[str] = []
        self.defs: List[str] = []

    def rect(self, x, y, w, h, fill="none", stroke=None, sw=1.0, rx=0.0, dash=None, op=1.0):
        d = f'<rect x="{x:.2f}" y="{y:.2f}" width="{max(w, 0):.2f}" height="{max(h, 0):.2f}"'
        if rx:
            d += f' rx="{rx:.2f}"'
        d += f' fill="{fill}"'
        if stroke:
            d += f' stroke="{stroke}" stroke-width="{sw:.2f}"'
        if dash:
            d += f' stroke-dasharray="{dash}"'
        if op != 1.0:
            d += f' opacity="{op:.3f}"'
        self.body.append(d + "/>")

    def line(self, x1, y1, x2, y2, stroke="#000", sw=1.0, dash=None, op=1.0, cap="butt"):
        d = (
            f'<line x1="{x1:.2f}" y1="{y1:.2f}" x2="{x2:.2f}" y2="{y2:.2f}" '
            f'stroke="{stroke}" stroke-width="{sw:.2f}" stroke-linecap="{cap}"'
        )
        if dash:
            d += f' stroke-dasharray="{dash}"'
        if op != 1.0:
            d += f' opacity="{op:.3f}"'
        self.body.append(d + "/>")

    def path(self, d_attr, stroke=None, sw=1.0, fill="none", dash=None, op=1.0,
             cap="round", join="round"):
        s = f'<path d="{d_attr}" fill="{fill}"'
        if stroke:
            s += (f' stroke="{stroke}" stroke-width="{sw:.2f}" '
                  f'stroke-linecap="{cap}" stroke-linejoin="{join}"')
        if dash:
            s += f' stroke-dasharray="{dash}"'
        if op != 1.0:
            s += f' opacity="{op:.3f}"'
        self.body.append(s + "/>")

    def poly(self, pts, fill="none", stroke=None, sw=1.0, op=1.0):
        s = " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)
        d = f'<polygon points="{s}" fill="{fill}"'
        if stroke:
            d += f' stroke="{stroke}" stroke-width="{sw:.2f}" stroke-linejoin="round"'
        if op != 1.0:
            d += f' opacity="{op:.3f}"'
        self.body.append(d + "/>")

    def circle(self, cx, cy, r, fill="none", stroke=None, sw=1.0, op=1.0, dash=None):
        d = f'<circle cx="{cx:.2f}" cy="{cy:.2f}" r="{max(r, 0):.2f}" fill="{fill}"'
        if stroke:
            d += f' stroke="{stroke}" stroke-width="{sw:.2f}"'
        if dash:
            d += f' stroke-dasharray="{dash}"'
        if op != 1.0:
            d += f' opacity="{op:.3f}"'
        self.body.append(d + "/>")

    def arrow_head(self, x: float, y: float, ang: float,
                   color: str = "#0f172a", size: float = 9.0):
        a1, a2 = ang + 2.62, ang - 2.62
        self.poly(
            [
                (x, y),
                (x + size * math.cos(a1), y + size * math.sin(a1)),
                (x + size * math.cos(a2), y + size * math.sin(a2)),
            ],
            fill=color,
        )

    def text(self, x, y, s, size=11.0, fill="#334155", anchor="start",
             weight="normal", rotate=None, family=None, op=1.0, mono=False,
             halo: float = 0.0, math_fmt: bool = False):
        if math_fmt:
            txt = format_svg_math_tspan(s, size, shape_rtl=self.shape_rtl)
        else:
            txt = xesc(shape_text(s) if self.shape_rtl else s)
        fam = "Consolas, monospace" if mono else (family or self.font)
        tr = f' transform="rotate({rotate:.1f} {x:.2f} {y:.2f})"' if rotate else ""
        o = f' opacity="{op:.3f}"' if op != 1.0 else ""
        if halo > 0:
            self.body.append(
                f'<text x="{x:.2f}" y="{y:.2f}" font-family="{fam}" font-size="{size:.1f}" '
                f'font-weight="{weight}" fill="#ffffff" stroke="#ffffff" '
                f'stroke-width="{halo:.1f}" text-anchor="{anchor}"{tr}{o}>{txt}</text>'
            )
        self.body.append(
            f'<text x="{x:.2f}" y="{y:.2f}" font-family="{fam}" font-size="{size:.1f}" '
            f'font-weight="{weight}" fill="{fill}" text-anchor="{anchor}"{tr}{o}>{txt}</text>'
        )

    def text_bg(self, x, y, s, size=11.0, fill="#334155", anchor="middle",
                bg="#ffffff", border: Optional[str] = None, pad=3.5,
                weight="normal", mono=False, math_fmt: bool = True):
        w_est = _visible_text_len(s) * size * 0.62 + 2 * pad + 4
        h_est = size * 1.48
        bx = x - w_est / 2 if anchor == "middle" else (x - w_est if anchor == "end" else x)
        self.rect(bx, y - size * 1.04, w_est, h_est, fill=bg, stroke=border,
                  sw=0.9 if border else 0.0, rx=4.0, op=0.94)
        self.text(x, y, s, size=size, fill=fill, anchor=anchor, weight=weight,
                  mono=mono, math_fmt=math_fmt)

    def clip_begin(self, cid, x, y, w, h):
        self.defs.append(
            f'<clipPath id="{cid}"><rect x="{x:.2f}" y="{y:.2f}" '
            f'width="{max(w, 0):.2f}" height="{max(h, 0):.2f}"/></clipPath>'
        )
        self.body.append(f'<g clip-path="url(#{cid})">')

    def clip_end(self):
        self.body.append("</g>")

    def raw(self, xml: str):
        self.body.append(xml)

    def finish(self) -> str:
        defs = f"<defs>{''.join(self.defs)}</defs>" if self.defs else ""
        return (
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.w:.0f}" '
            f'height="{self.h:.0f}" viewBox="0 0 {self.w:.0f} {self.h:.0f}">'
            f'<rect width="{self.w:.0f}" height="{self.h:.0f}" fill="{self.bg}"/>'
            f"{defs}{''.join(self.body)}</svg>"
        )


# ----------------------------------------------------------------------------
# شطرنجی‌سازی SVG → PNG  (PyMuPDF → resvg_py → cairosvg → rsvg-convert)
# ----------------------------------------------------------------------------
def _png_size(data: bytes) -> Tuple[int, int]:
    if len(data) < 24 or data[:8] != b"\x89PNG\r\n\x1a\n":
        raise RasterizationError("خروجی شطرنجی‌سازی PNG معتبر نیست")
    return int.from_bytes(data[16:20], "big"), int.from_bytes(data[20:24], "big")


def svg_to_png(svg_str: str, dpi: int = 150) -> bytes:
    return _render_plot_graphic(svg_str, dpi).png


def _render_plot_graphic(svg: str, dpi: int):
    from engine_circuit import _vector_result

    return _vector_result(svg, dpi, "plot")


def _svg_to_png_bytes(svg_str: str, dpi: int = 150) -> bytes:   # سازگاری عقب‌رو
    return svg_to_png(svg_str, dpi)


# ----------------------------------------------------------------------------
# حل‌کننده ضدتداخل برچسب‌ها (Normal Offset + Iterative Repulsion)
# ----------------------------------------------------------------------------
@dataclass
class _LabelBox:
    x: float
    y: float
    w: float
    h: float
    text: str
    color: str
    anchor_x: float
    anchor_y: float


def _resolve_label_collisions(
    boxes: List[_LabelBox],
    x_min: float,
    x_max: float,
    y_min: float,
    y_max: float,
    iterations: int = 32,
) -> None:
    """دفع تکرارشونده (شبیه adjustText) برای حذف هم‌پوشانی و خروج از کادر."""
    pad = 4.0
    for _ in range(iterations):
        moved = False
        for i in range(len(boxes)):
            for j in range(i + 1, len(boxes)):
                a, b = boxes[i], boxes[j]
                dx = b.x - a.x
                dy = b.y - a.y
                ox = (a.w + b.w) / 2.0 + pad - abs(dx)
                oy = (a.h + b.h) / 2.0 + pad - abs(dy)
                if ox > 0 and oy > 0:
                    moved = True
                    if oy <= ox:
                        shift = (oy / 2.0 + 1.0) * (1.0 if dy >= 0 else -1.0)
                        a.y -= shift
                        b.y += shift
                    else:
                        shift = (ox / 2.0 + 1.0) * (1.0 if dx >= 0 else -1.0)
                        a.x -= shift
                        b.x += shift
        for b in boxes:
            b.x = clamp(b.x, x_min + b.w / 2.0 + 4.0, max(x_min + b.w / 2.0 + 4.0, x_max - b.w / 2.0 - 4.0))
            b.y = clamp(b.y, y_min + b.h / 2.0 + 4.0, max(y_min + b.h / 2.0 + 4.0, y_max - b.h / 2.0 - 4.0))
        if not moved:
            break


def _place_inline_curve_labels(
    svg: SVG,
    series_items: List[Tuple[List[Tuple[float, float]], str, str]],
    margin_l: float,
    margin_t: float,
    pw: float,
    ph: float,
) -> None:
    """جانمایی برچسب روی منحنی با بردار نرمال واحد n=(-dy,dx)/|..| + دفع تداخل."""
    boxes: List[_LabelBox] = []
    fs = 11.0
    for idx, (px_pts, label, color) in enumerate(series_items):
        if not label or len(px_pts) < 4:
            continue
        vis = [
            (k, p)
            for k, p in enumerate(px_pts)
            if (margin_l + 28 <= p[0] <= margin_l + pw - 28
                    and margin_t + 22 <= p[1] <= margin_t + ph - 22)
        ]
        if not vis:
            continue
        frac = 0.25 + 0.55 * ((idx + 0.5) / max(len(series_items), 1))
        chosen_pos = int(clamp(round(frac * (len(vis) - 1)), 0, len(vis) - 1))
        k, (ax_, ay_) = vis[chosen_pos]
        p_prev = px_pts[max(0, k - 2)]
        p_next = px_pts[min(len(px_pts) - 1, k + 2)]
        tx, ty = p_next[0] - p_prev[0], p_next[1] - p_prev[1]
        L = math.hypot(tx, ty) or 1.0
        nx, ny = -ty / L, tx / L
        if ny > 0:                       # ترجیح سمت بالا (y در SVG رو به پایین)
            nx, ny = -nx, -ny
        w_est = _visible_text_len(label) * fs * 0.62 + 12.0
        h_est = fs * 1.55
        lx = ax_ + nx * 18.0
        ly = ay_ + ny * 18.0
        boxes.append(_LabelBox(lx, ly, w_est, h_est, label, color, ax_, ay_))

    if not boxes:
        return
    _resolve_label_collisions(boxes, margin_l, margin_l + pw, margin_t, margin_t + ph)
    for b in boxes:
        dist = math.hypot(b.x - b.anchor_x, b.y - b.anchor_y)
        if dist > 26.0:
            svg.line(b.anchor_x, b.anchor_y, b.x, b.y, stroke=b.color,
                     sw=0.9, dash="3,2", op=0.65)
        svg.text_bg(b.x, b.y + 4.0, b.text, size=fs, fill=b.color,
                    border=b.color, weight="bold")


# ----------------------------------------------------------------------------
# بخش ۱: پارسر و رندرر 2بعدی PGFPlots
# ----------------------------------------------------------------------------
@dataclass
class Series2D:
    kind: str                      # 'func' | 'param' | 'points'
    expr: Optional[CompiledExpression] = None
    expr_y: Optional[CompiledExpression] = None
    points: List[Tuple[float, float]] = field(default_factory=list)
    color: Optional[str] = None
    dash: Optional[str] = None
    mark: Optional[str] = None
    only_marks: bool = False
    line_width: float = 2.4
    label: Optional[str] = None
    domain: Optional[Tuple[float, float]] = None
    samples: Optional[int] = None
    variable: str = "x"
    degrees: Optional[bool] = None


@dataclass
class AxisOpts:
    x_min: Optional[float] = None
    x_max: Optional[float] = None
    y_min: Optional[float] = None
    y_max: Optional[float] = None
    domain: Tuple[float, float] = (-5.0, 5.0)
    samples: int = 220
    xlabel: str = "x"
    ylabel: str = "y"
    title: str = ""
    grid: bool = True
    frame: bool = True
    axis_middle: bool = False
    y_log: bool = False
    x_log: bool = False
    degrees: bool = False
    legend_pos: str = "north east"
    inline_labels: bool = False
    restrict_y: Optional[Tuple[float, float]] = None
    vlines: List[float] = field(default_factory=list)


def _split_top(s: str, sep: str = ",") -> List[str]:
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "[{(":
            depth += 1
        elif ch in "]})":
            depth -= 1
        if ch == sep and depth == 0:
            out.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    out.append("".join(cur))
    return [p.strip() for p in out if p.strip()]


def _opt_value_num(raw: str) -> Optional[float]:
    raw = raw.strip().strip("{}")
    try:
        return safe_eval(raw, {})
    except Exception:
        return None


def _parse_axis_options(opts_raw: str, ax: AxisOpts) -> None:
    for part in _split_top(opts_raw):
        if "=" not in part:
            p = part.strip().lower()
            if p in ("inline labels", "inlinelabels"):
                ax.inline_labels = True
            elif p in ("center axes", "middle"):
                ax.axis_middle = True
                ax.frame = False
            continue
        key, val = part.split("=", 1)
        key = key.strip().lower()
        uv = val.strip().strip("{}").strip()
        if key == "domain":
            m = re.match(r"^([^:]+):([^:]+)$", uv)
            if m:
                a, b = _opt_value_num(m.group(1)), _opt_value_num(m.group(2))
                if a is not None and b is not None and b > a:
                    ax.domain = (a, b)
        elif key == "samples":
            v = _opt_value_num(uv)
            if v:
                ax.samples = int(clamp(v, 16, 4000))
        elif key in ("xmin", "xmax", "ymin", "ymax"):
            v = _opt_value_num(uv)
            if v is not None:
                setattr(ax, {"xmin": "x_min", "xmax": "x_max",
                             "ymin": "y_min", "ymax": "y_max"}[key], v)
        elif key in ("xlabel", "ylabel", "title"):
            setattr(ax, key, uv)
        elif key == "ymode":
            ax.y_log = uv.lower() == "log"
        elif key == "xmode":
            ax.x_log = uv.lower() == "log"
        elif key in ("trig format", "trig format plots") and uv.lower() in ("deg", "rad"):
            ax.degrees = uv.lower() == "deg"
        elif key == "grid":
            ax.grid = uv.lower() != "none"
        elif key in ("axis lines", "axislines", "spines"):
            low = uv.lower()
            if low in ("middle", "center"):
                ax.axis_middle = True
                ax.frame = False
            elif low == "none":
                ax.frame = False
                ax.axis_middle = False
            else:
                ax.frame = True
        elif key in ("inline labels", "inlinelabels"):
            ax.inline_labels = uv.lower() in ("true", "1", "yes")
        elif key in ("legend pos", "legend style"):
            m = re.search(r"(north|south)( east| west)?", uv.lower())
            if m:
                ax.legend_pos = (m.group(1) + (m.group(2) or "")).strip()
        elif key == "restrict y to domain":
            m = re.match(r"^([^:]+):([^:]+)$", uv)
            if m:
                a, b = _opt_value_num(m.group(1)), _opt_value_num(m.group(2))
                if a is not None and b is not None:
                    ax.restrict_y = (a, b)
        elif key in ("vlines", "ref lines"):
            for tok in re.split(r"[,;\s]+", uv):
                v = _opt_value_num(tok)
                if v is not None:
                    ax.vlines.append(v)


_ADDPLOT_RE = re.compile(r"\\addplot\s*\+?\s*(\[[^\]]*\])?", re.IGNORECASE)
_LEGEND_RE = re.compile(r"\\addlegendentry\s*(?:\[[^\]]*\])?\s*\{", re.IGNORECASE)
_COORD_RE = re.compile(r"\(\s*([^,()\s]+)\s*[,;]\s*([^,()\s]+)\s*\)")


def _parse_series_opts(raw: str, s: Series2D) -> None:
    for part in _split_top(raw):
        p = part.strip().lower()
        if not p:
            continue
        if "=" in p:
            k, v = p.split("=", 1)
            k, v = k.strip(), v.strip().strip("{}")
            if k in ("color", "draw", "col"):
                s.color = v
            elif k == "mark":
                s.mark = v if v != "none" else None
            elif k in ("line width", "linewidth"):
                m = re.match(r"^([0-9.]+)", v)
                if m:
                    s.line_width = clamp(float(m.group(1)) * 2.0, 0.6, 8.0)
            elif k == "domain":
                mm = re.match(r"^([^:]+):([^:]+)$", v)
                if mm:
                    a, b = _opt_value_num(mm.group(1)), _opt_value_num(mm.group(2))
                    if a is not None and b is not None:
                        s.domain = (a, b)
            elif k == "samples":
                vv = _opt_value_num(v)
                if vv:
                    s.samples = int(clamp(vv, 8, 4000))
            elif k == "variable":
                s.variable = v or "x"
            elif k in ("trig format", "trig format plots") and v in ("deg", "rad"):
                s.degrees = v == "deg"
            elif k == "label":
                s.label = v
            elif k == "dash pattern":
                s.dash = "6,4"
            continue
        if p in ("dashed", "densely dashed", "loosely dashed"):
            s.dash = "6,4" if p == "dashed" else ("3.5,3" if p == "densely dashed" else "9,6")
        elif p in ("dotted", "densely dotted"):
            s.dash = "1.6,2.6"
        elif p == "thick":
            s.line_width = 2.8
        elif p == "very thick":
            s.line_width = 3.4
        elif p in ("only marks", "scatter", "onlymarks"):
            s.only_marks = True
            s.mark = s.mark or "*"
        elif p in NAMED_COLORS or ("!" in p and p.split("!", 1)[0] in NAMED_COLORS) or _HEX_RE.match(p):
            s.color = p
        elif p in ("*", "o", "x", "+", "square*", "square", "triangle*"):
            s.mark = p


def _match_parametric(chunk: str) -> Optional[Tuple[str, str]]:
    """تشخیص فرم پارامتری pgfplots: ( {fx(t)} , {fy(t)} ) با آکولاد متوازن."""
    i = chunk.find("(")
    while i != -1:
        j = i + 1
        while j < len(chunk) and chunk[j] in " \t\n":
            j += 1
        if j < len(chunk) and chunk[j] == "{":
            try:
                g1, j2 = _match_brace(chunk, j)
            except EvalError:
                return None
            while j2 < len(chunk) and chunk[j2] in " \t\n,":
                j2 += 1
            if j2 < len(chunk) and chunk[j2] == "{":
                try:
                    g2, _ = _match_brace(chunk, j2)
                except EvalError:
                    return None
                return g1, g2
        i = chunk.find("(", i + 1)
    return None


def _extract_balanced_braces_in_chunk(chunk: str) -> Optional[str]:
    """استخراج دقیق بیرونی‌ترین گروه {...} متوازن (رفع BUG-03)."""
    pos = chunk.find("{")
    if pos == -1:
        return None
    try:
        inner, _ = _match_brace(chunk, pos)
        return inner
    except EvalError:
        return None


def _pgf_table(src: str, options: str) -> List[Tuple[float, float]]:
    opts = {key.strip().lower(): value.strip().strip("{}")
            for option in _split_top(options) for key, sep, value in [option.partition("=")] if sep}
    if "x expr" in opts or "y expr" in opts:
        raise EvalError("عبارت محاسباتی ستون جدول پشتیبانی نمی‌شود")
    separators = {"comma": ",", "semicolon": ";", "tab": "\t", "space": None}
    separator = opts.get("col sep", "space")
    if separator not in separators:
        raise EvalError(f"جداکنندهٔ جدول «{separator}» پشتیبانی نمی‌شود")
    sep = separators[separator]
    lines = src.split(r"\\") if opts.get("row sep") == r"\\" else src.splitlines()
    rows = [next(csv.reader([line], delimiter=sep, skipinitialspace=True)) if sep else line.split()
            for line in lines if line.strip()]
    if not rows:
        raise EvalError("جدول فاقد داده است")
    header_mode = opts.get("header", "has colnames").lower()

    def numeric(value: str) -> bool:
        try:
            float(value)
        except ValueError:
            return False
        return True

    has_header = header_mode != "false" and not all(numeric(value) for value in rows[0])
    header = [cell.strip() for cell in rows.pop(0)] if has_header else []

    def column(key: str, default: int) -> int:
        if key in opts:
            if opts[key] not in header:
                raise EvalError(f"ستون «{opts[key]}» در جدول تعریف نشده است")
            return header.index(opts[key])
        index = int(opts.get(key + " index", default))
        if index < 0:
            raise EvalError("شمارهٔ ستون جدول باید نامنفی باشد")
        return index

    x, y = column("x", 0), column("y", 1)
    points = []
    for row in rows:
        if len(row) <= max(x, y):
            raise EvalError("تعداد ستون‌های یکی از سطرهای جدول کافی نیست")
        points.append((float(row[x]), float(row[y])))
    if not points:
        raise EvalError("جدول فاقد داده است")
    return points


def parse_pgfplots(code: str) -> Tuple[AxisOpts, List[Series2D]]:
    series: List[Series2D] = []
    clean_code = _strip_tex_line_comments(code)
    ax = AxisOpts(degrees=bool(re.search(r"\\addplot\b", clean_code)))
    m_axis = re.search(r"\\begin\{axis\}\s*(\[[^\]]*\])?", clean_code, re.IGNORECASE)
    body = clean_code
    if m_axis:
        ax.degrees = True
        if m_axis.group(1):
            _parse_axis_options(m_axis.group(1)[1:-1], ax)
        end = clean_code.find(r"\end{axis}", m_axis.end())
        body = clean_code[m_axis.end(): end if end != -1 else len(clean_code)]
    else:
        m_opt = re.match(r"^\s*\[([^\]]*)\]", clean_code)
        if m_opt and r"\addplot" not in clean_code[: m_opt.end()]:
            _parse_axis_options(m_opt.group(1), ax)
            body = clean_code[m_opt.end():]

    matches = list(_ADDPLOT_RE.finditer(body))
    if not matches:
        inner = _extract_balanced_braces_in_chunk(body) or body.strip().rstrip(";")
        if inner:
            s = Series2D(kind="func")
            s.expr = compile_expression(inner, degrees=ax.degrees)
            series.append(s)
        return ax, series
    for idx, m in enumerate(matches):
        opts_raw = m.group(1)[1:-1] if m.group(1) else ""
        chunk = body[m.end(): matches[idx + 1].start() if idx + 1 < len(matches) else len(body)]
        s = Series2D(kind="func")
        _parse_series_opts(opts_raw, s)
        legend = _LEGEND_RE.search(chunk)
        if legend:
            if s.label is None:
                s.label = _match_brace(chunk, legend.end() - 1)[0].strip()
            chunk = chunk[:legend.start()]

        m_coord = re.search(r"coordinates\s*\{", chunk, re.I)
        m_table = re.search(r"table\s*(?:\[([^\]]*)\])?\s*\{", chunk, re.I)
        m_par = _match_parametric(chunk)
        degrees = ax.degrees if s.degrees is None else s.degrees
        try:
            if m_coord:
                src, _ = _match_brace(chunk, m_coord.end() - 1)
                s.kind = "points"
                s.points = [(float(a), float(b)) for a, b in _COORD_RE.findall(src)]
                if not s.points or _COORD_RE.sub("", src).strip():
                    raise EvalError("مختصات سری معتبر نیست")
            elif m_table:
                tbl, _ = _match_brace(chunk, m_table.end() - 1)
                s.kind = "points"
                s.points = _pgf_table(tbl, m_table[1] or "")
            elif m_par:
                s.expr = compile_expression(m_par[0], degrees=degrees)
                s.expr_y = compile_expression(m_par[1], degrees=degrees)
                s.kind = "param"
                s.variable = s.variable if s.variable != "x" else "t"
            else:
                expr_str = _extract_balanced_braces_in_chunk(chunk)
                if not expr_str:
                    raise EvalError("عبارت، جدول یا مختصات سری موجود نیست")
                s.expr = compile_expression(expr_str, degrees=degrees)
                if set(s.expr.variables) - {s.variable}:
                    raise EvalError("عبارت سری متغیر تعریف‌نشده دارد")
        except (EvalError, ValueError) as exc:
            raise RenderError(f"سری {idx + 1} نمودار: {exc}") from exc
        series.append(s)

    legend_list = re.search(r"\\legend\s*\{", body)
    if legend_list:
        labels = _split_top(_match_brace(body, legend_list.end() - 1)[0])
        for s, label in zip(series, labels):
            if s.label is None:
                s.label = label.strip("{}")
    return ax, series


# ----------------------------------------------------------------------------
# نمونه‌برداری تطبیقی + تشخیص مجانب
# ----------------------------------------------------------------------------
def _sample_func(expr: CompiledExpression, var: str, x0: float, x1: float,
                 n: int, nan_ok: bool = True) -> List[Tuple[float, float]]:
    n = max(2, n)
    step = (x1 - x0) / (n - 1)
    pts: List[Tuple[float, float]] = []
    for i in range(n):
        xv = x0 + i * step
        pts.append((xv, expr.evaluate({var: xv}, nan_on_error=nan_ok)))
    return pts


def _refine(pts: List[Tuple[float, float]], expr: CompiledExpression, var: str,
            sx: Callable[[float], float], sy: Callable[[float], float],
            tol_px: float = 1.1, max_depth: int = 3, cap: int = 4000) -> List[Tuple[float, float]]:
    out: List[Tuple[float, float]] = []
    for i in range(len(pts) - 1):
        out.append(pts[i])
        if len(out) > cap:
            out.extend(pts[i + 1:])
            return out
        _refine_seg(pts[i], pts[i + 1], expr, var, sx, sy, tol_px, max_depth, out, cap)
    out.append(pts[-1])
    return out


def _refine_seg(a, b, expr, var, sx, sy, tol, depth, out, cap):
    if depth <= 0 or len(out) > cap:
        return
    ax_, ay_ = a
    bx_, by_ = b
    if not (math.isfinite(ay_) and math.isfinite(by_)):
        return
    mx = (ax_ + bx_) / 2.0
    my = expr.evaluate({var: mx}, nan_on_error=True)
    if not math.isfinite(my):
        return
    pax, pay = sx(ax_), sy(ay_)
    pbx, pby = sx(bx_), sy(by_)
    pmx, pmy = sx(mx), sy(my)
    if not (math.isfinite(pay) and math.isfinite(pby) and math.isfinite(pmy)):
        return
    dx, dy = pbx - pax, pby - pay
    L2 = dx * dx + dy * dy
    if L2 < 1e-9:
        dev = math.hypot(pmx - pax, pmy - pay)
    else:
        t = clamp(((pmx - pax) * dx + (pmy - pay) * dy) / L2, 0.0, 1.0)
        dev = math.hypot(pmx - (pax + t * dx), pmy - (pay + t * dy))
    if dev > tol:
        _refine_seg(a, (mx, my), expr, var, sx, sy, tol, depth - 1, out, cap)
        out.append((mx, my))
        _refine_seg((mx, my), b, expr, var, sx, sy, tol, depth - 1, out, cap)


def _domain_boundary_pole(expr: CompiledExpression, var: str,
                          x_nan: float, x_fin: float, thresh: float) -> Optional[float]:
    """مرز دامنه (مثل ln(x) در 0): تنصیف تا مرز NaN/finite و آزمون بزرگ‌بودن |f|."""
    lo, hi = x_nan, x_fin
    for _ in range(40):
        mid = (lo + hi) / 2.0
        g = expr.evaluate({var: mid}, nan_on_error=True)
        if math.isfinite(g):
            hi = mid
        else:
            lo = mid
    g_near = expr.evaluate({var: hi}, nan_on_error=True)
    if math.isfinite(g_near) and abs(g_near) > thresh:
        return (lo + hi) / 2.0
    return None


def _detect_poles(pts: List[Tuple[float, float]], expr: CompiledExpression, var: str,
                  y_lo: float, y_hi: float) -> List[float]:
    """مجانب قائم: قطب فرد (1/x)، قطب زوج (1/x^2) و مرز دامنه (ln x)."""
    abs_vals = sorted(abs(y) for _, y in pts if math.isfinite(y))
    if not abs_vals:
        return []
    p90 = percentile(abs_vals, 0.90) or 1.0
    poles: List[float] = []
    span = max(y_hi - y_lo, 1e-9)
    thresh = max(6.0 * p90, 4.0 * span)
    boundary_thresh = max(10.0, 2.0 * span)

    def _add(px: float, tol: float) -> None:
        if all(abs(px - q) > tol for q in poles):
            poles.append(px)

    for i in range(len(pts) - 1):
        x1, y1 = pts[i]
        x2, y2 = pts[i + 1]
        f1, f2 = math.isfinite(y1), math.isfinite(y2)
        if not f1 and f2:
            px = _domain_boundary_pole(expr, var, x1, x2, boundary_thresh)
            if px is not None:
                _add(px, max((x2 - x1) * 0.6, 1e-5))
            continue
        if f1 and not f2:
            px = _domain_boundary_pole(expr, var, x2, x1, boundary_thresh)
            if px is not None:
                _add(px, max((x2 - x1) * 0.6, 1e-5))
            continue
        if not (f1 and f2):
            continue
        odd_pole = (y1 * y2 < 0) and (max(abs(y1), abs(y2)) > thresh)
        even_pole = False
        if i > 0 and i + 2 < len(pts):
            y0, y3 = pts[i - 1][1], pts[i + 2][1]
            if (math.isfinite(y0) and math.isfinite(y3)
                    and y1 * y2 > 0
                    and max(abs(y1), abs(y2)) > thresh
                    and (y1 - y0) * (y3 - y2) < 0):
                even_pole = True
        if odd_pole or even_pole:
            lo, hi = x1, x2
            for _ in range(36):
                mid = (lo + hi) / 2.0
                g = expr.evaluate({var: mid}, nan_on_error=True)
                if not math.isfinite(g) or abs(g) > 1e12:
                    lo = hi = mid
                    break
                if odd_pole:
                    g1 = expr.evaluate({var: lo}, nan_on_error=True)
                    if math.isfinite(g1) and g1 != 0 and g != 0 and (1.0 / g1) * (1.0 / g) < 0:
                        hi = mid
                    else:
                        lo = mid
                else:
                    gl = expr.evaluate({var: (lo + mid) / 2.0}, nan_on_error=True)
                    gr = expr.evaluate({var: (mid + hi) / 2.0}, nan_on_error=True)
                    if not math.isfinite(gl) or (math.isfinite(gr) and abs(gl) >= abs(gr)):
                        hi = mid
                    else:
                        lo = mid
            _add((lo + hi) / 2.0, max((x2 - x1) * 0.6, 1e-5))
    return poles


def _detect_h_asymptotes(expr: CompiledExpression, var: str) -> List[float]:
    out: List[float] = []
    for sgn in (1.0, -1.0):
        vals = []
        ok = True
        for mag in (1e4, 1e5, 1e6):
            v = expr.evaluate({var: sgn * mag}, nan_on_error=True)
            if not math.isfinite(v):
                ok = False
                break
            vals.append(v)
        if ok and abs(vals[2] - vals[1]) <= 1e-6 * max(1.0, abs(vals[2])):
            if all(abs(vals[2] - prev) > 1e-5 for prev in out):
                out.append(vals[2])
    return out


def _draw_mark(svg: SVG, kind: str, px: float, py: float, color: str, r: float = 3.4):
    if kind == "*":
        svg.circle(px, py, r, fill=color)
    elif kind == "o":
        svg.circle(px, py, r, fill="#ffffff", stroke=color, sw=1.8)
    elif kind == "x":
        svg.line(px - r, py - r, px + r, py + r, stroke=color, sw=1.8, cap="round")
        svg.line(px - r, py + r, px + r, py - r, stroke=color, sw=1.8, cap="round")
    elif kind == "+":
        svg.line(px - r, py, px + r, py, stroke=color, sw=1.8, cap="round")
        svg.line(px, py - r, px, py + r, stroke=color, sw=1.8, cap="round")
    elif kind in ("square*", "square"):
        svg.rect(px - r, py - r, 2 * r, 2 * r,
                 fill=color if kind == "square*" else "#ffffff", stroke=color, sw=1.6)
    elif kind == "triangle*":
        svg.poly([(px, py - r * 1.2), (px - r * 1.1, py + r * 0.9), (px + r * 1.1, py + r * 0.9)],
                 fill=color)


# ----------------------------------------------------------------------------
# رندرر نمودار 2بعدی
# ----------------------------------------------------------------------------
def _log_bounds(lo: Optional[float], hi: Optional[float], values: Sequence[float], axis: str):
    logs = [math.log10(value) for value in values if math.isfinite(value) and value > 0]
    if not logs or (lo is not None and lo <= 0) or (hi is not None and hi <= 0):
        raise RenderError(f"محور لگاریتمی {axis} به داده و حدود مثبت نیاز دارد")
    default_lo, default_hi, _ = robust_range(logs, 0.06, clip_outliers=False)
    lo_log = default_lo if lo is None else math.log10(lo)
    hi_log = default_hi if hi is None else math.log10(hi)
    lo_log, hi_log = max(-323.0, lo_log), min(308.0, hi_log)
    if hi_log <= lo_log:
        raise RenderError(f"بازهٔ محور {axis} صعودی نیست")
    return lo_log, hi_log


def _log_ticks(lo: float, hi: float) -> List[float]:
    first, last = math.ceil(lo - 1e-10), math.floor(hi + 1e-10)
    if first > last:
        return [10.0 ** (lo + (hi - lo) * i / 3) for i in range(4)]
    return [10.0 ** k for k in range(first, last + 1, max(1, math.ceil((last - first) / 8)))]


def build_plot2d_svg(code: str, width: int = 760, height: int = 500) -> SVG:
    ax, series = parse_pgfplots(code)
    if not series:
        raise RenderError("هیچ دستور \\addplot معتبری در کد 2بعدی یافت نشد")

    # --- محدوده x ---
    original_x_min, original_x_max = ax.x_min, ax.x_max
    xs_data: List[float] = []
    for s in series:
        if s.kind == "points":
            xs_data.extend(p[0] for p in s.points)
        elif s.kind == "param":
            dom = s.domain or ax.domain
            tmp = _sample_func(s.expr, s.variable, dom[0], dom[1], 80)
            xs_data.extend(x for _, x in tmp if math.isfinite(x))
    if ax.x_min is None or ax.x_max is None:
        lo, hi = robust_range(xs_data, 0.05, clip_outliers=False)[:2] if xs_data else ax.domain
        ax.x_min = lo if ax.x_min is None else ax.x_min
        ax.x_max = hi if ax.x_max is None else ax.x_max
    linear_x_bounds = ax.x_min, ax.x_max

    # --- نمونه‌برداری اولیه ---
    raw_series: List[List[Tuple[float, float]]] = []
    for s in series:
        if s.kind == "func":
            dom = s.domain or ax.domain
            n = s.samples or ax.samples
            raw_series.append(_sample_func(s.expr, s.variable, dom[0], dom[1], min(n, 1200)))
        elif s.kind == "param":
            dom = s.domain or ax.domain
            n = s.samples or max(ax.samples, 300)
            ts = _sample_func(s.expr, s.variable, dom[0], dom[1], min(n, 2000))
            ys = [s.expr_y.evaluate({s.variable: t}, nan_on_error=True) for t, _ in ts]
            raw_series.append([(x, y) for (_, x), y in zip(ts, ys)])
        else:
            raw_series.append(list(s.points))

    if ax.x_log:
        ix0, ix1 = _log_bounds(
            original_x_min, original_x_max, [x for pts in raw_series for x, _ in pts], "X",
        )
        ax.x_min, ax.x_max = 10.0 ** ix0, 10.0 ** ix1
    else:
        ix0, ix1 = linear_x_bounds
        if not math.isfinite(ix1 - ix0) or ix1 <= ix0:
            raise RenderError("بازهٔ محور X صعودی نیست")

    for i, points in enumerate(raw_series, 1):
        if not any(math.isfinite(x) and math.isfinite(y)
                   and (not ax.x_log or x > 0) and (not ax.y_log or y > 0) for x, y in points):
            raise RenderError(f"سری {i} در بازهٔ نمودار دادهٔ معتبر ندارد")

    ys_all = [y for pts in raw_series for x, y in pts
              if math.isfinite(y) and (not ax.x_log or x > 0)]
    if ax.restrict_y:
        ys_all = [y for y in ys_all if ax.restrict_y[0] <= y <= ax.restrict_y[1]] or ys_all

    # --- بازه y (در فضای لگاریتمی برای ymode=log) ---
    if ax.y_log:
        iy0, iy1 = _log_bounds(ax.y_min, ax.y_max, ys_all, "Y")
        ax.y_min, ax.y_max = 10.0 ** iy0, 10.0 ** iy1
    else:
        if ax.y_min is None or ax.y_max is None:
            lo, hi, clipped = robust_range(ys_all)
            ax.y_min = lo if ax.y_min is None else ax.y_min
            ax.y_max = hi if ax.y_max is None else ax.y_max
            if clipped:
                logger.info("بازه y به‌دلیل مجانب/دورافتاده برش صدکی شد")
        iy0, iy1 = ax.y_min, ax.y_max
        if not math.isfinite(iy1 - iy0) or iy1 <= iy0:
            raise RenderError("بازهٔ محور Y صعودی نیست")

    # --- نگاشت مختصات ---
    margin_l = 74.0 if ax.ylabel and not ax.axis_middle else 60.0
    margin_r = 28.0
    margin_t = 54.0 if ax.title else 36.0
    margin_b = 52.0 if not ax.axis_middle else 34.0
    pw = max(width - margin_l - margin_r, 60.0)
    ph = max(height - margin_t - margin_b, 60.0)

    y_to_internal = (lambda v: math.log10(v) if v > 0 else math.nan) if ax.y_log else (lambda v: v)
    def sx(x: float) -> float:
        if ax.x_log:
            if x <= 0:
                return math.nan
            x = math.log10(x)
        return margin_l + (x - ix0) / (ix1 - ix0) * pw

    def sy(y: float) -> float:
        iv = y_to_internal(y)
        if not math.isfinite(iv):
            return math.nan
        return margin_t + (1.0 - (iv - iy0) / (iy1 - iy0)) * ph

    svg = SVG(width, height)
    xt, xstep = (_log_ticks(ix0, ix1), 0.0) if ax.x_log else nice_ticks(
        ax.x_min, ax.x_max, max(4, int(pw / 90)),
    )
    if ax.y_log:
        yt, ystep = _log_ticks(iy0, iy1), 0.0
    else:
        yt, ystep = nice_ticks(ax.y_min, ax.y_max, max(4, int(ph / 60)))

    if ax.grid:
        for v in xt:
            px = sx(v)
            svg.line(px, margin_t, px, margin_t + ph, stroke="#e2e8f0", sw=1.0, dash="3,3")
        for v in yt:
            py = sy(v)
            if math.isfinite(py) and margin_t - 0.5 <= py <= margin_t + ph + 0.5:
                svg.line(margin_l, py, margin_l + pw, py, stroke="#e2e8f0", sw=1.0, dash="3,3")

    x0_vis = ax.x_min <= 0 <= ax.x_max
    y0_vis = (not ax.y_log) and (ax.y_min <= 0 <= ax.y_max)
    if ax.axis_middle:
        x_axis_y = sy(0.0) if y0_vis else (margin_t + ph)
        y_axis_x = sx(0.0) if x0_vis else margin_l
        svg.line(margin_l, x_axis_y, margin_l + pw + 8, x_axis_y, stroke="#0f172a", sw=1.6)
        svg.arrow_head(margin_l + pw + 10, x_axis_y, 0.0, "#0f172a", 8.0)
        svg.line(y_axis_x, margin_t + ph, y_axis_x, margin_t - 8, stroke="#0f172a", sw=1.6)
        svg.arrow_head(y_axis_x, margin_t - 10, -math.pi / 2.0, "#0f172a", 8.0)
    else:
        if x0_vis:
            svg.line(sx(0), margin_t, sx(0), margin_t + ph, stroke="#94a3b8", sw=1.3)
        if y0_vis:
            svg.line(margin_l, sy(0), margin_l + pw, sy(0), stroke="#94a3b8", sw=1.3)

    for vx in ax.vlines:
        if ax.x_min <= vx <= ax.x_max:
            svg.line(sx(vx), margin_t, sx(vx), margin_t + ph,
                     stroke="#64748b", sw=1.2, dash="5,4", op=0.8)

    # --- سری‌ها (clip + شکست در مجانب) ---
    svg.clip_begin("plotarea", margin_l, margin_t, pw, ph)
    pole_xs: List[float] = []
    inline_label_data: List[Tuple[List[Tuple[float, float]], str, str]] = []

    y_clip_lo = ax.y_min - 2.5 * (ax.y_max - ax.y_min)
    y_clip_hi = ax.y_max + 2.5 * (ax.y_max - ax.y_min)
    i_clip_lo = iy0 - 2.5 * (iy1 - iy0)
    i_clip_hi = iy1 + 2.5 * (iy1 - iy0)

    for i, s in enumerate(series):
        color = to_hex(s.color, i)
        pts = raw_series[i]
        series_poles: List[float] = []
        if s.kind == "func":
            dom = s.domain or ax.domain
            pts = [(x, y) for x, y in pts if dom[0] - 1e-12 <= x <= dom[1] + 1e-12]
            pts = _refine(pts, s.expr, s.variable, sx, sy)
            series_poles = _detect_poles(pts, s.expr, s.variable, ax.y_min, ax.y_max)
            pole_xs.extend(series_poles)
            for hv in _detect_h_asymptotes(s.expr, s.variable):
                py = sy(hv)
                if math.isfinite(py) and margin_t <= py <= margin_t + ph:
                    svg.line(margin_l, py, margin_l + pw, py, stroke=color,
                             sw=1.1, dash="8,5", op=0.55)

        if s.only_marks:
            px_pts: List[Tuple[float, float]] = []
            for x, y in pts:
                if math.isfinite(x) and (not ax.x_log or x > 0) and math.isfinite(y):
                    py = sy(y)
                    if math.isfinite(py):
                        px = sx(x)
                        _draw_mark(svg, s.mark or "*", px, py, color)
                        px_pts.append((px, py))
            if s.label:
                inline_label_data.append((px_pts, s.label, color))
            continue

        cmds: List[str] = []
        px_pts_vis: List[Tuple[float, float]] = []
        pen = False
        prev_out: Optional[int] = None
        prev_x: Optional[float] = None

        for x, y in pts:
            if not (math.isfinite(x) and math.isfinite(y)):
                pen = False
                prev_out = None
                prev_x = None
                continue
            if (ax.x_log and x <= 0) or (ax.y_log and y <= 0):
                pen = False
                prev_out = None
                prev_x = None
                continue
            if prev_x is not None and any(min(prev_x, x) <= pxv <= max(prev_x, x)
                                          for pxv in series_poles):
                pen = False
            prev_x = x

            if ax.y_log:
                iv = math.log10(y)
                out_side = 1 if iv > i_clip_hi else (-1 if iv < i_clip_lo else None)
            else:
                out_side = 1 if y > y_clip_hi else (-1 if y < y_clip_lo else None)
            if out_side is not None and prev_out is not None:
                pen = False
                prev_out = out_side
                continue

            yc = clamp(y, y_clip_lo, y_clip_hi) if not ax.y_log else y
            py = sy(yc)
            if not math.isfinite(py):
                pen = False
                prev_out = None
                continue
            px = clamp(sx(x), -2000.0, width + 2000.0)
            py = clamp(py, -2000.0, height + 2000.0)
            cmds.append(f"{'M' if not pen else 'L'} {px:.2f} {py:.2f}")
            pen = True
            prev_out = out_side
            if margin_l <= px <= margin_l + pw and margin_t <= py <= margin_t + ph:
                px_pts_vis.append((px, py))

        if len(cmds) == 1 and px_pts_vis:
            _draw_mark(svg, s.mark or "*", *px_pts_vis[0], color, r=3.0)
        elif cmds:
            svg.path(" ".join(cmds), stroke=color, sw=s.line_width, dash=s.dash)
        if s.mark:
            step_m = max(1, len(pts) // 60)
            for j in range(0, len(pts), step_m):
                x, y = pts[j]
                if math.isfinite(y) and math.isfinite(x) and (not ax.x_log or x > 0):
                    py = sy(y)
                    if math.isfinite(py) and margin_t - 5 <= py <= margin_t + ph + 5:
                        _draw_mark(svg, s.mark, sx(x), py, color, r=3.0)
        if s.label:
            inline_label_data.append((px_pts_vis, s.label, color))

    for pxv in pole_xs:
        if ax.x_min <= pxv <= ax.x_max:
            svg.line(sx(pxv), margin_t, sx(pxv), margin_t + ph,
                     stroke="#dc2626", sw=1.1, dash="7,5", op=0.6)
    svg.clip_end()

    # --- قاب و تیک‌ها ---
    if ax.frame:
        svg.rect(margin_l, margin_t, pw, ph, stroke="#0f172a", sw=1.5)

    x_tick_y = sy(0.0) if (ax.axis_middle and y0_vis) else (margin_t + ph)
    y_tick_x = sx(0.0) if (ax.axis_middle and x0_vis) else margin_l

    for v in xt:
        if ax.axis_middle and abs(v) < 1e-12:
            continue
        px = sx(v)
        svg.line(px, x_tick_y, px, x_tick_y + 5, stroke="#0f172a", sw=1.2)
        svg.text(px, x_tick_y + 18, f"{v:.4g}" if ax.x_log else fmt_num(v, xstep),
                 size=10.5, anchor="middle",
                 fill="#334155", halo=2.0)

    for v in yt:
        if ax.axis_middle and abs(v) < 1e-12:
            continue
        py = sy(v)
        if not math.isfinite(py) or not (margin_t - 0.5 <= py <= margin_t + ph + 0.5):
            continue
        svg.line(y_tick_x - 5, py, y_tick_x, py, stroke="#0f172a", sw=1.2)
        lbl = f"{v:.4g}" if ax.y_log else fmt_num(v, ystep)
        svg.text(y_tick_x - 8, py + 4, lbl, size=10.5, anchor="end",
                 fill="#334155", halo=2.0, math_fmt=ax.y_log)

    if ax.axis_middle:
        svg.text(margin_l + pw + 12, x_tick_y + 4, ax.xlabel, size=12.5, anchor="start",
                 fill="#0f172a", weight="bold", math_fmt=True)
        svg.text(y_tick_x, margin_t - 15, ax.ylabel, size=12.5, anchor="middle",
                 fill="#0f172a", weight="bold", math_fmt=True)
    else:
        svg.text(margin_l + pw / 2, height - 12, ax.xlabel, size=12.5, anchor="middle",
                 fill="#0f172a", weight="bold", math_fmt=True)
        svg.text(18, margin_t + ph / 2, ax.ylabel, size=12.5, anchor="middle",
                 fill="#0f172a", weight="bold", rotate=-90, math_fmt=True)

    if ax.title:
        svg.text(margin_l + pw / 2, 24, ax.title, size=14.5, anchor="middle",
                 fill="#0f172a", weight="bold", math_fmt=True)

    # --- برچسب درون‌منحنی یا Legend ---
    if ax.inline_labels and inline_label_data:
        _place_inline_curve_labels(svg, inline_label_data, margin_l, margin_t, pw, ph)
    else:
        entries = [(to_hex(s.color, i), s.label, s.mark, s.dash)
                   for i, s in enumerate(series) if s.label]
        if entries:
            fs = 11.2
            w_box = max(_visible_text_len(e[1]) for e in entries) * fs * 0.62 + 54
            h_box = len(entries) * (fs + 9) + 12
            pos = ax.legend_pos
            bx = margin_l + pw - w_box - 10 if "west" not in pos else margin_l + 10
            by = margin_t + 10 if pos.startswith("north") else margin_t + ph - h_box - 10
            svg.rect(bx, by, w_box, h_box, fill="#ffffff", stroke="#cbd5e1",
                     sw=1.2, rx=6, op=0.94)
            for r_idx, (col, lab, mk, dash) in enumerate(entries):
                yy = by + 15 + r_idx * (fs + 9)
                svg.line(bx + 8, yy - 4, bx + 34, yy - 4, stroke=col, sw=2.4, dash=dash)
                if mk:
                    _draw_mark(svg, mk, bx + 21, yy - 4, col, r=3.0)
                svg.text(bx + 40, yy, lab, size=fs, fill="#0f172a", math_fmt=True)
    return svg


def render_plot2d(code: str, width: int = 760, height: int = 500, dpi: int = 150) -> bytes:
    return svg_to_png(build_plot2d_svg(code, width, height).finish(), dpi)


# ----------------------------------------------------------------------------
# بخش ۲: موتور منحنی‌های قطبی با تشخیص خودکار دوره گویا
# ----------------------------------------------------------------------------
def _lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b) if a and b else max(a, b, 1)


def detect_polar_period(expr: CompiledExpression, var: str = "theta") -> float:
    """دوره بسته‌شدن منحنی قطبی r(θ) برای فرکانس‌های گویا.

    sin(2.5θ) → 5/2 → 4π ؛ 2+sin(2.4θ) → 12/5 → 10π ؛ sin(8θ/5) → 8/5 → 10π
    """
    denoms: List[int] = [1]

    def _eval_sub(sub_node: Any, val: float) -> float:
        try:
            return CompiledExpression(expr.source, sub_node, (var,)).evaluate(
                {var: val}, nan_on_error=True)
        except Exception:
            return math.nan

    def _walk(nd: Any) -> None:
        c = nd.__class__
        if c is _Call and nd.name in ("sin", "cos", "tan", "sec", "csc", "cot") and len(nd.args) == 1:
            arg = nd.args[0]
            v0, v1, v2 = _eval_sub(arg, 0.0), _eval_sub(arg, 1.0), _eval_sub(arg, 2.0)
            if math.isfinite(v0) and math.isfinite(v1) and math.isfinite(v2):
                k = v1 - v0
                if abs((v2 - v1) - k) < 1e-6 and abs(k) > 1e-6:
                    fr = fractions.Fraction(abs(k)).limit_denominator(48)
                    if abs(abs(k) - float(fr)) < 1e-5:
                        denoms.append(fr.denominator)
        if c is _Bin:
            _walk(nd.left)
            _walk(nd.right)
        elif c is _Un:
            _walk(nd.operand)
        elif c is _Call:
            for a in nd.args:
                _walk(a)

    _walk(expr.root)
    q_lcm = 1
    for d in denoms:
        q_lcm = _lcm(q_lcm, d)
        if q_lcm > 12:
            q_lcm = 12
            break
    return 2.0 * math.pi * q_lcm


def build_polar_svg(code: str, width: int = 680, height: int = 640) -> SVG:
    """رندر منحنی قطبی (plot-polar): دوره خودکار، شعاع منفی، شبکه دایره‌ای."""
    clean = _strip_tex_line_comments(code).strip()
    title = ""
    t_min, t_max_override = 0.0, None
    curves: List[Tuple[CompiledExpression, str, Optional[str], Optional[str]]] = []

    if clean.startswith("{") and '"curves"' in clean:
        spec = json.loads(clean)
        title = str(spec.get("title", ""))
        if "domain" in spec:
            a, b = spec["domain"]
            t_min, t_max_override = _opt_value_num(str(a)), _opt_value_num(str(b))
        else:
            t_min = _opt_value_num(str(spec.get("theta_min", 0)))
            if "theta_max" in spec:
                t_max_override = _opt_value_num(str(spec["theta_max"]))
        if ("domain" in spec or "theta_max" in spec) and t_max_override is None:
            raise RenderError("پایان بازهٔ زاویه معتبر نیست")
        for item in spec.get("curves", []):
            if isinstance(item, str):
                curves.append((compile_expression(item),
                               _EXPR_PREFIX_RE.sub("", item, count=1).strip(), None, None))
            elif isinstance(item, dict):
                ex = str(item.get("expr") or item.get("r") or "")
                curves.append((compile_expression(ex), str(item.get("label") or ex),
                               item.get("color"), item.get("dash")))
    else:
        for ln in clean.splitlines():
            s = ln.strip().rstrip(";")
            if not s or s.startswith(r"\begin") or s.startswith(r"\end"):
                continue
            m_t = re.match(r"^title\s*[:=]\s*(.+)$", s, re.I)
            if m_t:
                title = m_t.group(1).strip().strip("{}")
                continue
            m_dom = re.match(r"^(domain|theta_max)\s*[:=]\s*(.+)$", s, re.I)
            if m_dom:
                a, sep, b = m_dom[2].partition(":")
                if sep and m_dom[1].lower() == "domain":
                    t_min = _opt_value_num(a)
                    t_max_override = _opt_value_num(b)
                else:
                    t_max_override = _opt_value_num(m_dom[2])
                if t_max_override is None:
                    raise RenderError("پایان بازهٔ زاویه معتبر نیست")
                continue
            s = re.sub(r"^\\addplot\s*(?:\[[^\]]*\])?\s*", "", s)
            lbl = _EXPR_PREFIX_RE.sub("", s, count=1).strip()
            curves.append((compile_expression(s), lbl, None, None))

    if not curves:
        raise RenderError("هیچ معادله قطبی معتبری در بلوک plot-polar یافت نشد")
    if t_min is None or not math.isfinite(t_min):
        raise RenderError("آغاز بازهٔ زاویه معتبر نیست")

    sampled: List[Tuple[List[Tuple[float, float]], str, str, Optional[str]]] = []
    max_r = 0.0
    for idx, (ex, lbl, col, dash) in enumerate(curves):
        var = "theta" if "theta" in ex.variables else (ex.variables[0] if ex.variables else "theta")
        span = detect_polar_period(ex, var) if t_max_override is None else t_max_override - t_min
        if not math.isfinite(span) or span <= 0:
            raise RenderError("بازهٔ زاویه باید صعودی و متناهی باشد")
        n_pts = int(clamp(span / (2.0 * math.pi) * 360, 360, 4000))
        pts: List[Tuple[float, float]] = []
        for k in range(n_pts + 1):
            th = t_min + span * (k / n_pts)
            rv = ex.evaluate({var: th}, nan_on_error=True)
            if math.isfinite(rv):
                # شعاع منفی به‌طور طبیعی روی جهت θ+π تصویر می‌شود
                pts.append((rv * math.cos(th), rv * math.sin(th)))
                max_r = max(max_r, abs(rv))
            else:
                pts.append((math.nan, math.nan))
        sampled.append((pts, lbl, to_hex(col, idx), dash))

    if max_r < 1e-9:
        max_r = 1.0
    r_ticks, r_step = nice_ticks(0.0, max_r * 1.06, 5)
    r_lim = max(r_ticks[-1] if r_ticks else max_r * 1.06, max_r * 1.04)

    svg = SVG(width, height)
    top_pad = 48.0 if title else 24.0
    cx = width / 2.0
    cy = top_pad + (height - top_pad - 36.0) / 2.0
    rad_px = max(min(width - 110.0, height - top_pad - 90.0) / 2.0, 40.0)

    for rt in r_ticks:
        if rt <= 0:
            continue
        rp = (rt / r_lim) * rad_px
        svg.circle(cx, cy, rp, stroke="#cbd5e1", sw=0.95,
                   dash="3,3" if rt < r_lim * 0.99 else None)
        svg.text(cx + rp * 0.707 + 4, cy - rp * 0.707 - 3, fmt_num(rt, r_step),
                 size=9.5, fill="#64748b", halo=2.0)

    for deg in range(0, 360, 30):
        ang = math.radians(deg)
        ex_x = cx + rad_px * math.cos(ang)
        ex_y = cy - rad_px * math.sin(ang)
        svg.line(cx, cy, ex_x, ex_y,
                 stroke="#e2e8f0" if deg % 90 else "#94a3b8",
                 sw=1.0 if deg % 90 else 1.2)
        lx = cx + (rad_px + 18.0) * math.cos(ang)
        ly = cy - (rad_px + 18.0) * math.sin(ang) + 4.0
        svg.text(lx, ly, f"{deg}°", size=10.0, anchor="middle", fill="#475569")

    svg.circle(cx, cy, rad_px, stroke="#334155", sw=1.4)

    for pts, lbl, col, dash in sampled:
        cmds: List[str] = []
        pen = False
        for xv, yv in pts:
            if not (math.isfinite(xv) and math.isfinite(yv)):
                pen = False
                continue
            px = cx + (xv / r_lim) * rad_px
            py = cy - (yv / r_lim) * rad_px
            cmds.append(f"{'M' if not pen else 'L'} {px:.2f} {py:.2f}")
            pen = True
        if cmds:
            svg.path(" ".join(cmds), stroke=col, sw=2.3, dash=dash)

    if title:
        svg.text(width / 2.0, 26, title, size=14.5, anchor="middle",
                 weight="bold", fill="#0f172a", math_fmt=True)
    if len(sampled) == 1 and not title:
        svg.text(width / 2.0, height - 12, f"r(θ) = {sampled[0][1]}", size=12.0,
                 anchor="middle", fill="#0f172a", math_fmt=True)
    return svg


def render_polar(code: str, width: int = 680, height: int = 640, dpi: int = 150) -> bytes:
    return svg_to_png(build_polar_svg(code, width, height).finish(), dpi)


# ----------------------------------------------------------------------------
# بخش ۳: نمودارهای چندپنلی همگام (plot-multi) و محورهای مایل (plot-oblique)
# ----------------------------------------------------------------------------
def build_multi_panel_svg(code: str, width: int = 760, height: int = 0) -> SVG:
    """چندپنلی با محور X مشترک و خطوط مرجع عمودی (JSON).

    کلیدها: title, xlabel, ylabel, domain, vlines, panel_height,
    panels:[{label, expr|points, color, peak, ymin, ymax, samples}]
    """
    spec = json.loads(code.strip())
    panels = spec.get("panels") or []
    if not panels:
        raise RenderError("بلوک plot-multi حداقل به یک پنل در کلید panels نیاز دارد")

    title = str(spec.get("title", ""))
    xlabel = str(spec.get("xlabel", "x"))
    ylabel = str(spec.get("ylabel", ""))
    dom = spec.get("domain", [0.0, 10.0])
    x_min, x_max = float(dom[0]), float(dom[1])
    if not math.isfinite(x_max - x_min) or x_max <= x_min:
        raise RenderError("بازهٔ محور X در plot-multi باید صعودی باشد")
    vlines = [float(v) for v in (spec.get("vlines") or [])]
    n_p = len(panels)
    panel_h = float(spec.get("panel_height", 130))
    gap = 12.0
    margin_l, margin_r = 68.0, 24.0
    margin_t = 48.0 if title else 20.0
    margin_b = 50.0
    padding = margin_t + margin_b + (n_p - 1) * gap
    if not math.isfinite(panel_h) or panel_h <= 0:
        raise RenderError("ارتفاع پنل باید مثبت باشد")
    if height > 0:
        panel_h = max(50.0, (height - padding) / n_p)
    total_h = math.ceil(padding + n_p * panel_h)
    pw = max(width - margin_l - margin_r, 60.0)
    svg = SVG(width, total_h)

    xt, xstep = nice_ticks(x_min, x_max, 7)

    def sx(x: float) -> float:
        return margin_l + (x - x_min) / (x_max - x_min) * pw

    for p_idx, pspec in enumerate(panels):
        top = margin_t + p_idx * (panel_h + gap)
        pts: List[Tuple[float, float]] = []
        if "points" in pspec:
            pts = [(float(a), float(b)) for a, b in pspec["points"]]
        elif "expr" in pspec:
            ex = compile_expression(str(pspec["expr"]))
            var = ex.variables[0] if ex.variables else "x"
            pts = _sample_func(ex, var, x_min, x_max, int(clamp(int(pspec.get("samples", 240)), 2, 4000)))
        if not pts:
            raise RenderError(f"پنل {p_idx + 1} فاقد داده یا عبارت است")
        ys = [y for _, y in pts if math.isfinite(y)]
        y_lo = float(pspec["ymin"]) if "ymin" in pspec else (min(ys) if ys else 0.0)
        if "ymax" in pspec:
            y_hi = float(pspec["ymax"])
        elif ys:
            y_hi = max(ys) + 0.12 * max(max(ys) - y_lo, 1e-6)
        else:
            y_hi = 1.0
        if y_hi <= y_lo:
            y_hi = y_lo + 1.0

        def sy(y: float, _top=top, _lo=y_lo, _hi=y_hi) -> float:
            return _top + (1.0 - (y - _lo) / (_hi - _lo)) * panel_h

        svg.rect(margin_l, top, pw, panel_h, fill="#ffffff", stroke="#334155", sw=1.2)
        for vx in xt:
            svg.line(sx(vx), top, sx(vx), top + panel_h, stroke="#e2e8f0", sw=0.85, dash="3,3")
        for vl in vlines:
            if x_min <= vl <= x_max:
                svg.line(sx(vl), top, sx(vl), top + panel_h,
                         stroke="#64748b", sw=1.1, dash="5,4")

        col = to_hex(pspec.get("color"), p_idx)
        cmds: List[str] = []
        pen = False
        for xv, yv in pts:
            if not (math.isfinite(xv) and math.isfinite(yv)):
                pen = False
                continue
            cmds.append(f"{'M' if not pen else 'L'} {sx(xv):.2f} {sy(yv):.2f}")
            pen = True
        if cmds:
            svg.clip_begin(f"panel{p_idx}", margin_l, top, pw, panel_h)
            svg.path(" ".join(cmds), stroke=col, sw=2.1)
            svg.clip_end()

        if "peak" in pspec:
            pk = float(pspec["peak"])
            if x_min <= pk <= x_max:
                svg.line(sx(pk), top, sx(pk), top + panel_h,
                         stroke=col, sw=1.1, dash="4,3", op=0.8)

        badge = str(pspec.get("label", f"({chr(97 + p_idx % 26)})"))
        svg.text_bg(margin_l + pw - 10, top + 18, badge, size=10.5,
                    anchor="end", fill="#0f172a", border="#cbd5e1")

        yt_p, ystep_p = nice_ticks(y_lo, y_hi, 3)
        for vy in yt_p:
            py = sy(vy)
            if top + 6 <= py <= top + panel_h - 4:
                svg.line(margin_l - 4, py, margin_l, py, stroke="#334155", sw=1.0)
                svg.text(margin_l - 7, py + 3.5, fmt_num(vy, ystep_p),
                         size=9.2, anchor="end", fill="#475569")

    bottom_y = margin_t + n_p * panel_h + (n_p - 1) * gap
    for vx in xt:
        px = sx(vx)
        svg.line(px, bottom_y, px, bottom_y + 5, stroke="#0f172a", sw=1.2)
        svg.text(px, bottom_y + 18, fmt_num(vx, xstep), size=10.5,
                 anchor="middle", fill="#334155")

    svg.text(margin_l + pw / 2.0, total_h - 10, xlabel, size=12.5,
             anchor="middle", weight="bold", fill="#0f172a", math_fmt=True)
    if ylabel:
        svg.text(18, margin_t + (bottom_y - margin_t) / 2.0, ylabel, size=12.5,
                 anchor="middle", weight="bold", fill="#0f172a", rotate=-90, math_fmt=True)
    if title:
        svg.text(margin_l + pw / 2.0, 26, title, size=14.5, anchor="middle",
                 weight="bold", fill="#0f172a", math_fmt=True)
    return svg


def build_oblique_svg(code: str, width: int = 680, height: int = 600) -> SVG:
    """محورهای مایل غیراورتوگونال (JSON).

    کلیدها: angle_deg, xlabel, ylabel, title, grid_range:[g0,g1],
    points:[{u,v,label,dual,color}], polygons:[[[u,v],...],...]
    """
    spec = json.loads(code.strip())
    angle = math.radians(float(spec.get("angle_deg", 60.0)))
    if not math.isfinite(angle) or abs(math.sin(angle)) < 1e-8:
        raise RenderError("زاویهٔ محورهای مایل باید دو جهت مستقل ایجاد کند")
    e1 = (1.0, 0.0)
    e2 = (math.cos(angle), math.sin(angle))
    gr = spec.get("grid_range", [-2, 2])
    g0, g1 = int(gr[0]), int(gr[1])
    if g1 <= g0:
        g1 = g0 + 1
    title = str(spec.get("title", ""))
    xlabel = str(spec.get("xlabel", "I_3"))
    ylabel = str(spec.get("ylabel", "Y"))

    def uv_to_xy(u: float, v: float) -> Tuple[float, float]:
        return (u * e1[0] + v * e2[0], u * e1[1] + v * e2[1])

    pts_spec = spec.get("points") or []
    polygons = [[(float(u), float(v)) for u, v in polygon] for polygon in spec.get("polygons", [])]
    all_xy = [uv_to_xy(u, v) for u in (g0, g1) for v in (g0, g1)]
    all_xy.extend(uv_to_xy(u, v) for polygon in polygons for u, v in polygon)
    all_xy.extend(uv_to_xy(u, v) for u, v in ((g0 - 0.3, 0), (g1 + 0.4, 0), (0, g0 - 0.3), (0, g1 + 0.4)))
    for pt in pts_spec:
        all_xy.append(uv_to_xy(float(pt["u"]), float(pt["v"])))

    xs = [p[0] for p in all_xy]
    ys = [p[1] for p in all_xy]
    span = max(max(xs) - min(xs), max(ys) - min(ys), 1.0)
    pad = 85.0
    scale = min(width - 2 * pad, height - 2 * pad) / span
    cx = width / 2.0 - ((min(xs) + max(xs)) / 2.0) * scale
    cy = height / 2.0 + ((min(ys) + max(ys)) / 2.0) * scale

    def to_px(u: float, v: float) -> Tuple[float, float]:
        x, y = uv_to_xy(u, v)
        return (cx + x * scale, cy - y * scale)

    svg = SVG(width, height)

    for k in range(g0, g1 + 1):
        p1, p2 = to_px(g0, k), to_px(g1, k)
        svg.line(p1[0], p1[1], p2[0], p2[1], stroke="#e2e8f0", sw=1.0, dash="4,3")
        q1, q2 = to_px(k, g0), to_px(k, g1)
        svg.line(q1[0], q1[1], q2[0], q2[1], stroke="#e2e8f0", sw=1.0, dash="4,3")

    a1, a2 = to_px(g0 - 0.3, 0), to_px(g1 + 0.4, 0)
    svg.line(a1[0], a1[1], a2[0], a2[1], stroke="#334155", sw=1.6)
    svg.arrow_head(a2[0], a2[1], 0.0, "#334155", 8.5)
    svg.text(a2[0] + 10, a2[1] + 4, xlabel, size=12.0, weight="bold",
             fill="#0f172a", math_fmt=True)

    b1, b2 = to_px(0, g0 - 0.3), to_px(0, g1 + 0.4)
    svg.line(b1[0], b1[1], b2[0], b2[1], stroke="#334155", sw=1.6)
    svg.arrow_head(b2[0], b2[1], math.atan2(b2[1] - b1[1], b2[0] - b1[0]), "#334155", 8.5)
    svg.text(b2[0] + 8, b2[1] - 6, ylabel, size=12.0, weight="bold",
             fill="#0f172a", math_fmt=True)

    for poly in polygons:
        ppts = [to_px(u, v) for u, v in poly]
        svg.poly(ppts, fill="none", stroke="#0072b2", sw=1.8)

    boxes: List[_LabelBox] = []
    for idx, pt in enumerate(pts_spec):
        px, py = to_px(float(pt["u"]), float(pt["v"]))
        col = to_hex(pt.get("color"), idx)
        if pt.get("dual"):
            svg.circle(px, py, 9.0, fill="#ffffff", stroke=col, sw=2.0)
            svg.circle(px, py, 4.5, fill=col)
        else:
            svg.circle(px, py, 5.2, fill=col, stroke="#ffffff", sw=1.2)
        lbl = str(pt.get("label", ""))
        if lbl:
            w_est = _visible_text_len(lbl) * 11.0 * 0.62 + 10.0
            boxes.append(_LabelBox(px + 14.0, py - 14.0, w_est, 18.0, lbl, "#0f172a", px, py))

    _resolve_label_collisions(boxes, 12.0, width - 12.0, 36.0, height - 12.0)
    for b in boxes:
        svg.text_bg(b.x, b.y + 4.0, b.text, size=11.0, fill=b.color, weight="bold")

    if title:
        svg.text(width / 2.0, 26, title, size=14.5, anchor="middle",
                 weight="bold", fill="#0f172a", math_fmt=True)
    return svg


# ----------------------------------------------------------------------------
# بخش ۴: رندرر سه‌بعدی (صریح، پارامتری، منحنی و ضمنی F(x,y,z)=0)
# ----------------------------------------------------------------------------
@dataclass
class Surface3D:
    kind: str = "z"                    # 'z' | 'param' | 'line' | 'implicit'
    fz: Optional[CompiledExpression] = None
    fx: Optional[CompiledExpression] = None
    fy: Optional[CompiledExpression] = None
    points: List[Tuple[float, float, float]] = field(default_factory=list)
    xdom: Tuple[float, float] = (-5.0, 5.0)
    ydom: Tuple[float, float] = (-5.0, 5.0)
    zdom: Tuple[float, float] = (-5.0, 5.0)
    samples: int = 40
    title: str = ""
    colormap_name: str = "viridis"
    equal_aspect: bool = False
    alpha: float = 0.92


_ADDPLOT3_RE = re.compile(r"\\addplot3\s*\+?\s*(\[[^\]]*\])?", re.IGNORECASE)


def _parse_3d_series(code: str, force_implicit: bool) -> List[Surface3D]:
    clean = _strip_tex_line_comments(code).strip()

    # آپشن‌های \begin{axis}[...] + حذف \end{axis}
    m_ax = re.search(r"\\begin\{axis\}\s*(\[[^\]]*\])?", clean, re.I)
    opt_chunks: List[str] = []
    if m_ax:
        if m_ax.group(1):
            opt_chunks.append(m_ax.group(1)[1:-1])
        end = clean.find(r"\end{axis}", m_ax.end())
        clean = clean[m_ax.end(): end if end != -1 else len(clean)].strip()

    matches = list(_ADDPLOT3_RE.finditer(clean))
    if matches:
        return [
            _parse_3d_surface(
                clean[match.end():matches[i + 1].start() if i + 1 < len(matches) else len(clean)],
                opt_chunks + ([match[1][1:-1]] if match[1] else []), force_implicit, degrees=True,
            )
            for i, match in enumerate(matches)
        ]
    m_hdr = re.match(r"^\s*\[([^\]]*)\](.*)", clean, re.S)
    if m_hdr:
        opt_chunks.append(m_hdr.group(1))
        clean = m_hdr.group(2).strip()
    return [_parse_3d_surface(clean, opt_chunks, force_implicit, degrees=bool(m_ax))]


def parse_3d(code: str, force_implicit: bool = False) -> Surface3D:
    return _parse_3d_series(code, force_implicit)[0]


def _parse_3d_surface(chunk: str, opt_chunks: List[str], force_implicit: bool, degrees: bool) -> Surface3D:
    surf = Surface3D()

    for opt_str in opt_chunks:
        for part in _split_top(opt_str):
            k, _, v = part.partition("=")
            k, v = k.strip().lower(), v.strip().strip("{}")
            if k == "domain":
                mm = re.match(r"^([^:]+):([^:]+)$", v)
                if mm:
                    a, b = _opt_value_num(mm.group(1)), _opt_value_num(mm.group(2))
                    if a is not None and b is not None and b > a:
                        surf.xdom = (a, b)
                        surf.ydom = (a, b)
                        surf.zdom = (a, b)
            elif k in ("y domain", "ydomain"):
                mm = re.match(r"^([^:]+):([^:]+)$", v)
                if mm:
                    a, b = _opt_value_num(mm.group(1)), _opt_value_num(mm.group(2))
                    if a is not None and b is not None and b > a:
                        surf.ydom = (a, b)
            elif k in ("z domain", "zdomain"):
                mm = re.match(r"^([^:]+):([^:]+)$", v)
                if mm:
                    a, b = _opt_value_num(mm.group(1)), _opt_value_num(mm.group(2))
                    if a is not None and b is not None and b > a:
                        surf.zdom = (a, b)
            elif k == "samples":
                vv = _opt_value_num(v)
                if vv:
                    surf.samples = int(clamp(vv, 8, 96))
            elif k == "title":
                surf.title = v
            elif k in ("trig format", "trig format plots") and v.lower() in ("deg", "rad"):
                degrees = v.lower() == "deg"
            elif k in ("colormap", "cmap"):
                surf.colormap_name = v
            elif k in ("equal aspect", "axis equal"):
                surf.equal_aspect = v.lower() in ("", "true", "1", "yes")
            elif k == "alpha":
                vv = _opt_value_num(v)
                if vv is not None:
                    surf.alpha = clamp(vv, 0.25, 1.0)

    chunk = chunk.strip().split(r"\addlegendentry", 1)[0].strip()
    m_coord = re.match(r"coordinates\s*\{", chunk, re.I)
    if m_coord:
        src, _ = _match_brace(chunk, m_coord.end() - 1)
        coord = re.compile(r"\(\s*([^,()]+),\s*([^,()]+),\s*([^,()]+)\s*\)")
        if coord.sub("", src).strip():
            raise RenderError("مختصات سری سه‌بعدی معتبر نیست")
        surf.points = [tuple(map(float, match)) for match in coord.findall(src)]
        if not surf.points:
            raise RenderError("سری سه‌بعدی فاقد نقطه است")
        surf.kind = "line"
        return surf

    groups: List[str] = []
    i = chunk.find("{")
    while i != -1 and len(groups) < 3:
        try:
            g, j = _match_brace(chunk, i)
        except EvalError:
            break
        groups.append(g)
        i = chunk.find("{", j)

    if len(groups) >= 3 and not force_implicit:
        try:
            surf.fx = compile_expression(groups[0], degrees=degrees)
            surf.fy = compile_expression(groups[1], degrees=degrees)
            surf.fz = compile_expression(groups[2], degrees=degrees)
            surf.kind = "param"
            return surf
        except EvalError:
            pass

    expr_src = groups[0] if groups else chunk.strip().rstrip(";")
    if not expr_src:
        raise RenderError("عبارت سطح سه‌بعدی خالی است")
    equation = "=" in expr_src and (force_implicit or not re.match(r"\s*z\s*=", expr_src))
    if equation:
        lhs, rhs = expr_src.split("=", 1)
        expr_src = f"({lhs})-({rhs})"
    comp = compile_expression(expr_src, degrees=degrees)
    surf.fz = comp
    if force_implicit or equation or ("z" in comp.variables):
        surf.kind = "implicit"
        surf.equal_aspect = True
    else:
        surf.kind = "z"
    return surf


def _project_factory(azim_deg: float, elev_deg: float):
    az = math.radians(azim_deg)
    el = math.radians(elev_deg)
    ca, sa = math.cos(az), math.sin(az)
    ce, se = math.cos(el), math.sin(el)

    def project(x: float, y: float, z: float) -> Tuple[float, float, float]:
        x1 = x * ca + y * sa
        y1 = -x * sa + y * ca
        sx_ = x1
        sy_ = y1 * se + z * ce
        depth = y1 * ce - z * se
        return sx_, sy_, depth

    return project


# تجزیه Kuhn هر مکعب به ۶ چهاروجهی (سازگار در مرز مکعب‌های همسایه)
_KUHN_TETS: Tuple[Tuple[int, int, int, int], ...] = (
    (0, 1, 2, 6),
    (0, 3, 2, 6),
    (0, 3, 7, 6),
    (0, 4, 7, 6),
    (0, 4, 5, 6),
    (0, 1, 5, 6),
)


def _extract_implicit_tris(
    expr: CompiledExpression,
    xdom: Tuple[float, float],
    ydom: Tuple[float, float],
    zdom: Tuple[float, float],
    n_grid: int,
) -> List[Tuple[Tuple[float, float, float], Tuple[float, float, float], Tuple[float, float, float]]]:
    """استخراج شبکه مثلثی سطح ضمنی F(x,y,z)=0 با Kuhn Marching Tetrahedra."""
    n = int(clamp(n_grid, 8, 96))

    def axis(domain):
        lo, hi = domain
        values = [lo + (hi - lo) * i / (n - 1) for i in range(n)]
        if lo < 0 < hi and all(abs(v) > (hi - lo) * 1e-14 for v in values):
            values.append(0.0)
        return sorted(values)

    xs, ys, zs = map(axis, (xdom, ydom, zdom))

    # Positive powers and absolute values have the same zero set as their operand.
    # Use the operand for crossing tests so tangent roots do not disappear.
    root = expr.root
    while True:
        if isinstance(root, _Bin) and root.op == "-" and isinstance(root.right, _Num) and root.right.value == 0:
            root = root.left
        elif (isinstance(root, _Bin) and root.op == "**"
                and isinstance(root.right, _Num) and root.right.value > 0
                and root.right.value.is_integer()):
            root = root.left
        elif isinstance(root, _Call) and root.name in ("abs", "fabs") and len(root.args) == 1:
            root = root.args[0]
        else:
            break
    if root is not expr.root:
        expr = CompiledExpression(expr.source, root, expr.variables, expr._degrees)

    def value(p):
        return expr.evaluate(dict(zip(("x", "y", "z"), p)), nan_on_error=True)

    grid = [
        [[value((x, y, z)) for x in xs] for y in ys]
        for z in zs
    ]

    crossings = {}

    def interp(p1, f1, p2, f2):
        if not f1:
            return p1
        if not f2:
            return p2
        key = (p1, p2) if p1 < p2 else (p2, p1)
        hit = crossings.get(key)
        if hit is None:
            a, b = p1, p2
            for _ in range(10):
                mid = tuple((u + v) / 2.0 for u, v in zip(a, b))
                fm = value(mid)
                if not math.isfinite(fm):
                    return None
                if fm == 0:
                    a = b = mid
                    break
                if (f1 < 0) == (fm < 0):
                    a = mid
                else:
                    b = mid
            hit = tuple((u + v) / 2.0 for u, v in zip(a, b))
            crossings[key] = hit
        return hit

    tris: List[Tuple[Tuple[float, float, float], Tuple[float, float, float], Tuple[float, float, float]]] = []
    for k in range(len(zs) - 1):
        z0, z1 = zs[k], zs[k + 1]
        for j in range(len(ys) - 1):
            y0, y1 = ys[j], ys[j + 1]
            for i in range(len(xs) - 1):
                x0, x1 = xs[i], xs[i + 1]
                vals = (
                    grid[k][j][i],
                    grid[k][j][i + 1],
                    grid[k][j + 1][i + 1],
                    grid[k][j + 1][i],
                    grid[k + 1][j][i],
                    grid[k + 1][j][i + 1],
                    grid[k + 1][j + 1][i + 1],
                    grid[k + 1][j + 1][i],
                )
                if not all(math.isfinite(v) for v in vals):
                    continue
                if all(v >= 0 for v in vals) or all(v < 0 for v in vals):
                    continue
                pts = (
                    (x0, y0, z0), (x1, y0, z0), (x1, y1, z0), (x0, y1, z0),
                    (x0, y0, z1), (x1, y0, z1), (x1, y1, z1), (x0, y1, z1),
                )
                for a, b, c, d in _KUHN_TETS:
                    pos = [(pts[idx], vals[idx]) for idx in (a, b, c, d) if vals[idx] >= 0.0]
                    neg = [(pts[idx], vals[idx]) for idx in (a, b, c, d) if vals[idx] < 0.0]
                    lp = len(pos)
                    if lp == 0 or lp == 4:
                        continue
                    if lp == 1:
                        p0, fp0 = pos[0]
                        t0 = interp(p0, fp0, neg[0][0], neg[0][1])
                        t1 = interp(p0, fp0, neg[1][0], neg[1][1])
                        t2 = interp(p0, fp0, neg[2][0], neg[2][1])
                        tris.append((t0, t1, t2))
                    elif lp == 3:
                        n0, fn0 = neg[0]
                        t0 = interp(n0, fn0, pos[0][0], pos[0][1])
                        t1 = interp(n0, fn0, pos[1][0], pos[1][1])
                        t2 = interp(n0, fn0, pos[2][0], pos[2][1])
                        tris.append((t0, t1, t2))
                    else:                      # lp == 2 → چهارضلعی محدب = ۲ مثلث
                        q00 = interp(pos[0][0], pos[0][1], neg[0][0], neg[0][1])
                        q01 = interp(pos[0][0], pos[0][1], neg[1][0], neg[1][1])
                        q11 = interp(pos[1][0], pos[1][1], neg[1][0], neg[1][1])
                        q10 = interp(pos[1][0], pos[1][1], neg[0][0], neg[0][1])
                        tris.append((q00, q01, q11))
                        tris.append((q00, q11, q10))
    return [tri for tri in tris if None not in tri and len(set(tri)) == 3]



def _surface_grid(surface: Surface3D):
    x0, x1 = surface.xdom
    y0, y1 = surface.ydom
    n = surface.samples
    result = []
    for j in range(n):
        y = y0 + (y1 - y0) * j / (n - 1)
        row = []
        for i in range(n):
            x = x0 + (x1 - x0) * i / (n - 1)
            env = {"x": x, "y": y, "u": x, "v": y}
            z = surface.fz.evaluate(env, nan_on_error=True)
            if surface.kind == "param":
                x = surface.fx.evaluate(env, nan_on_error=True)
                y_point = surface.fy.evaluate(env, nan_on_error=True)
            else:
                y_point = y
            row.append((x, y_point, z))
        result.append(row)
    return result


def build_3d_svg(
    code: str,
    width: int = 820,
    height: int = 620,
    mode: str = "surface",
    azim: float = -60.0,
    elev: float = 28.0,
    colorbar: bool = True,
    wire_color: Optional[str] = None,
    force_implicit: bool = False,
) -> SVG:
    surfaces = _parse_3d_series(code, force_implicit)
    first = surfaces[0]
    solid = next((surface for surface in surfaces if surface.kind != "line"), None)
    colormap_name = solid.colormap_name if solid else first.colormap_name
    colorbar = colorbar and solid is not None
    svg = SVG(width, height)
    project = _project_factory(azim, elev)

    grids, implicit, lines = [], [], []
    all_points = []
    for i, surface in enumerate(surfaces):
        if surface.kind == "line":
            lines.append((i, surface.points))
            points = surface.points
        elif surface.kind == "implicit":
            triangles = _extract_implicit_tris(
                surface.fz, surface.xdom, surface.ydom, surface.zdom, surface.samples,
            )
            if not triangles:
                raise RenderError(f"سری {i + 1}: شبکهٔ نمونه‌برداری سطح ضمنی را پیدا نکرد")
            implicit.append((surface, triangles))
            points = [(a, b, c) for a in surface.xdom for b in surface.ydom for c in surface.zdom]
        else:
            grid = _surface_grid(surface)
            grids.append((i, surface, grid))
            points = [p for row in grid for p in row]
        valid = [p for p in points if all(map(math.isfinite, p))]
        if not valid:
            raise RenderError(f"سری {i + 1} هیچ نقطهٔ سه‌بعدی معتبر تولید نکرد")
        all_points.extend(valid)

    xs, ys, zs = zip(*all_points)
    xlo, xhi = min(xs), max(xs)
    ylo, yhi = min(ys), max(ys)
    zlo, zhi, _ = robust_range(zs, 0.02, clip_outliers=len(surfaces) == 1 and not lines and not implicit)

    if xhi - xlo < 1e-9:
        xlo, xhi = xlo - 1.0, xhi + 1.0
    if yhi - ylo < 1e-9:
        ylo, yhi = ylo - 1.0, yhi + 1.0
    if zhi - zlo < 1e-9:
        zlo, zhi = zlo - 1.0, zhi + 1.0
    xspan, yspan, zspan = xhi - xlo, yhi - ylo, zhi - zlo

    # نسبت ابعاد واقعی در حالت equal_aspect
    max_span = max(xspan, yspan, zspan)
    equal_aspect = any(surface.equal_aspect for surface in surfaces)
    sx_n = max_span if equal_aspect else xspan
    sy_n = max_span if equal_aspect else yspan
    sz_n = max_span if equal_aspect else zspan

    def nrm(x: float, y: float, z: float) -> Tuple[float, float, float]:
        return (
            (x - (xlo + xhi) / 2.0) / sx_n,
            (y - (ylo + yhi) / 2.0) / sy_n,
            (z - (zlo + zhi) / 2.0) / sz_n,
        )

    corners = [(a, b, c) for a in (xlo, xhi) for b in (ylo, yhi) for c in (zlo, zhi)]
    proj_all = [project(*nrm(*c)) for c in corners]
    sxv = [p[0] for p in proj_all]
    syv = [p[1] for p in proj_all]
    bbw, bbh = max(sxv) - min(sxv), max(syv) - min(syv)
    cb_w = 90 if colorbar else 0
    avail_w, avail_h = max(width - 110 - cb_w, 60.0), max(height - 110, 60.0)
    scale = min(avail_w / bbw, avail_h / bbh) if bbw > 0 and bbh > 0 else 1.0
    cx = (width - cb_w) / 2.0 + 12.0
    cy = height / 2.0 - 4.0

    def to2d(x: float, y: float, z: float) -> Tuple[float, float, float]:
        px, py, dep = project(*nrm(x, y, z))
        return cx + px * scale, cy - py * scale, dep

    # هر ۱۲ یال جعبه: ۹ یال پشت (کم‌رنگ) + ۳ یال جلو (پررنگ)
    box_edges = [
        ((xlo, ylo, zlo), (xhi, ylo, zlo)), ((xlo, yhi, zlo), (xhi, yhi, zlo)),
        ((xlo, ylo, zhi), (xhi, ylo, zhi)), ((xlo, yhi, zhi), (xhi, yhi, zhi)),
        ((xlo, ylo, zlo), (xlo, yhi, zlo)), ((xhi, ylo, zlo), (xhi, yhi, zlo)),
        ((xlo, ylo, zhi), (xlo, yhi, zhi)), ((xhi, ylo, zhi), (xhi, yhi, zhi)),
        ((xlo, ylo, zlo), (xlo, ylo, zhi)), ((xhi, ylo, zlo), (xhi, ylo, zhi)),
        ((xlo, yhi, zlo), (xlo, yhi, zhi)), ((xhi, yhi, zlo), (xhi, yhi, zhi)),
    ]
    edge_depth = [(to2d(*a)[2] + to2d(*b)[2]) / 2.0 for a, b in box_edges]
    sorted_edges = sorted(range(12), key=lambda k: -edge_depth[k])
    back_ids = sorted_edges[:9]
    front_ids = sorted_edges[9:]

    def draw_edge(k: int, top: bool = False):
        a, b = box_edges[k]
        p1, p2 = to2d(*a), to2d(*b)
        svg.line(p1[0], p1[1], p2[0], p2[1],
                 stroke="#cbd5e1" if not top else "#475569",
                 sw=1.0 if not top else 1.2,
                 dash="3,3" if not top else None)

    for k in back_ids:
        draw_edge(k, top=False)

    light = (-0.45, -0.55, 0.70)
    length = math.hypot(*light)
    light = tuple(value / length for value in light)
    faces = []

    def add_face(points, opacity):
        projected = [to2d(*p) for p in points]
        depth = sum(p[2] for p in projected) / len(projected)
        a, b, c = (nrm(*p) for p in (points[0], points[1], points[-1]))
        u = tuple(v - w for v, w in zip(b, a))
        v = tuple(v - w for v, w in zip(c, a))
        normal = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
        dot = abs(sum(x * y for x, y in zip(normal, light))) / (math.hypot(*normal) or 1.0)
        shade = 0.42 + 0.58 * dot
        mean_z = sum(p[2] for p in points) / len(points)
        r, g, b = colormap((mean_z - zlo) / zspan, colormap_name)
        faces.append((depth, [(x, y) for x, y, _ in projected], rgb_hex(r * shade, g * shade, b * shade), opacity))

    for surface, triangles in implicit:
        for triangle in triangles:
            add_face(triangle, surface.alpha)
    if mode in ("surface", "both"):
        for _, surface, grid in grids:
            for above, below in zip(grid, grid[1:]):
                for a, b, c, d in zip(above, above[1:], below[1:], below):
                    if all(math.isfinite(v) for p in (a, b, c, d) for v in p):
                        add_face([(x, y, clamp(z, zlo, zhi)) for x, y, z in (a, b, c, d)], surface.alpha)
    for _, polygon, color, opacity in sorted(faces, key=lambda face: -face[0]):
        svg.poly(polygon, fill=color, stroke=color, sw=0.45, op=opacity)

    def draw_line(points, color, width, opacity=1.0):
        cmds, pen = [], False
        for x, y, z in points:
            if not all(map(math.isfinite, (x, y, z))):
                pen = False
                continue
            px, py, _ = to2d(x, y, clamp(z, zlo, zhi))
            cmds.append(f"{'M' if not pen else 'L'} {px:.2f} {py:.2f}")
            pen = True
        if len(cmds) == 1:
            px, py, _ = to2d(*next(p for p in points if all(map(math.isfinite, p))))
            svg.circle(px, py, width, fill=color)
        elif cmds:
            svg.path(" ".join(cmds), stroke=color, sw=width, op=opacity)

    if mode in ("wire", "both"):
        for i, _, grid in grids:
            for row in grid:
                draw_line(row, wire_color or to_hex(None, i), 0.95, 0.8)
            for column in zip(*grid):
                draw_line(column, "#56b4e9", 0.95, 0.8)
    for i, points in lines:
        draw_line(points, to_hex(None, i), 2.4)

    for k in front_ids:
        draw_edge(k, top=True)

    # گوشه کف نزدیک (z=zlo برای elev>=0) و یال چپ برای محور Z
    base_z = zlo if elev >= 0 else zhi
    base_corners = [c for c in corners if c[2] == base_z]
    near_base = min(base_corners, key=lambda c: to2d(*c)[2])
    yc_edge, zc_edge = near_base[1], base_z
    xc_edge = near_base[0]
    left_vert = min(base_corners, key=lambda c: to2d(*c)[0])

    xt, xstep = nice_ticks(xlo, xhi, 5)
    yt, ystep = nice_ticks(ylo, yhi, 5)
    zt, zstep = nice_ticks(zlo, zhi, 5)

    for v in xt:
        p = to2d(v, yc_edge, zc_edge)
        svg.line(p[0], p[1], p[0] - 4, p[1] + 4, stroke="#334155", sw=1.0)
        svg.text(p[0] - 2, p[1] + 16, fmt_num(v, xstep), size=9.8,
                 anchor="middle", fill="#475569", halo=2.5)
    for v in yt:
        p = to2d(xc_edge, v, zc_edge)
        svg.line(p[0], p[1], p[0] + 4, p[1] + 4, stroke="#334155", sw=1.0)
        svg.text(p[0] + 6, p[1] + 16, fmt_num(v, ystep), size=9.8,
                 anchor="start", fill="#475569", halo=2.5)
    for v in zt:
        p = to2d(left_vert[0], left_vert[1], v)
        svg.line(p[0] - 5, p[1], p[0], p[1], stroke="#334155", sw=1.0)
        svg.text(p[0] - 8, p[1] + 3.5, fmt_num(v, zstep), size=9.8,
                 anchor="end", fill="#475569", halo=2.5)

    pm = to2d((xlo + xhi) / 2.0, yc_edge, zc_edge)
    svg.text(pm[0], pm[1] + 34, "x", size=12.5, anchor="middle",
             weight="bold", fill="#0f172a", halo=3.0)
    pm = to2d(xc_edge, (ylo + yhi) / 2.0, zc_edge)
    svg.text(pm[0] + 18, pm[1] + 34, "y", size=12.5, anchor="middle",
             weight="bold", fill="#0f172a", halo=3.0)
    pm = to2d(left_vert[0], left_vert[1], (zlo + zhi) / 2.0)
    svg.text(pm[0] - 32, pm[1], "z", size=12.5, anchor="middle",
             weight="bold", fill="#0f172a", halo=3.0)

    if colorbar:
        cbx, cby, cbw, cbh = width - 64, 70, 18, max(height - 170, 40)
        nstrip = 48
        for i in range(nstrip):
            t = 1.0 - i / (nstrip - 1)
            r, g, b = colormap(t, colormap_name)
            svg.rect(cbx, cby + cbh * i / nstrip, cbw, cbh / nstrip + 0.6,
                     fill=rgb_hex(r, g, b))
        svg.rect(cbx, cby, cbw, cbh, stroke="#334155", sw=1.0)
        for v in zt:
            t = (v - zlo) / zspan
            yy = cby + cbh * (1.0 - clamp(t, 0.0, 1.0))
            svg.line(cbx + cbw, yy, cbx + cbw + 4, yy, stroke="#334155", sw=1.0)
            svg.text(cbx + cbw + 7, yy + 3.5, fmt_num(v, zstep), size=9.5,
                     anchor="start", fill="#475569")

    if first.title:
        svg.text((width - cb_w) / 2.0, 26, first.title, size=14.5, anchor="middle",
                 weight="bold", fill="#0f172a", math_fmt=True)
    return svg


def render_surface3d(
    code: str,
    width: int = 820,
    height: int = 620,
    dpi: int = 150,
    mode: str = "surface",
    azim: float = -60.0,
    elev: float = 28.0,
    colorbar: bool = True,
    force_implicit: bool = False,
) -> bytes:
    svg = build_3d_svg(code, width, height, mode=mode, azim=azim, elev=elev,
                       colorbar=colorbar, force_implicit=force_implicit)
    return svg_to_png(svg.finish(), dpi)


# ----------------------------------------------------------------------------
# بخش ۵: فلوچارت Mermaid/DOT و ماشین حالت Mealy/Moore (FSM)
# ----------------------------------------------------------------------------
@dataclass
class FNode:
    nid: str
    label: str
    shape: str = "rect"     # rect | round | diamond | circle | doublecircle | sub
    initial: bool = False


@dataclass
class FEdge:
    u: str
    v: str
    label: str = ""
    dashed: bool = False
    directed: bool = True


_MERMAID_NODE_RE = re.compile(
    r"(?P<id>[\w\u0600-\u06FF]+)\s*"
    r"(?:\(\(\((?P<dcircle>.*?)\)\)\)"
    r"|\(\[(?P<stadium>[^\]]*?)\]\)"
    r"|\(\((?P<circle>.*?)\)\)"
    r"|\[\[(?P<sub>.*?)\]\]"
    r"|\{(?P<diamond>.*?)\}"
    r"|\[(?P<rect>.*?)\]"
    r"|\((?P<round>.*?)\))"
)

_SHAPE_GROUPS = (
    ("dcircle", "doublecircle"),
    ("stadium", "round"),
    ("circle", "circle"),
    ("sub", "sub"),
    ("diamond", "diamond"),
    ("rect", "rect"),
    ("round", "round"),
)


def _node_shape_label(m) -> Tuple[Optional[str], Optional[str]]:
    gd = m.groupdict()
    for gname, shape in _SHAPE_GROUPS:
        if gd.get(gname) is not None:
            return gd[gname].strip().strip('"'), shape
    return None, None


_MERMAID_EDGE_RE = re.compile(r"(-\.->|--+>|==+>|---+|-{2,})")
_DOT_TOKEN = re.compile(
    r'"(?:\\.|[^"\\])*"|//[^\n]*|/\*[\s\S]*?\*/|^\s*#[^\n]*|'
    r'->|--|[\w.]+|-\d+(?:\.\d+)?|[^\s]', re.M,
)


def _dot_flowchart(code: str, ensure, edges: List[FEdge]) -> str:
    tokens = [m[0] for m in _DOT_TOKEN.finditer(code) if not m[0].lstrip().startswith(("//", "/*", "#"))]
    stream = iter(tokens[tokens.index("{") + 1:])
    token = next(stream, "")
    direction = "TB"
    defaults: Dict[str, str] = {}
    shapes = {"box": "rect", "rect": "rect", "ellipse": "round", "oval": "round",
              "diamond": "diamond", "circle": "circle", "doublecircle": "doublecircle", "point": "end"}

    def pop():
        nonlocal token
        current, token = token, next(stream, "")
        return current

    def ident():
        current = pop()
        if current.startswith('"'):
            return re.sub(r'\\(["\\n])', lambda m: " " if m[1] == "n" else m[1], current[1:-1])
        if not re.fullmatch(r"[\w.-]+", current):
            raise RenderError(f"شناسهٔ DOT نامعتبر است: {current}")
        return current

    def endpoint():
        name = ident()
        for _ in range(2):
            if token != ":":
                break
            pop()
            ident()
        return name

    def attributes():
        attrs = {}
        while token == "[":
            pop()
            while token and token != "]":
                if token in (",", ";"):
                    pop()
                    continue
                key = ident().lower()
                if pop() != "=":
                    raise RenderError("ویژگی DOT باید مقدار داشته باشد")
                attrs[key] = ident()
            if pop() != "]":
                raise RenderError("فهرست ویژگی‌های DOT بسته نشده است")
        return attrs

    def rank(value):
        nonlocal direction
        if value.upper() in ("TB", "BT", "TD", "LR", "RL"):
            direction = value.upper()

    def node(name, attrs):
        nd = ensure(name)
        if "label" in attrs:
            nd.label = attrs["label"]
        if "shape" in attrs:
            nd.shape = shapes.get(attrs["shape"].lower(), "rect")

    defined = set()
    edge_defaults = {}
    while token and token != "}":
        if token in (";", ","):
            pop()
            continue
        keyword = token.lower()
        name = endpoint()
        if token == "=":
            pop()
            value = ident()
            if name.lower() == "rankdir":
                rank(value)
            continue
        if keyword in ("graph", "node", "edge") and token == "[":
            attrs = attributes()
            if keyword == "node":
                defaults.update(attrs)
            elif keyword == "edge":
                edge_defaults.update(attrs)
            elif "rankdir" in attrs:
                rank(attrs["rankdir"])
            continue
        if token in ("--", "->"):
            chain = []
            while token in ("--", "->"):
                operator = pop()
                chain.append((operator, endpoint()))
            attrs = {**edge_defaults, **attributes()}
            for operator, dest in chain:
                for nid in (name, dest):
                    if nid not in defined:
                        node(nid, defaults)
                        defined.add(nid)
                edges.append(FEdge(name, dest, attrs.get("label", ""),
                                   attrs.get("style") in ("dashed", "dotted"),
                                   operator == "->" and attrs.get("dir") != "none"))
                name = dest
            continue
        attrs = attributes()
        node(name, attrs if name in defined else {**defaults, **attrs})
        defined.add(name)
    if token != "}":
        raise RenderError("بلوک DOT بسته نشده است")
    return direction


def parse_flowchart(code: str, is_fsm: bool = False) -> Tuple[List[FNode], List[FEdge], str]:
    nodes: Dict[str, FNode] = {}
    edges: List[FEdge] = []
    direction = "LR"
    s = code.strip()

    def ensure(nid: str) -> FNode:
        if nid not in nodes:
            nodes[nid] = FNode(nid, nid, shape="circle" if is_fsm else "rect")
        return nodes[nid]

    # هدر Mermaid پیش از DOT بررسی می‌شود (رفع BUG-06)
    m_mmd = re.match(r"^\s*(?:flowchart|graph|stateDiagram(?:-v2)?)\s*(TD|TB|LR|RL|BT)?\b", s, re.I)
    is_mermaid_hdr = bool(m_mmd and (m_mmd.group(1)
                                     or "flowchart" in m_mmd.group(0).lower()
                                     or "state" in m_mmd.group(0).lower()))
    if m_mmd and m_mmd.group(1):
        direction = m_mmd.group(1).upper()

    is_dot = (not is_mermaid_hdr) and bool(
        re.search(r"^\s*(?:strict\s+)?(?:di)?graph\b[^{;\n]*\{", s, re.I | re.M))
    if is_dot:
        direction = _dot_flowchart(s, ensure, edges)
        if not nodes:
            raise RenderError("هیچ گره‌ای در DOT یافت نشد")
        return list(nodes.values()), edges, direction

    # --- Mermaid / FSM DSL ---
    for line in s.splitlines():
        line = line.strip().rstrip(";")
        if not line or line.startswith(("%%", "//")):
            continue
        if re.match(r"^(?:flowchart|graph|stateDiagram(?:-v2)?|subgraph|end|style|classDef|linkStyle)\b",
                    line, re.I):
            m2 = re.match(r"^(?:flowchart|graph)\s+(TD|TB|LR|RL|BT)", line, re.I)
            if m2:
                direction = m2.group(1).upper()
            continue

        m_init = re.match(r"^(?:\[\*\]\s*-->|init(?:ial)?\s+)\s*([\w\u0600-\u06FF]+)", line, re.I)
        if m_init:
            ensure(m_init.group(1)).initial = True
            continue
        m_final = re.fullmatch(r"(\w+)\s*-->\s*\[\*\](?:\s*:\s*(.+))?", line)
        if m_final:
            ensure(m_final[1])
            ensure("[*]").shape = "end"
            edges.append(FEdge(m_final[1], "[*]", m_final[2] or ""))
            continue
        m_acc = re.match(r"^accept(?:ing)?\s+(.+)$", line, re.I)
        if m_acc:
            for nm in re.split(r"[,\s]+", m_acc.group(1).strip()):
                if nm:
                    ensure(nm).shape = "doublecircle"
            continue

        # stateDiagram: S0 --> S1 : label
        m_sl = re.match(r"^([\w\u0600-\u06FF]+)\s*-->\s*([\w\u0600-\u06FF]+)\s*:\s*(.+)$", line)
        if m_sl:
            ensure(m_sl.group(1))
            ensure(m_sl.group(2))
            edges.append(FEdge(m_sl.group(1), m_sl.group(2), m_sl.group(3).strip()))
            continue

        parts = _MERMAID_EDGE_RE.split(line)
        if len(parts) >= 3:
            i = 0
            label_pending = ""
            dashed_pending = False
            directed_pending = True
            cur_node = None
            while i < len(parts):
                chunk = parts[i].strip()
                if i % 2 == 0:
                    mnode = (_MERMAID_NODE_RE.match(chunk)
                             or re.match(r"([\w\u0600-\u06FF]+)", chunk))
                    if mnode:
                        nd = ensure(mnode.group("id") if mnode.lastgroup else mnode.group(1))
                        lab, shape = _node_shape_label(mnode) if mnode.lastgroup else (None, None)
                        if lab is not None:
                            nd.label, nd.shape = lab, shape
                        if cur_node is not None:
                            edges.append(FEdge(cur_node, nd.nid, label_pending, dashed_pending, directed_pending))
                            label_pending = ""
                            dashed_pending = False
                        cur_node = nd.nid
                else:
                    sep = chunk
                    directed_pending = sep.endswith(">")
                    if "." in sep:
                        dashed_pending = True
                    nxt = parts[i + 1].strip() if i + 1 < len(parts) else ""
                    if sep in ("--", "---") and nxt and not _MERMAID_EDGE_RE.match(nxt) and i + 2 < len(parts):
                        label_pending = nxt.strip().strip("|").strip()
                        i += 2
                        continue
                    if nxt.startswith("|"):
                        mm = re.match(r"\|([^|]*)\|", nxt)
                        if mm:
                            label_pending = mm.group(1).strip()
                            parts[i + 1] = nxt[mm.end():].strip()
                i += 1
        elif is_fsm and "->" in line and "-->" not in line:
            # سینتکس ساده FSM: S0 -> S1 : 0/1
            m_f = re.match(r"^([\w\u0600-\u06FF]+)\s*->\s*([\w\u0600-\u06FF]+)\s*(?::\s*(.+))?$", line)
            if m_f:
                ensure(m_f.group(1))
                ensure(m_f.group(2))
                edges.append(FEdge(m_f.group(1), m_f.group(2), (m_f.group(3) or "").strip()))

        else:
            for m in _MERMAID_NODE_RE.finditer(line):
                nd = ensure(m.group("id"))
                lab, shape = _node_shape_label(m)
                if lab is not None:
                    nd.label, nd.shape = lab, shape

    if not nodes:
        raise RenderError("هیچ گره یا حالتی در فلوچارت/FSM یافت نشد")
    return list(nodes.values()), edges, direction


def _layered_layout(nodes: List[FNode], edges: List[FEdge]):
    ids = [n.nid for n in nodes]
    adj: Dict[str, List[str]] = {n: [] for n in ids}
    radj: Dict[str, List[str]] = {n: [] for n in ids}
    for e in edges:
        if e.u in adj and e.v in adj and e.u != e.v:
            adj[e.u].append(e.v)
            radj[e.v].append(e.u)

    color: Dict[str, int] = {n: 0 for n in ids}
    back: set = set()

    def dfs(u: str) -> None:
        color[u] = 1
        for v in adj[u]:
            if color[v] == 1:
                back.add((u, v))
            elif color[v] == 0:
                dfs(v)
        color[u] = 2

    for n in ids:
        if color[n] == 0:
            dfs(n)

    dag = [(e.u, e.v) for e in edges if (e.u, e.v) not in back and e.u != e.v]
    indeg = {n: 0 for n in ids}
    fwd: Dict[str, List[str]] = {n: [] for n in ids}
    for u, v in dag:
        fwd[u].append(v)
        indeg[v] += 1

    layer: Dict[str, int] = {n: 0 for n in ids}
    q = collections.deque(n for n in ids if indeg[n] == 0)
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for v in fwd[u]:
            layer[v] = max(layer[v], layer[u] + 1)
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    if seen < len(ids):
        for n in ids:
            if indeg[n] > 0:
                layer[n] = (max(layer.values()) + 1) if layer else 0

    layers: Dict[int, List[str]] = {}
    for n in ids:
        layers.setdefault(layer[n], []).append(n)
    order = {k: list(v) for k, v in layers.items()}
    pos: Dict[str, int] = {n: i for k in sorted(order) for i, n in enumerate(order[k])}

    for _ in range(4):
        for k in sorted(order):
            if k == 0:
                continue
            med = {}
            for n in order[k]:
                preds = [pos[p] for p in radj[n] if p in pos and layer.get(p, 0) == k - 1]
                med[n] = sum(preds) / len(preds) if preds else pos[n]
            order[k].sort(key=lambda n: med[n])
            for i, n in enumerate(order[k]):
                pos[n] = i
    return order, layer, back


def _node_size(nd: FNode, fs: float = 12.5) -> Tuple[float, float]:
    if nd.shape == "end":
        return 21.0, 21.0
    tw = max(30.0, _visible_text_len(nd.label or nd.nid) * fs * 0.64)
    if nd.shape == "diamond":
        return tw + 70.0, 64.0
    if nd.shape in ("circle", "doublecircle"):
        d = max(58.0, tw + 26.0)
        return d, d
    return tw + 36.0, 46.0


def build_flowchart_svg(code: str, is_fsm: bool = False) -> SVG:
    is_fsm = is_fsm or bool(re.match(r"\s*stateDiagram(?:-v2)?\b", code, re.I))
    nodes, edges, direction = parse_flowchart(code, is_fsm=is_fsm)
    horizontal = direction in ("LR", "RL")
    order, layer, back = _layered_layout(nodes, edges)
    nmap = {n.nid: n for n in nodes}
    sizes = {n.nid: _node_size(n) for n in nodes}
    n_layers = max(order) + 1 if order else 1
    col_gap, row_gap = 104.0, 56.0
    max_rows = max(len(v) for v in order.values()) if order else 1
    layer_w = [max(sizes[n][0] for n in order.get(k, [nodes[0].nid])) for k in range(n_layers)]
    row_h = [max((sizes[n][1] for n in order.get(k, [])), default=46.0) for k in range(n_layers)]
    max_h = max(sizes[n][1] for n in sizes)
    max_w = max(sizes[n][0] for n in sizes)
    margin = 76.0

    pos2d: Dict[str, Tuple[float, float]] = {}
    if horizontal:
        xs_off = [margin + sum(layer_w[:k]) + col_gap * k for k in range(n_layers)]
        W = int(xs_off[-1] + layer_w[-1] + margin)
        H = int(margin * 2 + max_rows * (max_h + row_gap) + 30)
        for k in range(n_layers):
            col = order.get(k, [])
            if not col:
                continue
            total = sum(sizes[n][1] for n in col) + row_gap * (len(col) - 1)
            y = H / 2.0 - total / 2.0
            for n in col:
                h = sizes[n][1]
                pos2d[n] = (xs_off[k] + layer_w[k] / 2.0, y + h / 2.0)
                y += h + row_gap
    else:
        ys_off = [margin + sum(row_h[:k]) + col_gap * k for k in range(n_layers)]
        H = int(ys_off[-1] + row_h[-1] + margin)
        W = int(margin * 2 + max_rows * (max_w + row_gap * 1.4))
        for k in range(n_layers):
            col = order.get(k, [])
            if not col:
                continue
            total = sum(sizes[n][0] for n in col) + row_gap * 1.4 * (len(col) - 1)
            x = W / 2.0 - total / 2.0
            for n in col:
                w = sizes[n][0]
                pos2d[n] = (x + w / 2.0, ys_off[k] + row_h[k] / 2.0)
                x += w + row_gap * 1.4

    if direction == "RL":
        pos2d = {n: (W - x, y) for n, (x, y) in pos2d.items()}
    elif direction == "BT":
        pos2d = {n: (x, H - y) for n, (x, y) in pos2d.items()}

    svg = SVG(max(W, 340), max(H, 230), shape_rtl=False)
    edge_labels: List[Tuple[float, float, str]] = []

    def boundary(nd: FNode, cx: float, cy: float, dx: float, dy: float) -> Tuple[float, float]:
        w, h = sizes[nd.nid]
        L = math.hypot(dx, dy) or 1.0
        dx, dy = dx / L, dy / L
        if nd.shape in ("circle", "doublecircle", "end"):
            r = w / 2.0
            return cx + dx * r, cy + dy * r
        if nd.shape == "diamond":
            a, b = w / 2.0, h / 2.0
            t = 1.0 / max(abs(dx) / a + abs(dy) / b, 1e-9)
            return cx + dx * t, cy + dy * t
        hx, hy = w / 2.0, h / 2.0
        t = min(hx / abs(dx) if dx else 1e9, hy / abs(dy) if dy else 1e9)
        return cx + dx * t, cy + dy * t

    # ادغام یال‌های هم‌جهت (مثل 0/0 و 0/1 در FSM)
    grouped_edges: Dict[Tuple[str, str], List[FEdge]] = collections.OrderedDict()
    for e in edges:
        grouped_edges.setdefault((e.u, e.v), []).append(e)
    edge_pairs = set(grouped_edges.keys())
    boxes = {
        n: (x - sizes[n][0] / 2, y - sizes[n][1] / 2, x + sizes[n][0] / 2, y + sizes[n][1] / 2)
        for n, (x, y) in pos2d.items()
    }
    upper_lane = min(box[1] for box in boxes.values()) - 25.0
    lower_lane = max(box[3] for box in boxes.values()) + 25.0

    for (u, v), elist in grouped_edges.items():
        if u not in pos2d or v not in pos2d:
            continue
        x1, y1 = pos2d[u]
        x2, y2 = pos2d[v]
        merged_lbl = ", ".join(e.label for e in elist if e.label)
        is_dashed = any(e.dashed for e in elist)
        directed = any(e.directed for e in elist)

        if u == v:                                   # حلقه خودی چسبیده به مرز بالا
            _, h_u = sizes[u]
            top_y = y1 - h_u / 2.0
            svg.path(
                f"M {x1 - 12:.1f} {top_y:.1f} C {x1 - 36:.1f} {top_y - 44:.1f} "
                f"{x1 + 36:.1f} {top_y - 44:.1f} {x1 + 12:.1f} {top_y:.1f}",
                stroke="#475569", sw=1.8, dash="5,4" if is_dashed else None,
            )
            if directed:
                svg.arrow_head(x1 + 12.0, top_y, math.radians(68), "#475569", 9.0)
            if merged_lbl:
                edge_labels.append((x1, top_y - 42.0, merged_lbl))
            continue

        dx, dy = x2 - x1, y2 - y1
        L = math.hypot(dx, dy) or 1.0
        nx, ny = -dy / L, dx / L
        has_opposite = (v, u) in edge_pairs
        is_back = (u, v) in back
        same_layer = layer.get(u) == layer.get(v)

        if has_opposite or same_layer or is_back:
            curve_off = 34.0 if has_opposite else -46.0
            cxp = (x1 + x2) / 2.0 + nx * curve_off
            cyp = (y1 + y2) / 2.0 + ny * curve_off
            sx1, sy1 = boundary(nmap[u], x1, y1, cxp - x1, cyp - y1)
            sx2, sy2 = boundary(nmap[v], x2, y2, cxp - x2, cyp - y2)
            svg.path(
                f"M {sx1:.1f} {sy1:.1f} Q {cxp:.1f} {cyp:.1f} {sx2:.1f} {sy2:.1f}",
                stroke="#475569" if not is_back else "#64748b",
                sw=1.8,
                dash="5,4" if (is_dashed or (is_back and not is_fsm)) else None,
            )
            ang = math.atan2(sy2 - cyp, sx2 - cxp)
            if directed:
                svg.arrow_head(sx2, sy2, ang, "#475569", 9.5)
            if merged_lbl:
                bx = 0.25 * sx1 + 0.5 * cxp + 0.25 * sx2
                by = 0.25 * sy1 + 0.5 * cyp + 0.25 * sy2
                edge_labels.append((bx, by + (15.0 if has_opposite else 3.0), merged_lbl))
            continue

        # Leads that skip columns can approach their destination from a free outside edge.
        if not is_fsm and horizontal and layer[v] - layer[u] > 1:
            sides = (1, -1) if (y1 + y2) / 2 >= H / 2 else (-1, 1)
            obstacles = [box for n, box in boxes.items() if n not in (u, v)]
            for side in sides:
                lane = lower_lane if side > 0 else upper_lane
                p = boundary(nmap[u], x1, y1, 0, side)
                q = boundary(nmap[v], x2, y2, 0, side)
                points = [p, (p[0], lane), (q[0], lane), q]
                if not any(crosses_rect(a, b, rect) for a, b in zip(points, points[1:]) for rect in obstacles):
                    break
            else:
                points = []
            if points:
                svg.path("M " + " L ".join(f"{x:.1f} {y:.1f}" for x, y in points),
                         stroke="#475569", sw=1.8, dash="5,4" if is_dashed else None)
                if directed:
                    svg.arrow_head(*q, -side * math.pi / 2, "#475569", 9.5)
                if merged_lbl:
                    edge_labels.append(((p[0] + q[0]) / 2.0, lane + side * 13.0, merged_lbl))
                if side > 0 and lower_lane + 12 < H - 18:
                    lower_lane += 12
                elif side < 0 and upper_lane - 12 > 18:
                    upper_lane -= 12
                continue

        if not is_fsm and horizontal and abs(dy) > 1:
            sx1, sy1 = boundary(nmap[u], x1, y1, dx, 0)
            sx2, sy2 = boundary(nmap[v], x2, y2, -dx, 0)
            midx = (sx1 + sx2) / 2.0
            svg.path(
                f"M {sx1:.1f} {sy1:.1f} L {midx:.1f} {sy1:.1f} "
                f"L {midx:.1f} {sy2:.1f} L {sx2:.1f} {sy2:.1f}",
                stroke="#475569", sw=1.8, dash="5,4" if is_dashed else None,
            )
            ang = 0.0 if sx2 > midx else math.pi
            lx, ly = (sx1 + midx) / 2.0, sy1 - 8.0
        elif not is_fsm and not horizontal and abs(dx) > 1:
            sx1, sy1 = boundary(nmap[u], x1, y1, 0, dy)
            sx2, sy2 = boundary(nmap[v], x2, y2, 0, -dy)
            midy = (sy1 + sy2) / 2.0
            svg.path(
                f"M {sx1:.1f} {sy1:.1f} L {sx1:.1f} {midy:.1f} "
                f"L {sx2:.1f} {midy:.1f} L {sx2:.1f} {sy2:.1f}",
                stroke="#475569", sw=1.8, dash="5,4" if is_dashed else None,
            )
            ang = math.pi / 2.0 if sy2 > midy else -math.pi / 2.0
            lx, ly = sx1 - 12.0, (sy1 + midy) / 2.0
        else:
            sx1, sy1 = boundary(nmap[u], x1, y1, dx, dy)
            sx2, sy2 = boundary(nmap[v], x2, y2, -dx, -dy)
            svg.line(sx1, sy1, sx2, sy2, stroke="#475569", sw=1.8,
                     dash="5,4" if is_dashed else None)
            ang = math.atan2(sy2 - sy1, sx2 - sx1)
            lx, ly = (sx1 + sx2) / 2.0, (sy1 + sy2) / 2.0 - 8.0
        if directed:
            svg.arrow_head(sx2, sy2, ang, "#475569", 9.5)
        if merged_lbl:
            edge_labels.append((lx, ly, merged_lbl))

    for x, y, label in edge_labels:
        svg.text_bg(x, y, label, size=10.5)

    # --- گره‌ها ---
    for nd in nodes:
        cx, cy = pos2d[nd.nid]
        w, h = sizes[nd.nid]
        if nd.shape == "end":
            svg.circle(cx, cy, w / 2.0, fill="#ffffff", stroke="#0f172a", sw=1.6)
            svg.circle(cx, cy, w / 2.0 - 3.5, fill="#0f172a", stroke="#0f172a", sw=0.8)
            continue
        fill, stroke = "#eff6ff", "#0072b2"
        if nd.shape == "diamond":
            fill, stroke = "#fef9c3", "#e69f00"
        elif nd.shape in ("circle", "doublecircle"):
            fill, stroke = "#f0fdf4", "#009e73"
        elif nd.shape == "round":
            fill, stroke = "#fdf4ff", "#cc79a7"

        if nd.initial:
            dx = (1 if direction == "RL" else -1) if horizontal else 0
            dy = 0 if horizontal else (1 if direction == "BT" else -1)
            x, y = boundary(nd, cx, cy, dx, dy)
            svg.line(x + 34 * dx, y + 34 * dy, x + dx, y + dy, stroke="#0f172a", sw=2.0)
            svg.arrow_head(x + dx, y + dy, math.atan2(-dy, -dx), "#0f172a", 9.0)

        if nd.shape in ("circle", "doublecircle"):
            svg.circle(cx, cy, w / 2.0, fill=fill, stroke=stroke, sw=2.0)
            if nd.shape == "doublecircle":
                svg.circle(cx, cy, w / 2.0 - 4.5, fill="none", stroke=stroke, sw=1.6)
        elif nd.shape == "diamond":
            svg.poly([(cx, cy - h / 2.0), (cx + w / 2.0, cy),
                      (cx, cy + h / 2.0), (cx - w / 2.0, cy)],
                     fill=fill, stroke=stroke, sw=2.0)
        else:
            rx = 18.0 if nd.shape == "round" else 8.0
            svg.rect(cx - w / 2.0, cy - h / 2.0, w, h, fill=fill, stroke=stroke, sw=2.0, rx=rx)
        svg.text(cx, cy + 4.5, nd.label or nd.nid, size=12.0, anchor="middle",
                 weight="bold", fill="#0f172a", math_fmt=True)
    return svg


def _render_flowchart_graphic(code: str, dpi: int, is_fsm: bool):
    return _render_plot_graphic(build_flowchart_svg(code, is_fsm=is_fsm).finish(), dpi)


def render_flowchart(code: str, dpi: int = 150, is_fsm: bool = False) -> bytes:
    return _render_flowchart_graphic(code, dpi, is_fsm).png


# ----------------------------------------------------------------------------
# بخش ۶: اجرای امن و Thread-Safe اسکریپت Matplotlib (opt-in)
# ----------------------------------------------------------------------------
_MPL_ALLOWED_MODULES = frozenset({
    "numpy", "math", "random", "itertools", "functools", "operator",
    "collections", "matplotlib", "matplotlib.figure", "matplotlib.patches",
    "matplotlib.colors", "matplotlib.cm", "matplotlib.pyplot",
    "mpl_toolkits", "mpl_toolkits.mplot3d", "scipy",
})

_BANNED_NAMES = frozenset({
    "eval", "exec", "compile", "open", "getattr", "setattr", "delattr",
    "globals", "locals", "vars", "breakpoint", "input", "__import__",
    "os", "sys", "subprocess", "shutil", "pathlib", "socket", "ctypes", "importlib",
})

_BANNED_ATTRS = _BANNED_NAMES | {
    "savefig", "system", "popen", "spawn", "fork", "execv", "execl",
    "remove", "unlink", "rmdir", "write", "writelines",
    "to_csv", "to_excel", "to_file",
}

_MPL_SAFE_BUILTINS = {
    n: getattr(_builtins, n)
    for n in (
        "abs", "all", "any", "bool", "chr", "complex", "dict", "divmod",
        "enumerate", "filter", "float", "format", "frozenset", "int",
        "isinstance", "iter", "len", "list", "map", "max", "min", "next",
        "ord", "pow", "range", "repr", "reversed", "round", "set", "slice",
        "sorted", "str", "sum", "tuple", "zip", "True", "False", "None",
        "ValueError", "TypeError", "RuntimeError", "KeyError", "IndexError",
        "ZeroDivisionError", "Exception",
    )
    if hasattr(_builtins, n)
}

_MPL_LOCK = threading.RLock()


def _validate_python_ast(py_code: str) -> ast.Module:
    """ممیزی ایستا روی AST برای جلوگیری از فرار سندباکس."""
    try:
        tree = ast.parse(py_code, mode="exec")
    except SyntaxError as exc:
        raise RenderError(f"خطای نحوی در اسکریپت Matplotlib: {exc}") from exc

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if alias.name not in _MPL_ALLOWED_MODULES and root not in _MPL_ALLOWED_MODULES:
                    raise SecurityError(f"واردات ماژول غیرمجاز مسدود شد: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root = mod.split(".")[0]
            if mod not in _MPL_ALLOWED_MODULES and root not in _MPL_ALLOWED_MODULES:
                raise SecurityError(f"واردات از ماژول غیرمجاز مسدود شد: {mod}")
        elif isinstance(node, ast.Attribute):
            if node.attr.startswith("_") or node.attr in _BANNED_ATTRS:
                raise SecurityError(f"دسترسی به صفت محافظت‌شده مسدود شد: .{node.attr}")
        elif isinstance(node, ast.Name):
            if node.id.startswith("__") or node.id in _BANNED_NAMES:
                raise SecurityError(f"استفاده از شناسه غیرمجاز مسدود شد: {node.id}")
    return tree


_MPL_CHILD = r"""
import sys, os, warnings
warnings.filterwarnings("ignore")
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.figure import Figure
import numpy as np, math
code = sys.stdin.read()
dpi = int(sys.argv[2]) if len(sys.argv) > 2 else 150
plt.show = lambda *a, **k: None
ns = {"plt": plt, "np": np, "numpy": np, "math": math, "pyplot": plt, "Figure": Figure}
exec(compile(code, "<user_plot>", "exec"), ns, ns)
out = sys.argv[1]
seen = set()
n = 0
def _save(fig):
    global n
    if id(fig) in seen:
        return
    seen.add(id(fig))
    fig.savefig(os.path.join(out, f"fig{n:02d}.png"), dpi=dpi, bbox_inches="tight")
    n += 1
for v in ns.values():
    if isinstance(v, Figure):
        _save(v)
for i in plt.get_fignums():
    _save(plt.figure(i))
sys.exit(0 if n else 3)
"""


def _combine_pngs(pngs: List[bytes], gap: int = 14) -> bytes:
    if len(pngs) == 1:
        return pngs[0]
    from PIL import Image
    from engine_circuit import _check_raster_size

    sizes = [_png_size(png) for png in pngs]
    width = max(w for w, _ in sizes)
    height = sum(h for _, h in sizes) + (len(pngs) - 1) * gap
    _check_raster_size(width, height)
    canvas = Image.new("RGB", (width, height), "white")
    y = 0
    for png, (w, h) in zip(pngs, sizes):
        with Image.open(io.BytesIO(png)) as image:
            picture = image.convert("RGBA")
            canvas.paste(picture, ((width - w) // 2, y), picture)
        y += h + gap
    output = io.BytesIO()
    canvas.save(output, format="PNG")
    return output.getvalue()


def run_matplotlib(
    py_code: str,
    dpi: int = 150,
    timeout: int = 45,
    isolated: bool = False,
    allow_unsafe_python: bool = False,
) -> bytes:
    """اجرای کنترل‌شده اسکریپت Matplotlib — به‌صورت پیش‌فرض غیرفعال است.

    فعال‌سازی: allow_unsafe_python=True یا متغیر محیطی SARV_ALLOW_UNSAFE_PYTHON=1.
    حالت isolated=True اجرا را به subprocess با timeout می‌برد (توصیه‌شده).
    """
    env_allow = os.environ.get("SARV_ALLOW_UNSAFE_PYTHON", "").strip().lower() in ("1", "true", "yes")
    if not (allow_unsafe_python or env_allow):
        raise SecurityError(
            "اجرای مستقیم کد پایتون Matplotlib به دلایل امنیتی غیرفعال است. "
            "از بلوک‌های امن plot2d / plot-polar / plot-multi / plot3d استفاده کنید "
            "یا گزینه allow_unsafe_python=True را صراحتاً فعال نمایید."
        )

    tree = _validate_python_ast(py_code)

    if isolated:
        with tempfile.TemporaryDirectory() as td:
            try:
                proc = subprocess.run(
                    [sys.executable, "-c", _MPL_CHILD, td, str(dpi)],
                    input=py_code.encode("utf-8"),
                    capture_output=True,
                    timeout=timeout,
                )
            except subprocess.TimeoutExpired:
                raise RenderError(f"اجرای Matplotlib بیش از {timeout} ثانیه طول کشید (متوقف شد)") from None
            if proc.returncode != 0:
                msg = proc.stderr.decode("utf-8", "replace").strip().splitlines()
                raise RenderError("خطای اجرای Matplotlib: " + (msg[-1] if msg else "ناشناخته"))
            files = sorted(os.path.join(td, f) for f in os.listdir(td) if f.endswith(".png"))
            if not files:
                raise RenderError("اسکریپت Matplotlib هیچ شکلی تولید نکرد")
            pngs = []
            for f in files:
                with open(f, "rb") as fh:
                    pngs.append(fh.read())
            return _combine_pngs(pngs)

    import matplotlib
    matplotlib.use("Agg")
    from matplotlib.backends.backend_agg import FigureCanvasAgg
    from matplotlib.figure import Figure
    import matplotlib.pyplot as plt
    import numpy as np

    def _safe_import(name, globals_=None, locals_=None, fromlist=(), level=0):
        root = name.split(".")[0]
        if name not in _MPL_ALLOWED_MODULES and root not in _MPL_ALLOWED_MODULES:
            raise ImportError(f"واردات مجاز نیست: {name}")
        mod = importlib.import_module(name)
        return importlib.import_module(root) if not fromlist else mod

    built = dict(_MPL_SAFE_BUILTINS)
    built["__import__"] = _safe_import

    with _MPL_LOCK:
        ns: Dict[str, Any] = {
            "plt": plt, "np": np, "numpy": np, "math": math,
            "Figure": Figure, "FigureCanvasAgg": FigureCanvasAgg,
            "__builtins__": built, "__name__": "__plot__",
        }
        old_show, old_pause, old_ion = plt.show, plt.pause, plt.ion
        plt.show = lambda *a, **k: None
        plt.pause = lambda *a, **k: None
        plt.ion = lambda *a, **k: None
        plt.close("all")
        try:
            exec(compile(tree, "<user_plot>", "exec"), ns, ns)
            figs: List[bytes] = []
            seen_figs = set()
            for v in ns.values():
                if isinstance(v, Figure) and id(v) not in seen_figs:
                    seen_figs.add(id(v))
                    if v.canvas is None:
                        FigureCanvasAgg(v)
                    buf = io.BytesIO()
                    v.savefig(buf, format="png", dpi=dpi, bbox_inches="tight")
                    figs.append(buf.getvalue())
            for i in plt.get_fignums():
                fig = plt.figure(i)
                if id(fig) not in seen_figs:
                    seen_figs.add(id(fig))
                    buf = io.BytesIO()
                    fig.savefig(buf, format="png", dpi=dpi, bbox_inches="tight")
                    figs.append(buf.getvalue())
            if not figs:
                raise RenderError("اسکریپت Matplotlib هیچ شکلی تولید نکرد (plt.figure/plt.plot؟)")
            return _combine_pngs(figs)
        finally:
            plt.show, plt.pause, plt.ion = old_show, old_pause, old_ion
            plt.close("all")


# ----------------------------------------------------------------------------
# کارت خطای گرافیکی و دیسپچر هوشمند
# ----------------------------------------------------------------------------
def render_error_png(
    title: str,
    detail: str = "",
    snippet: str = "",
    width: int = 780,
    height: int = 400,
    dpi: int = 120,
) -> bytes:
    svg = SVG(width, height)
    svg.rect(0, 0, width, height, fill="#fef2f2")
    svg.rect(0, 0, width, 56, fill="#dc2626")
    svg.poly([(30, 14), (46, 42), (14, 42)], fill="#ffffff")
    svg.text(30, 38, "!", size=19, anchor="middle", weight="bold", fill="#dc2626")
    svg.text(60, 36, title, size=16.5, weight="bold", fill="#ffffff")
    y = 90
    for line in textwrap.wrap(str(detail), width=78) or [""]:
        svg.text(34, y, line, size=12.5, fill="#7f1d1d")
        y += 22
        if y > height - 140:
            break
    if snippet:
        y += 6
        svg.rect(28, y - 18, width - 56, min(height - y - 18, 140),
                 fill="#ffffff", stroke="#fca5a5", sw=1.2, rx=8)
        yy = y + 2
        for line in str(snippet).splitlines()[:7]:
            svg.text(40, yy, line[:108], size=10.5, fill="#991b1b", mono=True)
            yy += 16
    svg.text(width - 20, height - 12, f"chart-engine v{__version__}", size=10,
             anchor="end", fill="#b91c1c")
    return svg_to_png(svg.finish(), dpi)


_PLOT_TAGS = {
    "python": "matplotlib", "py": "matplotlib", "matplotlib": "matplotlib",
    "python-plot": "matplotlib",
    "mermaid": "flowchart", "dot": "flowchart", "graphviz": "flowchart",
    "flowchart": "flowchart", "graph": "flowchart",
    "fsm": "fsm", "state": "fsm", "mealy": "fsm", "moore": "fsm",
    "plot-polar": "polar", "polar": "polar",
    "plot-multi": "multi", "multi": "multi", "multipanel": "multi",
    "plot-oblique": "oblique", "oblique": "oblique",
    "plot3d-implicit": "implicit3d", "implicit3d": "implicit3d",
    "implicit": "implicit3d", "quadric": "implicit3d",
    "plot3d": "surface3d", "3d": "surface3d", "surface": "surface3d",
    "diagram3d": "surface3d",
    "tikz": "plot2d", "pgfplots": "plot2d", "plot": "plot2d",
    "plot2d": "plot2d", "axis": "plot2d",
}
PLOT_FENCE_TAGS = frozenset(_PLOT_TAGS)

def classify_code(code: str, block_tag: str = "") -> str:
    tag = (block_tag or "").strip().lower()
    s = code.strip()
    if tag in _PLOT_TAGS:
        if tag in {"tikz", "pgfplots", "axis"} and _ADDPLOT3_RE.search(s):
            return "surface3d"
        return _PLOT_TAGS[tag]
    if tag:
        m = re.search(
            r"(python|mermaid|dot|graphviz|plot3d-implicit|implicit|plot-polar|polar|"
            r"plot-multi|multi|plot-oblique|oblique|plot3d|3d|pgfplots|tikz|plot2d|"
            r"flowchart|fsm|state|mealy|moore)", tag)
        if m:
            return _PLOT_TAGS.get(m.group(1), "plot2d")

    low = s.lower()
    if s.startswith("{"):
        if '"panels"' in s:
            return "multi"
        if '"curves"' in s:
            return "polar"
        if '"angle_deg"' in s or ('"points"' in s and '"u"' in s):
            return "oblique"

    if (re.search(r"^\s*(?:import\s+matplotlib|from\s+matplotlib|import\s+numpy|from\s+numpy)",
                  s, re.I | re.M)
            or re.search(r"\bplt\s*\.\s*\w+", s)
            or re.search(r"\bpyplot\s*\.", s)):
        if not re.search(r"\\begin\{|\\addplot", s):
            return "matplotlib"

    if (re.search(r"^\s*(?:flowchart|graph|stateDiagram(?:-v2)?)\b", s, re.I | re.M)
            or "-->" in s
            or re.search(r"^\s*(?:strict\s+)?(?:di)?graph\b[^{;\n]*\{", s, re.I | re.M)):
        if not re.search(r"\\addplot|\\begin\{axis\}", s):
            if (re.search(r"^\s*stateDiagram", s, re.I | re.M)
                    or re.search(r"^\s*(?:init(?:ial)?|accept(?:ing)?)\b", s, re.I | re.M)):
                return "fsm"
            return "flowchart"

    if r"\addplot3" in s or "addplot3" in low:
        return "surface3d"
    if r"\addplot" in s or r"\begin{axis}" in s:
        return "plot2d"
    if re.search(r"\btheta\b|θ", s) and re.search(r"^\s*r\s*(?:\([^)]*\))?\s*=", s, re.I | re.M):
        return "polar"
    if re.fullmatch(r"[^<>]*", s) and "\n" not in s and len(s) < 400:
        if re.search(r"\bx\b", s) and re.search(r"\by\b", s) and re.search(r"\bz\b", s):
            return "implicit3d"
        if re.search(r"\bx\b", s) and re.search(r"\by\b", s):
            return "surface3d"
        if re.search(r"[a-zA-Z_]\w*\s*[(^]|\b(sin|cos|tan|exp|log|ln|sqrt)\b", s):
            return "plot2d"
    return "unknown"


@dataclass
class RenderResult:
    png: bytes
    kind: str
    warnings: List[str] = field(default_factory=list)
    meta: Dict[str, Any] = field(default_factory=dict)
    svg: Optional[str] = None

    def save(self, path: str) -> str:
        with open(path, "wb") as fh:
            fh.write(self.png)
        return path

    @property
    def ok(self) -> bool:
        return self.kind != "error"


def render(
    code: str,
    block_tag: str = "",
    *,
    width: Optional[int] = None,
    height: Optional[int] = None,
    dpi: int = 150,
    mode: str = "auto",
    strict: bool = False,
    isolated_matplotlib: bool = False,
    allow_unsafe_python: bool = False,
    azim: float = -60.0,
    elev: float = 28.0,
    colorbar: bool = True,
    **kw,
) -> RenderResult:
    kind = classify_code(code, block_tag)
    warnings: List[str] = []
    vector = None
    if kind == "unknown":
        if strict:
            raise RenderError("نوع کد نمودار تشخیص داده نشد")
        return RenderResult(
            render_error_png(
                "نوع کد تشخیص داده نشد",
                "از تگ‌های plot2d / plot-polar / plot-multi / plot-oblique / plot3d / "
                "plot3d-implicit / mermaid / fsm استفاده کنید.",
                snippet=code[:360],
            ),
            "error",
            ["unknown format"],
            {"tag": block_tag},
        )
    try:
        if kind == "matplotlib":
            data = run_matplotlib(code, dpi=dpi, isolated=isolated_matplotlib,
                                  allow_unsafe_python=allow_unsafe_python)
        else:
            if kind in {"flowchart", "fsm"}:
                svg = build_flowchart_svg(code, is_fsm=kind == "fsm")
            elif kind == "polar":
                svg = build_polar_svg(code, width or 680, height or 640)
            elif kind == "multi":
                svg = build_multi_panel_svg(code, width or 760, height or 0)
            elif kind == "oblique":
                svg = build_oblique_svg(code, width or 680, height or 600)
            elif kind in {"surface3d", "implicit3d"}:
                svg = build_3d_svg(
                    code, width or 820, height or 620,
                    mode=mode if mode in {"wire", "both"} else "surface",
                    azim=azim, elev=elev, colorbar=colorbar, force_implicit=kind == "implicit3d",
                )
            else:
                svg = build_plot2d_svg(code, width or 760, height or 500)
            graphic = _render_plot_graphic(svg.finish(), dpi)
            data, vector = graphic.png, graphic.svg
            warnings.extend(graphic.warnings)
    except Exception as exc:
        logger.exception("render failed for kind=%s", kind)
        if strict:
            raise
        return RenderResult(
            render_error_png(f"خطا در رندر {kind}", str(exc), snippet=code[:360]),
            "error",
            [str(exc)],
            {"kind": kind},
        )
    return RenderResult(data, kind, warnings, {"tag": block_tag}, svg=vector)


# ----------------------------------------------------------------------------
# کلاس سازگار با موتور قبلی + متدهای تخصصی v3
# ----------------------------------------------------------------------------
class Diagram3DEngine:
    """API عمومی — امضاهای قدیمی حفظ شده‌اند (سازگاری عقب‌رو 100%)."""

    @staticmethod
    def render_pgfplots_2d(code: str, width: int = 760, height: int = 500,
                           dpi: int = 150) -> bytes:
        return render_plot2d(code, width, height, dpi)

    @staticmethod
    def render_polar(code: str, width: int = 680, height: int = 640,
                     dpi: int = 150) -> bytes:
        return render_polar(code, width, height, dpi)

    @staticmethod
    def render_multi_panel(code: str, width: int = 760, height: int = 0,
                           dpi: int = 150) -> bytes:
        return svg_to_png(build_multi_panel_svg(code, width, height).finish(), dpi)

    @staticmethod
    def render_oblique(code: str, width: int = 680, height: int = 600,
                       dpi: int = 150) -> bytes:
        return svg_to_png(build_oblique_svg(code, width, height).finish(), dpi)

    @staticmethod
    def render_3d_surface(
        expr: str = "sin(sqrt(x^2 + y^2))",
        width: int = 820,
        height: int = 620,
        dpi: int = 150,
        mode: str = "surface",
        azim: float = -60.0,
        elev: float = 28.0,
        colorbar: bool = True,
    ) -> bytes:
        return render_surface3d(expr, width, height, dpi, mode=mode, azim=azim,
                                elev=elev, colorbar=colorbar)

    @staticmethod
    def render_implicit_3d(code: str, width: int = 820, height: int = 620,
                           dpi: int = 150) -> bytes:
        return render_surface3d(code, width, height, dpi, force_implicit=True)

    @staticmethod
    def render_flowchart_mermaid(code: str, dpi: int = 150) -> bytes:
        return render_flowchart(code, dpi, is_fsm=False)

    @staticmethod
    def render_fsm(code: str, dpi: int = 150) -> bytes:
        return render_flowchart(code, dpi, is_fsm=True)

    @staticmethod
    def render_python_matplotlib(
        py_code: str,
        dpi: int = 150,
        isolated: bool = False,
        allow_unsafe_python: bool = False,
    ) -> bytes:
        return run_matplotlib(py_code, dpi=dpi, isolated=isolated,
                              allow_unsafe_python=allow_unsafe_python)

    @classmethod
    def render_any_plot_or_3d(
        cls,
        code: str,
        block_tag: str = "",
        dpi: int = 150,
        strict: bool = False,
        allow_unsafe_python: bool = False,
    ) -> bytes:
        return render(code, block_tag, dpi=dpi, strict=strict,
                      allow_unsafe_python=allow_unsafe_python).png

    @staticmethod
    def render_result(code: str, block_tag: str = "", **kw) -> RenderResult:
        return render(code, block_tag, **kw)


PlotAnd3DEngine = Diagram3DEngine          # نام مستعار سازگاری 100%


# ----------------------------------------------------------------------------
# خودآزمایی + گالری دمو
# ----------------------------------------------------------------------------
def _self_test() -> None:
    """آزمون‌های سریع هسته ریاضی/پارسرها (بدون نیاز به backend رستر)."""
    assert abs(safe_eval("2pi", {}) - 2 * math.pi) < 1e-12
    assert abs(safe_eval("1e-3", {}) - 0.001) < 1e-15
    assert abs(safe_eval("log10(100)", {}) - 2.0) < 1e-12
    assert abs(safe_eval(r"\frac{1}{2}+\sqrt{9}", {}) - 3.5) < 1e-12
    assert safe_eval("2^3^2", {}) == 512.0
    assert safe_eval("-2^2", {}) == -4.0
    assert safe_eval("x^2", {"x": 3}) == 9.0
    assert abs(safe_eval("sin(pi/2)", {}) - 1.0) < 1e-12
    try:
        safe_eval("atan2(1)", {})
        raise AssertionError("arity check failed")
    except EvalError:
        pass
    try:
        safe_eval("unknown_func(1)", {})
        raise AssertionError("unknown function check failed")
    except EvalError:
        pass
    assert _HEX_RE.match(to_hex("green!60!black"))
    assert abs(detect_polar_period(compile_expression("sin(2.5*theta)")) - 4 * math.pi) < 1e-9
    assert abs(detect_polar_period(compile_expression("2+sin(2.4*theta)")) - 10 * math.pi) < 1e-9
    assert abs(detect_polar_period(compile_expression("sin(8*theta/5)")) - 10 * math.pi) < 1e-9
    assert normalize_expression("r(theta) = 2+sin(theta)").startswith("2+")
    ax, ss = parse_pgfplots(r"\begin{axis}\addplot {\frac{1}{x^2}};\addplot {e^{-x^2}};\end{axis}")
    assert len(ss) == 2
    s3 = parse_3d("{x^2+y^2+z^2-1}")
    assert s3.kind == "implicit"
    nn, ee, dd = parse_flowchart("init S0\naccept S2\nS0 -->|0/0| S1\nS1 -->|1/1| S2", is_fsm=True)
    assert len(nn) == 3 and len(ee) == 2
    assert any(n.initial for n in nn) and any(n.shape == "doublecircle" for n in nn)


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO, format="%(levelname)s %(message)s")
    _self_test()
    print("self-test: OK")
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "demo_outputs_v3")
    os.makedirs(out_dir, exist_ok=True)
    demos = {
        "v3_01_analytic_2d.png": (
            "plot2d",
            r"""\begin{axis}[domain=-3:3, ymin=-3, ymax=4, axis lines=middle, inline labels=true,
title={توابع نمایی و لگاریتمی}]
\addplot[blue, thick] {exp(x)};
\addplot[red, thick] {ln(x)};
\addplot[green!60!black, dashed] {x};
\addlegendentry{y = e^x}
\addlegendentry{y = \ln(x)}
\addlegendentry{y = x}
\end{axis}""",
        ),
        "v3_02_nested_frac_even_pole.png": (
            "plot2d",
            r"""\begin{axis}[domain=-3:3, ymin=-2, ymax=8, title={آزمون کسر تودرتو و قطب زوج}]
\addplot[blue, thick] {\frac{1}{x^2}};
\addplot[red, dashed] {e^{-x^2}};
\addlegendentry{1/x^2}
\addlegendentry{e^{-x^2}}
\end{axis}""",
        ),
        "v3_03_polar_rational.png": (
            "plot-polar",
            "title: رُز قطبی با دوره خودکار 10π\nr(theta) = 2 + sin(2.4*theta)",
        ),
        "v3_04_multi_compton.png": (
            "plot-multi",
            json.dumps({
                "title": "طیف پراکندگی کامپتون (محور مشترک)",
                "xlabel": "Wavelength (pm)",
                "ylabel": "Intensity",
                "domain": [68, 78],
                "vlines": [70.9],
                "panels": [
                    {"label": "φ = 0°", "expr": "exp(-((x-70.9)/0.45)^2)", "peak": 70.9},
                    {"label": "φ = 90°",
                     "expr": "0.6*exp(-((x-70.9)/0.45)^2) + 0.9*exp(-((x-73.3)/0.5)^2)",
                     "peak": 73.3},
                    {"label": "φ = 135°",
                     "expr": "0.4*exp(-((x-70.9)/0.45)^2) + 1.0*exp(-((x-75.0)/0.55)^2)",
                     "peak": 75.0},
                ],
            }),
        ),
        "v3_05_implicit_3d_ellipsoid.png": (
            "plot3d-implicit",
            "[domain=-2.5:2.5, title={بیضی‌گون ضمنی}] {x^2/4 + y^2/2.25 + z^2 - 1}",
        ),
        "v3_06_fsm_mealy.png": (
            "fsm",
            "init S0\naccept S2\nS0 -->|0/0| S0\nS0 -->|1/0| S1\n"
            "S1 -->|0/1| S0\nS1 -->|1/1| S2\nS2 -->|0/0, 1/0| S1",
        ),
        "v3_07_mermaid_graph_td.png": (
            "mermaid",
            "graph TD\nA[ورودی] --> B{شرط}\nB -->|بله| C[خروجی]\nB -->|خیر| A",
        ),
        "v3_08_3d_sombrero.png": (
            "plot3d",
            r"""\addplot3[domain=-6:6, y domain=-6:6, samples=52,
title={سطح کلاه مکزیکی}] {sin(sqrt(x^2+y^2))}""",
        ),
        "v3_09_3d_torus.png": (
            "plot3d",
            r"\addplot3[domain=0:6.283, y domain=0:6.283, samples=44] "
            r"({(2+cos(u))*cos(v)}, {(2+cos(u))*sin(v)}, {sin(u)})",
        ),
        "v3_10_2d_param.png": (
            "plot2d",
            r"""\begin{axis}[domain=0:6.283, samples=400, title={منحنی پارامتری لیساژو}]
\addplot[purple, line width=1.4pt] ({sin(3*t)}, {sin(4*t)});
\addplot[only marks, mark=*, orange] coordinates {(0,0) (0.5,0.8) (1,0.2) (1.5,-0.6)};
\end{axis}""",
        ),
        "v3_11_matplotlib.png": (
            "python",
            "import matplotlib.pyplot as plt\n"
            "import numpy as np\n"
            "x = np.linspace(0, 4*np.pi, 400)\n"
            "fig, ax = plt.subplots(figsize=(6,4))\n"
            "ax.plot(x, np.sin(x)*np.exp(-x/8), label='damped')\n"
            "ax.fill_between(x, 0, np.sin(x)*np.exp(-x/8), alpha=.2)\n"
            "ax.set_title('Matplotlib sandbox')\n"
            "ax.legend()\n"
            "plt.show()",
        ),
        "v3_12_error_card.png": (
            "plot2d",
            r"\begin{axis}\addplot {unknown_func(q)};\end{axis}",
        ),
    }
    print(f"chart-engine v{__version__} — ساخت گالری تست در {out_dir}")
    for fname, (tag, code) in demos.items():
        extra = {"allow_unsafe_python": True} if tag == "python" else {}
        res = render(code, tag, dpi=140, **extra)
        res.save(os.path.join(out_dir, fname))
        print(f"  [{'OK ' if res.ok else 'ERR'}] {fname:34s} kind={res.kind}")
    print("پایان.")
