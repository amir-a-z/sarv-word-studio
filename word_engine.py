# -*- coding: utf-8 -*-
r"""
word_engine.py — Production-Hardened Persian/English Scientific & Engineering
Markdown/LaTeX-to-Word (.docx) Orchestrator (Version 3.2.1)
===============================================================================
v3.2.1 — رفع باگ‌های تأییدشده با تست اجرایی:

  * FIX-A: parse_markdown_table_row از اسپن `[[fig:id|width=..]]` محافظت می‌کند
           (پایپِ داخل کروشه دیگر سلول را نمی‌شکند).
  * FIX-B: توکنایزر درون‌خطی از کد-اسپن چندبک‌تیکی (``x**2``) پشتیبانی می‌کند.
  * FIX-C: رجکس width سخت‌گیرانه شد + float() ایمن (2.4.5 دیگر crash نمی‌دهد).
  * FIX-D: ارجاع‌های پشت‌سرهم [[fig:a]][[fig:b]] دیگر AttributeError نمی‌دهند
           (محافظ current_p در همهٔ شاخه‌ها).
  * FIX-E: هر بلوک متنی داخل try/except ایزوله شد؛ خطای یک خط کل سند را نمی‌سوزاند.
  * FIX-F: `$$...$$` میان‌خطی به‌صورت ریاضی درون‌خطی در همان پاراگراف می‌ماند.
  * FIX-G: نرمال‌سازی OMML هر ریشه‌ای را ایمن در <m:oMath> می‌پوشاند.
  * FIX-H: بلوک defer بدون ارجاع، هشدار می‌دهد و رندر می‌شود (حذف بی‌صدا ممنوع).
  * FIX-I: python/matplotlib بدون allow_unsafe_python → کادر کد + هشدار (نه خطا).
  * FIX-J: get_capabilities() خطاهای import موتورها را گزارش می‌کند + diagnose().
  * FIX-K: عرض شکل درون سلول از عرض واقعی ستون تجاوز نمی‌کند.
  * FIX-L: پیش‌نمایش HTML با همان پارسر جدول/لیستِ Word همگام شد.

API عمومی سازگار عقب‌رو 100%:
  build_word_document / WordDocumentBuilder / get_capabilities / check_fonts
  sanitize_filename / validate_output_folder / validate_document
  render_preview_html
===============================================================================
"""

from __future__ import annotations

import base64
import functools
import hashlib
import html as _html
import io
import os
import re
import shutil
import struct
import sys
import tempfile
import time
import unicodedata
import zipfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple

from docx import Document
from docx.enum.table import WD_ALIGN_VERTICAL, WD_TABLE_ALIGNMENT
from docx.enum.text import WD_ALIGN_PARAGRAPH
from docx.opc.constants import RELATIONSHIP_TYPE as RT
from docx.opc.packuri import PackURI
from docx.opc.part import Part
from docx.oxml import OxmlElement, parse_xml
from docx.oxml.ns import nsdecls, qn
from docx.shared import Inches, Pt
from lxml import etree

_IMPORT_ERRORS: Dict[str, str] = {}
_WORD_SVG_NS = "http://schemas.microsoft.com/office/drawing/2016/SVG/main"
_WORD_SVG_EXTENSION = "{96DAC541-7B7A-43D3-8B79-37D633B846F1}"

try:
    from engine_math import MathEngine
    _HAS_MATH_ENGINE = True
except Exception as _e:
    MathEngine = None  # type: ignore[assignment]
    _HAS_MATH_ENGINE = False
    _IMPORT_ERRORS["engine_math"] = f"{type(_e).__name__}: {_e}"

try:
    from engine_circuit import CIRCUIT_FENCE_TAGS, CircuitEngine
    _HAS_CIRCUIT_ENGINE = True
except Exception as _e:
    CircuitEngine = None  # type: ignore[assignment]
    CIRCUIT_FENCE_TAGS = frozenset()
    _HAS_CIRCUIT_ENGINE = False
    _IMPORT_ERRORS["engine_circuit"] = f"{type(_e).__name__}: {_e}"

try:
    from engine_plots_3d import Diagram3DEngine, PLOT_FENCE_TAGS
    _HAS_PLOT_ENGINE = True
except Exception as _e:
    Diagram3DEngine = None  # type: ignore[assignment]
    PLOT_FENCE_TAGS = frozenset()
    _HAS_PLOT_ENGINE = False
    _IMPORT_ERRORS["engine_plots_3d"] = f"{type(_e).__name__}: {_e}"

__version__ = "3.2.1"

__all__ = [
    "WordDocumentBuilder", "build_word_document", "get_capabilities",
    "check_fonts", "sanitize_filename", "validate_output_folder",
    "validate_document", "render_preview_html", "diagnose",
    "parse_document_blocks", "ParsedBlock", "__version__",
]

# ---------------------------------------------------------------------------
# OOXML Namespaces & ECMA-376 Part 1 Strict Element Ordering Tables
# ---------------------------------------------------------------------------

W_NS = "http://schemas.openxmlformats.org/wordprocessingml/2006/main"
M_NS = "http://schemas.openxmlformats.org/officeDocument/2006/math"

CT_PPR_ORDER: Tuple[str, ...] = (
    "pStyle", "keepNext", "keepLines", "pageBreakBefore", "framePr",
    "widowControl", "numPr", "suppressLineNumbers", "pBdr", "shd", "tabs",
    "suppressAutoHyphens", "kinsoku", "wordWrap", "overflowPunct",
    "topLinePunct", "autoSpaceDE", "autoSpaceDN", "bidi", "adjustRightInd",
    "snapToGrid", "spacing", "ind", "contextualSpacing", "mirrorIndents",
    "suppressOverlap", "jc", "textDirection", "textAlignment",
    "textboxTightWrap", "outlineLvl", "divId", "cnfStyle", "rPr", "sectPr",
    "pPrChange",
)

CT_RPR_ORDER: Tuple[str, ...] = (
    "rStyle", "rFonts", "b", "bCs", "i", "iCs", "caps", "smallCaps",
    "strike", "dstrike", "outline", "shadow", "emboss", "imprint", "noProof",
    "snapToGrid", "vanish", "webHidden", "color", "spacing", "w", "kern",
    "position", "sz", "szCs", "highlight", "u", "effect", "bdr", "shd",
    "fitText", "vertAlign", "rtl", "cs", "em", "lang", "eastAsianLayout",
    "specVanish", "oMath", "rPrChange",
)

CT_TCPR_ORDER: Tuple[str, ...] = (
    "cnfStyle", "tcW", "gridSpan", "hMerge", "vMerge", "tcBorders", "shd",
    "noWrap", "tcMar", "textDirection", "tcFitText", "vAlign", "hideMark",
    "headers", "cellIns", "cellDel", "cellMerge", "tcPrChange",
)

CT_TBLPR_ORDER: Tuple[str, ...] = (
    "tblStyle", "tblpPr", "tblOverlap", "bidiVisual", "tblStyleRowBandSize",
    "tblStyleColBandSize", "tblW", "jc", "tblCellSpacing", "tblInd",
    "tblBorders", "shd", "tblLayout", "tblCellMar", "tblLook", "tblCaption",
    "tblDescription", "tblPrChange",
)

CT_SECTPR_ORDER: Tuple[str, ...] = (
    "headerReference", "footerReference", "footnotePr", "endnotePr", "type",
    "pgSz", "pgMar", "paperSrc", "pgBorders", "lnNumType", "pgNumType",
    "cols", "formProt", "vAlign", "noEndnote", "titlePg", "textDirection",
    "bidi", "rtlGutter", "docGrid", "printerSettings", "sectPrChange",
)

_ORDER_INDEX_CACHE: Dict[Tuple[str, ...], Dict[str, int]] = {
    CT_PPR_ORDER: {name: idx for idx, name in enumerate(CT_PPR_ORDER)},
    CT_RPR_ORDER: {name: idx for idx, name in enumerate(CT_RPR_ORDER)},
    CT_TCPR_ORDER: {name: idx for idx, name in enumerate(CT_TCPR_ORDER)},
    CT_TBLPR_ORDER: {name: idx for idx, name in enumerate(CT_TBLPR_ORDER)},
    CT_SECTPR_ORDER: {name: idx for idx, name in enumerate(CT_SECTPR_ORDER)},
}

_IMAGE_SIGNATURES: Tuple[bytes, ...] = (
    b"\x89PNG\r\n\x1a\n",
    b"\xff\xd8\xff",
    b"GIF87a",
    b"GIF89a",
    b"BM",
    b"II*\x00",
    b"MM\x00*",
    b"RIFF",
)

# ---------------------------------------------------------------------------
# Regex Constants & Engine Tag Registries
# ---------------------------------------------------------------------------

_XML_DECL_RE = re.compile(r"^\s*<\?xml[^?]*\?>\s*", re.IGNORECASE)
_FENCE_OPEN_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})([^\n]*)$")
_TIKZ_BEGIN_RE = re.compile(r"\\begin\{(?P<env>circuitikz|tikzpicture|axis)(?P<star>\*?)\}")
_MERMAID_HEADER_RE = re.compile(r"(?:flowchart|graph)[ \t]+(?:TD|TB|LR|RL|BT)[ \t]*;?", re.I)
_MERMAID_NODE_SHAPE = r"(?:\(\[[^\n]*?\]\)|\[[^\n]*?\]|\([^\n]*?\)|\{[^\n]*?\})"
_MERMAID_NODE_LINE_RE = re.compile(rf"\w+{_MERMAID_NODE_SHAPE};?")
_MERMAID_EDGE_LINE_RE = re.compile(
    rf"\w+(?:[ \t]*{_MERMAID_NODE_SHAPE})?[ \t]*(?:--+>|-\.->|==+>)[ \t]*"
    r"(?:\|[^|]*\|[ \t]*)?\w+"
)
_MATH_ENV_BEGIN_RE = re.compile(
    r"\\begin\{(?P<env>equation|align|gather|multline|eqnarray|flalign|alignat)(?P<star>\*?)\}"
)

_CIRCUIT_TO_COMP_RE = re.compile(
    r"\bto\s*\[\s*(?:(?:american|european|cute|full|empty|open|short)\s+)*"
    r"(?:R|C|L|D|V|I|resistor|capacitor|inductor|diode|zener|led|photodiode|"
    r"schottky|varactor|diac|triac|scr|sinsource|vsource|isource|battery|"
    r"switch|spst|spdt|push|potentiometer|pot|rheostat|fuse|lamp|ammeter|"
    r"voltmeter|ohmmeter|coil|contact_no|contact_nc|td_no|td_nc|ol_heater|"
    r"motor|gen|vcvs|vccs|ccvs|cccs|lcore|cpol)\b",
    re.IGNORECASE,
)
_CIRCUIT_BODY_RE = re.compile(
    r"(?:\\begin\{circuitikz\}|"
    r"\b(?:circuitikz|ground|gnd|sinsource|vsource|isource|npn|pnp|nmos|pmos|"
    r"njfet|pjfet|igbt|ujt|op\s*amp|opamp|transformer|xformer_multi|ne555)\b)",
    re.IGNORECASE,
)

# FIX-B: کد-اسپن با ۱ تا ۳ بک‌تیک (``x**2`` و `x**2` هر دو ایمن)
_CODE_SPAN_RE = re.compile(r"(`{1,3})(?!\s)(.+?)(?<!\s)\1", re.DOTALL)
_STANDALONE_BOLD_RE = re.compile(r"(?<!\*)\*\*(?!\*)")
_INLINE_EMPH_RE = re.compile(
    r"(\*\*\*(?!\s)(?:(?!\*\*\*).)+?(?<!\s)\*\*\*|"
    r"\*\*(?!\s)(?:(?!\*\*).)+?(?<!\s)\*\*|"
    r"(?<!\*)\*(?!\s|\*)(?:[^*\n])+?(?<!\s)\*(?!\*))"
)

_MD_HEADING_RE = re.compile(r"^(#{1,6})\s+(.*)$")
_EN_CITATION_RE = re.compile(r"^[0-9]+\.\s*[A-Za-z]")
_MULTILEVEL_HEADING_RE = re.compile(
    r"^(?:[1-9][0-9]*|[۱-۹][۰-۹]*)\.(?:[0-9]+|[۰-۹]+)(?:\.(?:[0-9]+|[۰-۹]+))*\.?\s+"
)
_PERSIAN_DIGITS = str.maketrans("۰۱۲۳۴۵۶۷۸۹", "0123456789")
_NUMBERED_LIST_RE = re.compile(r"^([0-9۰-۹]+)[.)]\s+(.*)$")
_PERSIAN_CHAR_RE = re.compile(r"[\u0600-\u06FF\uFB50-\uFDFF\uFE70-\uFEFF]")
_BULLET_MATH_RE = re.compile(r"^[-•*]\s*(\\\[[\s\S]+?\\\]|\$\$[\s\S]+?\$\$)\s*$")
_NUM_MATH_RE = re.compile(r"^([0-9۰-۹]+)\.\s*(\\\[[\s\S]+?\\\]|\$\$[\s\S]+?\$\$)(.*)$")
_PSEUDO_IF_RE = re.compile(r"^if\b.*\bthen\b", re.IGNORECASE)
_PSEUDO_END_RE = re.compile(r"^(?:end|endif|end\s+if)\s*;?$", re.IGNORECASE)
_PSEUDO_CONT_RE = re.compile(
    r"^(?:else(?:\s+if\b.*)?|elif\b.*|elseif\b.*|return\b.*|print\b.*|"
    r"for\b.*|while\b.*|do\b.*|end|endif|end\s+if|[A-Za-z_][A-Za-z0-9_]*\s*(?::=|=|\+=|-=|\*=|/=|\())",
    re.IGNORECASE,
)
_FORMULA_SPAN_RE = re.compile(
    r"\\\[[\s\S]+?\\\]|"
    r"\$\$[\s\S]+?\$\$|"
    r"\\\([\s\S]+?\\\)|"
    r"(?<!\$)\$(?!\$)[^\$]+?(?<!\$)\$(?!\$)"
)
_MD_SEP_CELL_RE = re.compile(r"^:?-+:?$")
_HR_LINE_RE = re.compile(r"^(?:-{3,}|\*{3,}|_{3,})$")
_DBL_PAREN_MATH_RE = re.compile(r"\\\\\(([\s\S]+?)\\\\\)")
_DBL_BRACKET_MATH_RE = re.compile(r"\\\\\[([\s\S]+?)\\\\\]")

# FIX-C: عرض فقط عدد معتبر (بدون 2.4.5)
_FIG_REF_RE = re.compile(
    r"\[\[fig:([A-Za-z0-9_\-]+)"
    r"(?:\s*\|\s*width\s*=\s*(\d+(?:\.\d+)?))?"
    r"\s*\]\]"
)
_MD_IMAGE_RE = re.compile(r"!\[(?P<alt>[^\]\n]*)\]\((?P<image><[^>\n]+>|[^\s()]+)\)")
_DOC_IMAGE_RE = re.compile(_FIG_REF_RE.pattern + "|" + _MD_IMAGE_RE.pattern)
_EMBEDDED_IMAGE_RE = re.compile(r"data:image/(?:png|jpeg|gif|webp);base64,([A-Za-z0-9+/=]+)", re.I)
_MAX_MARKDOWN_IMAGE_BYTES = 16_000_000

_MATH_FENCE_TAGS = frozenset({"math", "latex", "equation", "tex"})
_CIRCUIT_FENCE_TAGS = CIRCUIT_FENCE_TAGS or frozenset({
    "circuit", "circuitikz", "spice", "spice-sim", "netlist", "cir", "schemdraw",
    "logic", "gates", "digital", "logic-sim",
    "ladder", "industrial", "nema", "ladder-sim",
    "phasor",
    "wiring", "harness",
    "svg", "pid", "physical", "pcb",
    "tikz-latex", "xelatex", "latex-tikz",
    "composite", "blockdiag", "blockdiagram", "block", "sequential", "control",
})
_PLOT_FENCE_TAGS = PLOT_FENCE_TAGS or frozenset({
    "plot2d", "plot", "pgfplots", "axis",
    "plot-polar", "polar",
    "plot-multi", "multi", "multipanel",
    "plot-oblique", "oblique",
    "plot3d", "3d", "surface", "diagram3d",
    "plot3d-implicit", "implicit3d", "quadric",
    "mermaid", "flowchart", "graph",
    "fsm", "state", "mealy", "moore",
    "dot", "graphviz",
    "python-plot", "matplotlib", "python", "py",
    "tikz",
})
_PYTHON_FENCE_TAGS = frozenset({"python", "py", "matplotlib", "python-plot"})
_PLAIN_CODE_FENCE_TAGS = frozenset({"text", "plaintext", "plain", "code", "markdown", "md"})

_INVALID_FILENAME_RE = re.compile(r'[<>:"/\\|?*\x00-\x1f]')
_WINDOWS_RESERVED_NAMES = frozenset({
    "CON", "PRN", "AUX", "NUL",
    *(f"COM{i}" for i in range(1, 10)),
    *(f"LPT{i}" for i in range(1, 10)),
})


# ---------------------------------------------------------------------------
# OOXML Schema-Ordered Manipulation Utilities
# ---------------------------------------------------------------------------

def _local_name(tag: str) -> str:
    return tag.rsplit("}", 1)[1] if "}" in tag else tag


def upsert_ooxml_child(parent, new_element, schema_order: Tuple[str, ...]):
    """Replace existing child of same tag and insert at strict ECMA-376 position."""
    order_map = _ORDER_INDEX_CACHE.get(schema_order)
    if order_map is None:
        order_map = {name: idx for idx, name in enumerate(schema_order)}
        _ORDER_INDEX_CACHE[schema_order] = order_map

    target_tag = new_element.tag
    for existing in list(parent):
        if existing.tag == target_tag:
            parent.remove(existing)

    new_rank = order_map.get(_local_name(target_tag), len(schema_order))
    insert_idx = len(parent)
    for idx, child in enumerate(parent):
        child_rank = order_map.get(_local_name(child.tag), len(schema_order))
        if child_rank > new_rank:
            insert_idx = idx
            break

    parent.insert(insert_idx, new_element)
    return new_element


def remove_ooxml_child(parent, qualified_tag: str) -> None:
    for existing in list(parent):
        if existing.tag == qualified_tag:
            parent.remove(existing)


def set_paragraph_rtl(p, align=WD_ALIGN_PARAGRAPH.RIGHT):
    p.alignment = align
    pPr = p._p.get_or_add_pPr()
    bidi = OxmlElement("w:bidi")
    bidi.set(qn("w:val"), "1")
    upsert_ooxml_child(pPr, bidi, CT_PPR_ORDER)


def set_paragraph_ltr(p, align=WD_ALIGN_PARAGRAPH.LEFT):
    p.alignment = align
    pPr = p._p.get_or_add_pPr()
    bidi = OxmlElement("w:bidi")
    bidi.set(qn("w:val"), "0")
    upsert_ooxml_child(pPr, bidi, CT_PPR_ORDER)


def set_paragraph_shading(p, fill_hex: str):
    pPr = p._p.get_or_add_pPr()
    shd = OxmlElement("w:shd")
    shd.set(qn("w:val"), "clear")
    shd.set(qn("w:color"), "auto")
    shd.set(qn("w:fill"), fill_hex.lstrip("#").upper())
    upsert_ooxml_child(pPr, shd, CT_PPR_ORDER)


def set_paragraph_border(p, edge: str = "right", color_hex: str = "2563EB", sz: int = 18):
    pPr = p._p.get_or_add_pPr()
    pBdr = OxmlElement("w:pBdr")
    b = OxmlElement(f"w:{edge}")
    b.set(qn("w:val"), "single")
    b.set(qn("w:sz"), str(int(sz)))
    b.set(qn("w:space"), "6")
    b.set(qn("w:color"), color_hex.lstrip("#").upper())
    pBdr.append(b)
    upsert_ooxml_child(pPr, pBdr, CT_PPR_ORDER)


def set_cell_margins(cell, top: int = 100, bottom: int = 100, left: int = 140, right: int = 140):
    tcPr = cell._tc.get_or_add_tcPr()
    tcMar = OxmlElement("w:tcMar")
    for side, val in (("top", top), ("left", left), ("bottom", bottom), ("right", right)):
        node = OxmlElement(f"w:{side}")
        node.set(qn("w:w"), str(int(val)))
        node.set(qn("w:type"), "dxa")
        tcMar.append(node)
    upsert_ooxml_child(tcPr, tcMar, CT_TCPR_ORDER)


def set_cell_shading(cell, fill_hex: str):
    tcPr = cell._tc.get_or_add_tcPr()
    shd = OxmlElement("w:shd")
    shd.set(qn("w:val"), "clear")
    shd.set(qn("w:color"), "auto")
    shd.set(qn("w:fill"), fill_hex.lstrip("#").upper())
    upsert_ooxml_child(tcPr, shd, CT_TCPR_ORDER)


def set_cell_borders(cell, color_hex: str = "CBD5E1", sz: int = 6, val: str = "single"):
    tcPr = cell._tc.get_or_add_tcPr()
    tcBorders = OxmlElement("w:tcBorders")
    clean_hex = color_hex.lstrip("#").upper()
    for edge in ("top", "left", "bottom", "right"):
        b = OxmlElement(f"w:{edge}")
        b.set(qn("w:val"), val)
        b.set(qn("w:sz"), str(int(sz)))
        b.set(qn("w:space"), "0")
        b.set(qn("w:color"), clean_hex)
        tcBorders.append(b)
    upsert_ooxml_child(tcPr, tcBorders, CT_TCPR_ORDER)


def add_styled_run(
    p,
    text: str,
    bold: bool = False,
    italic: bool = False,
    size_pt: float = 12.0,
    color_rgb: Optional[Tuple[int, int, int]] = None,
    font_fa: str = "B Nazanin",
    font_en: str = "Calibri",
    is_rtl: bool = True,
):
    """ECMA-376 compliant run insertion with single <w:rFonts> + Complex-Script props."""
    if not text:
        return None

    run = p.add_run(text)
    rPr = run._r.get_or_add_rPr()

    rFonts = OxmlElement("w:rFonts")
    rFonts.set(qn("w:ascii"), font_en)
    rFonts.set(qn("w:hAnsi"), font_en)
    rFonts.set(qn("w:cs"), font_fa)
    rFonts.set(qn("w:eastAsia"), font_en)
    upsert_ooxml_child(rPr, rFonts, CT_RPR_ORDER)

    if bold:
        upsert_ooxml_child(rPr, OxmlElement("w:b"), CT_RPR_ORDER)
        upsert_ooxml_child(rPr, OxmlElement("w:bCs"), CT_RPR_ORDER)
    else:
        remove_ooxml_child(rPr, qn("w:b"))
        remove_ooxml_child(rPr, qn("w:bCs"))

    if italic:
        upsert_ooxml_child(rPr, OxmlElement("w:i"), CT_RPR_ORDER)
        upsert_ooxml_child(rPr, OxmlElement("w:iCs"), CT_RPR_ORDER)
    else:
        remove_ooxml_child(rPr, qn("w:i"))
        remove_ooxml_child(rPr, qn("w:iCs"))

    if color_rgb is not None:
        r_c, g_c, b_c = (max(0, min(255, int(c))) for c in color_rgb)
        color_el = OxmlElement("w:color")
        color_el.set(qn("w:val"), f"{r_c:02X}{g_c:02X}{b_c:02X}")
        upsert_ooxml_child(rPr, color_el, CT_RPR_ORDER)

    half_pts = str(max(2, int(round(float(size_pt) * 2))))
    sz_el = OxmlElement("w:sz")
    sz_el.set(qn("w:val"), half_pts)
    upsert_ooxml_child(rPr, sz_el, CT_RPR_ORDER)

    sz_cs_el = OxmlElement("w:szCs")
    sz_cs_el.set(qn("w:val"), half_pts)
    upsert_ooxml_child(rPr, sz_cs_el, CT_RPR_ORDER)

    rtl_el = OxmlElement("w:rtl")
    if not is_rtl:
        rtl_el.set(qn("w:val"), "0")
    upsert_ooxml_child(rPr, rtl_el, CT_RPR_ORDER)

    for t_el in run._r.findall(qn("w:t")):
        t_el.set("{http://www.w3.org/XML/1998/namespace}space", "preserve")

    return run


# ---------------------------------------------------------------------------
# Unicode Bidirectional Run Splitter & Escape-Aware Markdown Table Scanner
# ---------------------------------------------------------------------------

def _split_bidi_runs(text: str, default_rtl: bool = True) -> List[Tuple[str, bool]]:
    if not text:
        return []
    n = len(text)
    strong_dirs: List[Optional[bool]] = [None] * n
    for idx, ch in enumerate(text):
        bc = unicodedata.bidirectional(ch)
        if bc in ("R", "AL", "RLE", "RLO", "RLI"):
            strong_dirs[idx] = True
        elif bc in ("L", "LRE", "LRO", "LRI"):
            strong_dirs[idx] = False

    has_rtl = any(d is True for d in strong_dirs)
    has_ltr = any(d is False for d in strong_dirs)
    if not has_rtl and not has_ltr:
        return [(text, default_rtl)]
    if has_rtl and not has_ltr:
        return [(text, True)]
    if has_ltr and not has_rtl:
        return [(text, False)]

    prev_strong: List[Optional[bool]] = [None] * n
    next_strong: List[Optional[bool]] = [None] * n
    last_d: Optional[bool] = None
    for idx in range(n):
        if strong_dirs[idx] is not None:
            last_d = strong_dirs[idx]
        prev_strong[idx] = last_d
    last_d = None
    for idx in range(n - 1, -1, -1):
        if strong_dirs[idx] is not None:
            last_d = strong_dirs[idx]
        next_strong[idx] = last_d

    resolved: List[bool] = [default_rtl] * n
    for idx, ch in enumerate(text):
        sd = strong_dirs[idx]
        if sd is not None:
            resolved[idx] = sd
            continue
        bc = unicodedata.bidirectional(ch)
        p_dir, n_dir = prev_strong[idx], next_strong[idx]
        if p_dir is not None and p_dir == n_dir:
            resolved[idx] = p_dir
        elif bc == "EN":
            resolved[idx] = False if (p_dir is False or n_dir is False) else default_rtl
        elif bc == "AN":
            resolved[idx] = True
        else:
            resolved[idx] = default_rtl

    runs: List[Tuple[str, bool]] = []
    start = 0
    cur_dir = resolved[0]
    for idx in range(1, n):
        if resolved[idx] != cur_dir:
            runs.append((text[start:idx], cur_dir))
            start = idx
            cur_dir = resolved[idx]
    runs.append((text[start:], cur_dir))
    return runs


def _count_preceding_backslashes(s: str, index: int) -> int:
    count = 0
    pos = index - 1
    while pos >= 0 and s[pos] == "\\":
        count += 1
        pos -= 1
    return count


def parse_markdown_table_row(line: str) -> List[str]:
    """Escape-, math-, code- و **figure-span**-aware Markdown table row parser.

    FIX-A: پایپِ داخل `[[fig:id|width=2.4]]` دیگر جداکنندهٔ سلول نیست.
    """
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and (_count_preceding_backslashes(s, len(s) - 1) % 2 == 0):
        s = s[:-1]

    cells: List[str] = []
    buf: List[str] = []
    i, n = 0, len(s)
    in_code, code_ticks = False, 0
    in_dollar = 0
    in_paren_math = False
    in_bracket_math = False
    fig_depth = 0                      # FIX-A

    while i < n:
        ch = s[i]

        if in_code:
            if ch == "`":
                run_end = i
                while run_end < n and s[run_end] == "`":
                    run_end += 1
                buf.append(s[i:run_end])
                if (run_end - i) == code_ticks:
                    in_code, code_ticks = False, 0
                i = run_end
                continue
            buf.append(ch)
            i += 1
            continue

        # FIX-A: محافظت از اسپن [[fig: ... ]] (پایپ داخلی امن است)
        if fig_depth == 0 and ch == "[" and i + 1 < n and s[i + 1] == "[":
            buf.append("[[")
            fig_depth = 1
            i += 2
            continue
        if fig_depth > 0:
            if ch == "]" and i + 1 < n and s[i + 1] == "]":
                buf.append("]]")
                fig_depth = 0
                i += 2
                continue
            buf.append(ch)
            i += 1
            continue

        if ch == "\\" and i + 1 < n:
            nxt = s[i + 1]
            in_any_math = (in_dollar > 0) or in_paren_math or in_bracket_math
            if not in_any_math and nxt == "(":
                in_paren_math = True
                buf.append("\\(")
                i += 2
                continue
            if in_paren_math and nxt == ")":
                in_paren_math = False
                buf.append("\\)")
                i += 2
                continue
            if not in_any_math and nxt == "[":
                in_bracket_math = True
                buf.append("\\[")
                i += 2
                continue
            if in_bracket_math and nxt == "]":
                in_bracket_math = False
                buf.append("\\]")
                i += 2
                continue
            if nxt == "|":
                buf.append("\\|" if in_any_math else "|")
                i += 2
                continue
            buf.append(ch)
            buf.append(nxt)
            i += 2
            continue

        if ch == "`" and in_dollar == 0 and not in_paren_math and not in_bracket_math:
            run_end = i
            while run_end < n and s[run_end] == "`":
                run_end += 1
            in_code, code_ticks = True, run_end - i
            buf.append(s[i:run_end])
            i = run_end
            continue

        if ch == "$" and not in_paren_math and not in_bracket_math:
            if i + 1 < n and s[i + 1] == "$":
                in_dollar = 2 if in_dollar == 0 else (0 if in_dollar == 2 else in_dollar)
                buf.append("$$")
                i += 2
                continue
            in_dollar = 1 if in_dollar == 0 else (0 if in_dollar == 1 else in_dollar)
            buf.append("$")
            i += 1
            continue

        if ch == "|" and in_dollar == 0 and not in_paren_math and not in_bracket_math:
            cells.append("".join(buf).strip())
            buf = []
            i += 1
            continue

        buf.append(ch)
        i += 1

    cells.append("".join(buf).strip())
    return cells


def is_markdown_separator_row(cells: Sequence[str]) -> bool:
    return bool(cells) and all(bool(_MD_SEP_CELL_RE.match(c.strip())) for c in cells)


def _is_markdown_table_line(stripped: str) -> bool:
    return (
        len(stripped) >= 3
        and stripped.startswith("|")
        and stripped.endswith("|")
        and (_count_preceding_backslashes(stripped, len(stripped) - 1) % 2 == 0)
    )


def _iter_code_spans(text: str):
    """FIX-B: تولید (is_code, payload) با پشتیبانی از ۱ تا ۳ بک‌تیک."""
    pos = 0
    for m in _CODE_SPAN_RE.finditer(text):
        if m.start() > pos:
            yield False, text[pos:m.start()]
        yield True, m.group(2)
        pos = m.end()
    if pos < len(text):
        yield False, text[pos:]


# ---------------------------------------------------------------------------
# Specialized Concatenated Lab Table Parser
# ---------------------------------------------------------------------------

class LabTableParser:
    ROW_TITLES: Tuple[str, ...] = (
        "دامنه پیک ورودی",
        "دامنه پیک خروجی",
        "ولتاژ متوسط DC خروجی",
        "ولتاژ موثر خروجی",
        "ولتاژ معکوس اوج",
        "فرکانس ریپل خروجی",
    )

    @staticmethod
    def parse_concatenated_lab_table(line: str) -> List[List[str]]:
        if not line or not ("پارامتر مداری" in line and "مقدار با دیود" in line):
            return []
        found = [(line.find(t), t) for t in LabTableParser.ROW_TITLES if line.find(t) != -1]
        if not found:
            return []
        found.sort(key=lambda item: item[0])

        header_chunk = line[: found[0][0]]
        col4_match = re.search(r"(مقدار با دیود واقعی.*)", header_chunk)
        col4_title = col4_match.group(1).strip() if col4_match else "مقدار با دیود واقعی"
        col2_title = "رابطه ریاضی" if "رابطه ریاضی" in header_chunk else "رابطه تئوری"

        rows: List[List[str]] = [["پارامتر مداری", col2_title, "مقدار با دیود ایده‌آل", col4_title]]
        for idx, (start_pos, title) in enumerate(found):
            end_pos = found[idx + 1][0] if idx + 1 < len(found) else len(line)
            chunk = line[start_pos:end_pos].strip()
            if not chunk:
                continue
            formulas = list(_FORMULA_SPAN_RE.finditer(chunk))
            if len(formulas) >= 4:
                rows.append([
                    chunk[: formulas[0].end()].strip(),
                    chunk[formulas[0].end(): formulas[1].end()].strip(),
                    chunk[formulas[1].end(): formulas[2].end()].strip(),
                    chunk[formulas[2].end():].strip(),
                ])
            elif len(formulas) == 3:
                rows.append([
                    chunk[: formulas[0].start()].strip(),
                    chunk[formulas[0].start(): formulas[1].start()].strip(),
                    chunk[formulas[1].start(): formulas[2].start()].strip(),
                    chunk[formulas[2].start():].strip(),
                ])
            elif len(formulas) == 2:
                pre_f0 = (chunk[len(title): formulas[0].start()].strip()
                          if formulas[0].start() >= len(title) else "")
                if pre_f0:
                    rows.append([
                        title, pre_f0,
                        chunk[formulas[0].start(): formulas[1].start()].strip(),
                        chunk[formulas[1].start():].strip(),
                    ])
                else:
                    rows.append([
                        chunk[: formulas[0].start()].strip() or title,
                        chunk[formulas[0].start(): formulas[1].start()].strip(),
                        chunk[formulas[1].start():].strip(),
                        "",
                    ])
            elif len(formulas) == 1:
                rows.append([
                    chunk[: formulas[0].start()].strip() or title,
                    chunk[formulas[0].start():].strip(), "", "",
                ])
            else:
                rest = chunk[len(title):].strip()
                parts = [p.strip() for p in re.split(r"\s{2,}", rest) if p.strip()] if rest else []
                while len(parts) < 3:
                    parts.append("")
                rows.append([title, parts[0], parts[1], " ".join(parts[2:]).strip()])

        return rows if len(rows) > 1 else []


# ---------------------------------------------------------------------------
# Two-Stage Line-Tracked Structural Block Lexer
# ---------------------------------------------------------------------------

def _normalize_escaped_math_delimiters(text: str) -> str:
    if not text or r"\\" not in text:
        return text
    text = _DBL_BRACKET_MATH_RE.sub(lambda m: r"\[" + m.group(1) + r"\]", text)
    text = _DBL_PAREN_MATH_RE.sub(lambda m: r"\(" + m.group(1) + r"\)", text)
    return text


@dataclass
class ParsedBlock:
    kind: str
    tag: str
    body: str
    info: str = ""
    line_start: int = 1
    line_end: int = 1
    fig_id: str = ""
    width_in: Optional[float] = None
    caption: str = ""
    defer: bool = False


def _safe_width(raw: Optional[str], default: Optional[float] = None) -> Optional[float]:
    """FIX-C: تبدیل ایمن رشتهٔ عرض به float با clamp."""
    if raw is None or raw == "":
        return default
    try:
        val = float(raw)
    except (TypeError, ValueError):
        return default
    if val != val or val in (float("inf"), float("-inf")):
        return default
    return max(0.6, min(6.5, val))


def _parse_fence_metadata(info_str: str) -> Tuple[str, str, Optional[float], str, bool]:
    raw = (info_str or "").strip()
    if not raw:
        return "", "", None, "", False
    parts = raw.split(None, 1)
    tag = parts[0].lower()
    rest = parts[1] if len(parts) > 1 else ""

    fig_id = ""
    m_id = re.search(r"(?:^|\s)(?:id|fig)\s*=\s*([A-Za-z0-9_\-]+)", rest, re.I)
    if m_id:
        fig_id = m_id.group(1).strip()
    else:
        m_hash = re.search(r"(?:^|\s)#([A-Za-z0-9_\-]+)", rest)
        if m_hash:
            fig_id = m_hash.group(1).strip()

    width_in: Optional[float] = None
    m_w = re.search(r"(?:^|\s)width\s*=\s*(\d+(?:\.\d+)?)", rest, re.I)
    if m_w:
        width_in = _safe_width(m_w.group(1))

    caption = ""
    m_cap = re.search(r'caption\s*=\s*"([^"]*)"', rest, re.I)
    if m_cap:
        caption = m_cap.group(1).strip()

    defer = bool(re.search(r"(?:^|\s)(?:defer|hidden)(?:\s|$)", rest, re.I))
    return tag, fig_id, width_in, caption, defer


def _parse_fenced_blocks(raw_text: str) -> List[Tuple[str, str, str, str, int, int]]:
    normalized = (raw_text or "").replace("\r\n", "\n").replace("\r", "\n")
    lines = normalized.split("\n")
    segments: List[Tuple[str, str, str, str, int, int]] = []

    text_buf: List[str] = []
    text_start = 1
    i, n = 0, len(lines)

    while i < n:
        line = lines[i]
        m = _FENCE_OPEN_RE.match(line)
        if m:
            fence_str = m.group(1)
            info_str = m.group(2).strip()
            fence_char, fence_len = fence_str[0], len(fence_str)

            if fence_char == "`" and "`" in info_str:
                if not text_buf:
                    text_start = i + 1
                text_buf.append(line)
                i += 1
                continue

            if text_buf:
                segments.append(("text", "", "\n".join(text_buf), "", text_start, i))
                text_buf = []

            fence_start = i + 1
            tag = info_str.split()[0].lower() if info_str else ""
            close_re = re.compile(rf"^ {{0,3}}{re.escape(fence_char)}{{{fence_len},}}\s*$")
            code_lines: List[str] = []
            i += 1
            fence_end = n
            while i < n:
                if close_re.match(lines[i]):
                    fence_end = i + 1
                    i += 1
                    break
                code_lines.append(lines[i])
                i += 1

            segments.append(("fenced", tag, "\n".join(code_lines), info_str, fence_start, fence_end))
            continue

        if not text_buf:
            text_start = i + 1
        text_buf.append(line)
        i += 1

    if text_buf:
        segments.append(("text", "", "\n".join(text_buf), "", text_start, n))
    return segments


def _extract_env_block(lines: List[str], start_idx: int, env_name: str, star: str) -> Optional[Tuple[str, int]]:
    full_env = f"{env_name}{star}"
    begin_token = f"\\begin{{{full_env}}}"
    end_token = f"\\end{{{full_env}}}"
    depth = 0
    collected: List[str] = []
    idx, n = start_idx, len(lines)
    while idx < n:
        line = lines[idx]
        collected.append(line)
        depth += line.count(begin_token)
        depth -= line.count(end_token)
        idx += 1
        if depth <= 0:
            return "\n".join(collected), idx
    return None


def _diagram_fence_tag(tag: str, body: str) -> str:
    """Recognize strongly marked diagram formats in untyped or mislabeled fences."""
    if tag in _MATH_FENCE_TAGS | _CIRCUIT_FENCE_TAGS | _PLOT_FENCE_TAGS | _PLAIN_CODE_FENCE_TAGS:
        return tag
    lines = (line.strip() for line in body.splitlines())
    first = next((line for line in lines if line and not line.startswith("%")), "")
    if _MERMAID_HEADER_RE.fullmatch(first):
        return "mermaid"
    env = _TIKZ_BEGIN_RE.match(first)
    if env:
        return {"circuitikz": "circuitikz", "tikzpicture": "tikz", "axis": "axis"}[env.group("env")]
    return tag


def _extract_mermaid_block(lines: List[str], start_idx: int) -> Optional[Tuple[str, int]]:
    """Keep the graph's statements together and leave surrounding prose to Markdown."""
    end = start_idx + 1
    for i in range(end, len(lines)):
        line = lines[i].strip()
        if not line or line.startswith("%%"):
            continue
        if not (_MERMAID_EDGE_LINE_RE.match(line) or _MERMAID_NODE_LINE_RE.fullmatch(line)):
            break
        end = i + 1
    if end > start_idx + 1:
        return "\n".join(lines[start_idx:end]), end
    return None


def _split_non_fenced_blocks(text: str, base_line: int = 1) -> List[ParsedBlock]:
    lines = text.split("\n")
    blocks: List[ParsedBlock] = []
    text_buf: List[str] = []
    buf_start = base_line

    def flush_text(end_line: int):
        nonlocal buf_start
        if text_buf:
            blocks.append(ParsedBlock("text", "", "\n".join(text_buf),
                                      line_start=buf_start, line_end=max(buf_start, end_line)))
            text_buf.clear()
        buf_start = end_line + 1

    i, n = 0, len(lines)
    while i < n:
        line = lines[i]
        stripped = line.strip()
        cur_ln = base_line + i

        if _MERMAID_HEADER_RE.fullmatch(stripped):
            extracted = _extract_mermaid_block(lines, i)
            if extracted is not None:
                body, next_i = extracted
                flush_text(cur_ln - 1)
                blocks.append(ParsedBlock("fenced", "mermaid", body,
                                          line_start=cur_ln, line_end=base_line + next_i - 1))
                buf_start = base_line + next_i
                i = next_i
                continue

        if _is_markdown_table_line(stripped):
            if not text_buf:
                buf_start = cur_ln
            text_buf.append(line)
            i += 1
            continue

        m_tikz = _TIKZ_BEGIN_RE.search(stripped)
        if m_tikz and stripped.startswith("\\begin{"):
            extracted = _extract_env_block(lines, i, m_tikz.group("env"), m_tikz.group("star"))
            if extracted is not None:
                body, next_i = extracted
                flush_text(cur_ln - 1)
                blocks.append(ParsedBlock("tikz", m_tikz.group("env").lower(), body,
                                          line_start=cur_ln, line_end=base_line + next_i - 1))
                buf_start = base_line + next_i
                i = next_i
                continue

        m_math_env = _MATH_ENV_BEGIN_RE.search(stripped)
        if m_math_env and stripped.startswith("\\begin{"):
            extracted = _extract_env_block(lines, i, m_math_env.group("env"), m_math_env.group("star"))
            if extracted is not None:
                body, next_i = extracted
                flush_text(cur_ln - 1)
                blocks.append(ParsedBlock("math_block", m_math_env.group("env").lower(), body,
                                          line_start=cur_ln, line_end=base_line + next_i - 1))
                buf_start = base_line + next_i
                i = next_i
                continue

        if stripped.startswith("$$"):
            if len(stripped) > 4 and stripped.endswith("$$") and ("$$" not in stripped[2:-2]):
                flush_text(cur_ln - 1)
                blocks.append(ParsedBlock("math_block", "display", stripped,
                                          line_start=cur_ln, line_end=cur_ln))
                buf_start = cur_ln + 1
                i += 1
                continue
            if stripped == "$$" or (len(stripped) > 2 and "$$" not in stripped[2:]):
                close_idx = next((j for j in range(i + 1, n) if "$$" in lines[j]), -1)
                if close_idx != -1:
                    flush_text(cur_ln - 1)
                    closing_line = lines[close_idx]
                    pos = closing_line.find("$$")
                    math_lines = lines[i:close_idx] + [closing_line[: pos + 2]]
                    blocks.append(ParsedBlock("math_block", "display", "\n".join(math_lines),
                                              line_start=cur_ln, line_end=base_line + close_idx))
                    trailing = closing_line[pos + 2:].strip()
                    buf_start = base_line + close_idx
                    if trailing:
                        text_buf.append(trailing)
                    i = close_idx + 1
                    continue

        if stripped.startswith(r"\["):
            if len(stripped) > 4 and stripped.endswith(r"\]") and (r"\]" not in stripped[2:-2]):
                flush_text(cur_ln - 1)
                blocks.append(ParsedBlock("math_block", "display", stripped,
                                          line_start=cur_ln, line_end=cur_ln))
                buf_start = cur_ln + 1
                i += 1
                continue
            if r"\]" not in stripped[2:]:
                close_idx = next((j for j in range(i + 1, n) if r"\]" in lines[j]), -1)
                if close_idx != -1:
                    flush_text(cur_ln - 1)
                    closing_line = lines[close_idx]
                    pos = closing_line.find(r"\]")
                    math_lines = lines[i:close_idx] + [closing_line[: pos + 2]]
                    blocks.append(ParsedBlock("math_block", "display", "\n".join(math_lines),
                                              line_start=cur_ln, line_end=base_line + close_idx))
                    trailing = closing_line[pos + 2:].strip()
                    buf_start = base_line + close_idx
                    if trailing:
                        text_buf.append(trailing)
                    i = close_idx + 1
                    continue

        if not text_buf:
            buf_start = cur_ln
        text_buf.append(line)
        i += 1

    flush_text(base_line + n - 1)
    return blocks


def parse_document_blocks(raw_text: str) -> List[ParsedBlock]:
    result: List[ParsedBlock] = []
    for kind, _tag, body, info, l_start, l_end in _parse_fenced_blocks(raw_text):
        if kind == "fenced":
            tag, fig_id, width_in, caption, defer = _parse_fence_metadata(info)
            tag = _diagram_fence_tag(tag, body)
            result.append(ParsedBlock("fenced", tag, body, info, l_start, l_end,
                                      fig_id, width_in, caption, defer))
        else:
            cleaned_body = _normalize_escaped_math_delimiters(body)
            result.extend(_split_non_fenced_blocks(cleaned_body, base_line=l_start))
    return result


# ---------------------------------------------------------------------------
# Helpers: ASCII Schematics & Image Validation
# ---------------------------------------------------------------------------

def _is_ascii_schematic_line(line: str) -> bool:
    s = line.strip()
    if not s or _PERSIAN_CHAR_RE.search(s) or s.startswith("#") or _is_markdown_table_line(s):
        return False
    drawing_chars = set("+-|/\\><^~=_oO[]()")
    drawing_count = sum(1 for c in s if c in drawing_chars)
    has_connector = any(tok in s for tok in ("--", "|-", "-|", "+-", "-+", "|>", "<|", "/\\", "\\/", "|"))
    return has_connector and (drawing_count / max(len(s.replace(" ", "")), 1) >= 0.30)


def _is_standalone_preset_line(stripped: str, phrase: str) -> bool:
    cleaned = re.sub(r"^(?:[-•*]|\d+\.|[۰-۹]+\.|شکل\s*[0-9۰-۹]+\s*:?)\s*", "", stripped).rstrip(":： ").strip()
    if cleaned == phrase:
        return True
    if cleaned.startswith(phrase) and not stripped.endswith((".", "؟", "!", "؛")):
        remainder = cleaned[len(phrase):].strip()
        if len(remainder) <= 25 and not any(v in remainder for v in ("است", "می‌شود", "می‌کنیم", "شد", "بود", "دارد")):
            return True
    return False


def _validate_and_measure_image(png_bytes: Any) -> Tuple[bytes, Optional[Tuple[int, int]]]:
    if not isinstance(png_bytes, (bytes, bytearray)):
        raise ValueError(f"Expected image bytes, got {type(png_bytes).__name__}.")
    raw = bytes(png_bytes)
    if len(raw) < 8 or not any(raw.startswith(sig) for sig in _IMAGE_SIGNATURES):
        raise ValueError("Invalid or empty binary image payload.")
    if raw.startswith(b"\x89PNG\r\n\x1a\n") and len(raw) >= 24 and raw[12:16] == b"IHDR":
        w, h = struct.unpack(">II", raw[16:24])
        if w > 0 and h > 0:
            return raw, (w, h)
    try:
        from PIL import Image
        with Image.open(io.BytesIO(raw)) as img:
            w, h = img.size
            if w > 0 and h > 0:
                return raw, (w, h)
    except Exception:
        pass
    return raw, None


def _read_markdown_image(destination: str, folder: Path) -> bytes:
    from PIL import Image

    dest = destination[1:-1] if destination.startswith("<") else destination
    embedded = _EMBEDDED_IMAGE_RE.fullmatch(dest)
    if embedded:
        if len(embedded[1]) > 4 * ((_MAX_MARKDOWN_IMAGE_BYTES + 2) // 3):
            raise ValueError("حجم تصویر Markdown بیش از حد مجاز است.")
        data = base64.b64decode(embedded[1], validate=True)
    else:
        path = Path(dest)
        if path.is_absolute() or ":" in dest or dest.startswith("\\"):
            raise ValueError("مسیر تصویر باید نسبت به پوشهٔ سند باشد یا دادهٔ تصویر داخل Markdown قرار بگیرد.")
        path = (folder / path).resolve()
        if not path.is_relative_to(folder) or not path.is_file():
            raise ValueError("فایل تصویر در پوشهٔ مقصد سند یافت نشد.")
        with path.open("rb") as stream:
            data = stream.read(_MAX_MARKDOWN_IMAGE_BYTES + 1)
    if len(data) > _MAX_MARKDOWN_IMAGE_BYTES:
        raise ValueError("حجم تصویر Markdown بیش از حد مجاز است.")
    with Image.open(io.BytesIO(data), formats=["PNG", "JPEG", "GIF", "WEBP"]) as image:
        if image.width * image.height > 32_000_000 or max(image.size) > 16_384:
            raise ValueError("ابعاد تصویر Markdown بیش از حد مجاز است.")
        output = io.BytesIO()
        image.convert("RGBA").save(output, "PNG")
        return output.getvalue()


# ---------------------------------------------------------------------------
# Main Document Builder Orchestrator (v3.2.1)
# ---------------------------------------------------------------------------

class WordDocumentBuilder:
    def __init__(
        self,
        font_fa: str = "B Nazanin",
        math_engine: Optional[Any] = None,
        circuit_engine: Optional[Any] = None,
        diagram_engine: Optional[Any] = None,
        allow_unsafe_python: bool = False,
    ):
        self.math_engine = math_engine if math_engine is not None else (MathEngine() if MathEngine is not None else None)
        self.circuit_engine = circuit_engine if circuit_engine is not None else CircuitEngine
        self.diagram_engine = diagram_engine if diagram_engine is not None else Diagram3DEngine
        self.font_fa = font_fa or "B Nazanin"
        self.allow_unsafe_python = bool(allow_unsafe_python)
        self._fig_registry: Dict[str, Tuple[bytes, Optional[float], str, Optional[str]]] = {}

    def _setup_page_layout(self, doc: Document):
        for section in doc.sections:
            section.top_margin = Inches(0.85)
            section.bottom_margin = Inches(0.85)
            section.left_margin = Inches(0.9)
            section.right_margin = Inches(0.9)
            upsert_ooxml_child(section._sectPr, OxmlElement("w:bidi"), CT_SECTPR_ORDER)

    # ---- OMML Normalization (FIX-G) ----

    def _normalize_omml_elements(self, omml_xml: str) -> List[Any]:
        if not isinstance(omml_xml, str) or not omml_xml.strip():
            raise ValueError("MathEngine returned an empty or non-string OMML payload.")
        cleaned = _XML_DECL_RE.sub("", omml_xml).strip()
        if not cleaned:
            raise ValueError("OMML payload became empty after stripping XML declaration.")

        ns_both = f'{nsdecls("m")} {nsdecls("w")}'
        el = None
        try:
            el = parse_xml(cleaned)
        except Exception:
            try:
                el = parse_xml(f'<m:oMath {ns_both}>{cleaned}</m:oMath>')
            except Exception as exc:
                raise ValueError(f"OMML payload is not parseable XML: {exc}") from exc

        omath_tag = f"{{{M_NS}}}oMath"
        omath_para_tag = f"{{{M_NS}}}oMathPara"

        if el.tag == omath_para_tag:
            inner = [child for child in list(el) if child.tag == omath_tag]
            if not inner:
                raise ValueError("<m:oMathPara> contained no <m:oMath> child elements.")
            for child in inner:
                el.remove(child)
            return inner
        if el.tag == omath_tag:
            return [el]

        # FIX-G: هر ریشهٔ دیگری (fraction/r/…) ایمن در oMath پوشانده می‌شود
        wrapper = parse_xml(f'<m:oMath {ns_both}/>')
        wrapper.append(el)
        return [wrapper]

    @staticmethod
    def _is_paragraph_empty(p) -> bool:
        """FIX-D: تحمل None بدون AttributeError."""
        if p is None:
            return False
        pPr_tag = qn("w:pPr")
        return all(child.tag == pPr_tag for child in p._p)

    def _append_display_math_paragraph(
        self,
        container,
        latex_code: str,
        errors: list,
        line_no: int = 0,
        existing_p=None,
        in_table_cell: bool = False,
    ):
        dp = existing_p if (existing_p is not None and self._is_paragraph_empty(existing_p)) else container.add_paragraph()
        dp.alignment = WD_ALIGN_PARAGRAPH.CENTER
        dp.paragraph_format.space_before = Pt(2 if in_table_cell else 6)
        dp.paragraph_format.space_after = Pt(2 if in_table_cell else 6)

        try:
            if self.math_engine is None:
                raise RuntimeError("engine_math.MathEngine is not available.")
            omml_xml = self.math_engine.latex_to_omml(latex_code)
            omath_elements = self._normalize_omml_elements(omml_xml)
            omath_para = parse_xml(
                f'<m:oMathPara {nsdecls("m")}>'
                f'<m:oMathParaPr><m:jc m:val="center"/></m:oMathParaPr>'
                f'</m:oMathPara>'
            )
            for omath_el in omath_elements:
                omath_para.append(omath_el)
            dp._p.append(omath_para)
        except Exception as e:
            errors.append({"type": "Math (Display)", "line": line_no,
                           "source": latex_code[:80], "error": str(e)})
            add_styled_run(
                dp, latex_code, font_fa="Consolas", font_en="Consolas",
                is_rtl=False, size_pt=10.5 if in_table_cell else 11.0,
                color_rgb=(185, 28, 28),
            )
        return dp

    def _append_inline_math(self, p, latex_code: str, errors: list, line_no: int = 0,
                            bold: bool = False, size_pt: float = 12.0) -> bool:
        """FIX-F: ریاضی درون‌خطی بدون شکستن پاراگراف."""
        try:
            if self.math_engine is None:
                raise RuntimeError("engine_math.MathEngine is not available.")
            for omath_el in self._normalize_omml_elements(self.math_engine.latex_to_omml(latex_code)):
                p._p.append(omath_el)
            return True
        except Exception as e:
            errors.append({"type": "Math (Inline)", "line": line_no,
                           "source": latex_code[:60], "error": str(e)})
            add_styled_run(
                p, latex_code, bold=bold, size_pt=max(8.0, size_pt - 1.0),
                color_rgb=(185, 28, 28), font_fa="Consolas", font_en="Consolas", is_rtl=False,
            )
            return False

    def _add_bidi_styled_text(
        self, p, text: str, bold: bool = False, italic: bool = False,
        size_pt: float = 12.0, color_rgb: Optional[Tuple[int, int, int]] = None,
        default_rtl: bool = True,
    ):
        for run_text, run_is_rtl in _split_bidi_runs(text, default_rtl=default_rtl):
            add_styled_run(
                p, run_text, bold=bold, italic=italic, size_pt=size_pt,
                color_rgb=color_rgb, font_fa=self.font_fa, font_en="Calibri", is_rtl=run_is_rtl,
            )

    def _new_continuation_paragraph(self, container, align=WD_ALIGN_PARAGRAPH.RIGHT,
                                    default_rtl: bool = True, in_table_cell: bool = False):
        np = container.add_paragraph()
        if default_rtl:
            set_paragraph_rtl(np, align=align)
        else:
            set_paragraph_ltr(np, align=align)
        np.paragraph_format.space_before = Pt(2)
        np.paragraph_format.space_after = Pt(2 if in_table_cell else 4)
        if not in_table_cell:
            np.paragraph_format.line_spacing = 1.25
        return np

    def _ensure_p(self, container, current_p, align, default_rtl, in_table_cell):
        """FIX-D: نگهبان واحد برای همهٔ شاخه‌ها."""
        if current_p is None:
            return self._new_continuation_paragraph(container, align=align,
                                                    default_rtl=default_rtl,
                                                    in_table_cell=in_table_cell)
        return current_p

    def _insert_inline_picture(self, p, png_bytes: bytes, width_in: float, max_height_in: float = 3.8,
                               svg: Optional[str] = None, alt: str = ""):
        raw_bytes, dims = _validate_and_measure_image(png_bytes)
        width_in = max(0.4, float(width_in))
        run = p.add_run()
        if dims is not None and dims[0] > 0 and width_in * dims[1] / dims[0] > max_height_in:
            picture = run.add_picture(io.BytesIO(raw_bytes), height=Inches(max_height_in))
        else:
            picture = run.add_picture(io.BytesIO(raw_bytes), width=Inches(width_in))
        if svg:
            self._attach_vector_picture(p.part, picture._inline, svg)
        if alt:
            picture._inline.docPr.set("descr", alt)

    def _attach_vector_picture(self, document_part, inline, svg: str) -> None:
        blob = svg.encode("utf-8")
        name = PackURI("/word/media/sarv-" + hashlib.sha256(blob).hexdigest()[:24] + ".svg")
        package = document_part.package
        part = next((p for p in package.iter_parts() if p.partname == name), None)
        if part is None:
            part = Part(name, "image/svg+xml", blob, package)
        rel = document_part.relate_to(part, RT.IMAGE)
        blip = inline.graphic.graphicData.pic.blipFill.blip
        extensions = blip.find(qn("a:extLst"))
        if extensions is None:
            extensions = OxmlElement("a:extLst")
            blip.append(extensions)
        extension = OxmlElement("a:ext")
        extension.set("uri", _WORD_SVG_EXTENSION)
        vector = etree.SubElement(extension, f"{{{_WORD_SVG_NS}}}svgBlip", nsmap={"asvg": _WORD_SVG_NS})
        vector.set(qn("r:embed"), rel)
        extensions.append(extension)

    def _tokenize_line_safe(self, line: str):
        if self.math_engine is not None and hasattr(self.math_engine, "tokenize_line"):
            try:
                return self.math_engine.tokenize_line(line)
            except Exception:
                pass
        return list(_fallback_tokenize(line))

    def _render_inline_runs(
        self,
        container,
        p,
        text_line: str,
        errors: list,
        base_size: float = 12.0,
        base_bold: bool = False,
        base_color: Optional[Tuple[int, int, int]] = None,
        align=WD_ALIGN_PARAGRAPH.RIGHT,
        default_rtl: bool = True,
        in_table_cell: bool = False,
        cell_fig_width_in: float = 2.2,
        line_no: int = 0,
    ):
        """رندر درون‌خطی ایمن: کد-اسپن → شکل هیبریدی → بولد متقاطع → تاکید."""
        normalized_line = _normalize_escaped_math_delimiters(text_line or "")
        current_p = p
        segments = self._tokenize_line_safe(normalized_line)

        # شمارش `**` مستقل فقط بیرون از کد-اسپن و ریاضی
        bold_delim_total = 0
        for seg in segments:
            if getattr(seg, "kind", "text") not in ("display", "inline") and getattr(seg, "content", ""):
                for is_code, payload in _iter_code_spans(seg.content):
                    if not is_code:
                        bold_delim_total += len(_STANDALONE_BOLD_RE.findall(payload))
        track_cross_bold = (bold_delim_total >= 2) and (bold_delim_total % 2 == 0)
        bold_open = False

        # آیا این خط «متن روان» است؟ (برای FIX-F)
        has_plain_text = any(
            getattr(s, "kind", "text") not in ("display", "inline") and getattr(s, "content", "").strip()
            for s in segments
        )

        for seg in segments:
            kind = getattr(seg, "kind", "text")
            content = getattr(seg, "content", "")

            if kind == "display":
                # FIX-F: $$...$$ وسط جمله → درون‌خطی در همان پاراگراف
                if has_plain_text and content.startswith("$$"):
                    current_p = self._ensure_p(container, current_p, align, default_rtl, in_table_cell)
                    self._append_inline_math(current_p, content, errors, line_no=line_no,
                                             bold=base_bold or bold_open, size_pt=base_size)
                    continue
                self._append_display_math_paragraph(
                    container, content, errors, line_no=line_no,
                    existing_p=current_p, in_table_cell=in_table_cell,
                )
                current_p = None
                continue

            if kind == "inline":
                current_p = self._ensure_p(container, current_p, align, default_rtl, in_table_cell)
                self._append_inline_math(current_p, content, errors, line_no=line_no,
                                         bold=base_bold or bold_open, size_pt=base_size)
                continue

            if not content:
                continue
            current_p = self._ensure_p(container, current_p, align, default_rtl, in_table_cell)

            # ۱) کد-اسپن (FIX-B: چندبک‌تیکی)
            for is_code, payload in _iter_code_spans(content):
                if is_code:
                    current_p = self._ensure_p(container, current_p, align, default_rtl, in_table_cell)
                    add_styled_run(
                        current_p, payload, bold=base_bold or bold_open,
                        size_pt=max(8.0, base_size - 1.0),
                        color_rgb=(255, 255, 255) if base_color == (255, 255, 255) else (15, 23, 42),
                        font_fa="Consolas", font_en="Consolas", is_rtl=False,
                    )
                    continue
                if not payload:
                    continue

                # ۲) ارجاع شکل هیبریدی [[fig:id]]
                pos = 0
                plain_chunks: List[Tuple[str, Any]] = []
                for fm in _DOC_IMAGE_RE.finditer(payload):
                    if fm.start() > pos:
                        plain_chunks.append(("text", payload[pos:fm.start()]))
                    if fm["image"]:
                        plain_chunks.append(("image", (fm["image"], fm["alt"])))
                    else:
                        plain_chunks.append(("fig", (fm.group(1), fm.group(2))))
                    pos = fm.end()
                if pos < len(payload):
                    plain_chunks.append(("text", payload[pos:]))

                for c_kind, c_val in plain_chunks:
                    if c_kind == "image":
                        dest, alt = c_val
                        current_p = self._ensure_p(container, current_p, align, default_rtl, in_table_cell)
                        try:
                            data = _read_markdown_image(dest, self._image_folder)
                            self._insert_inline_picture(
                                current_p, data, width_in=cell_fig_width_in if in_table_cell else 4.8, alt=alt,
                            )
                        except (OSError, ValueError) as exc:
                            errors.append({"type": "Markdown Image", "line": line_no, "source": alt[:80],
                                           "error": str(exc)})
                            add_styled_run(current_p, alt or "[تصویر]", size_pt=base_size, font_fa=self.font_fa)
                        continue
                    if c_kind == "fig":
                        fid, w_str = c_val
                        if fid in self._fig_registry:
                            png_b, reg_w, reg_cap, reg_svg = self._fig_registry[fid]
                            eff_w = _safe_width(w_str, reg_w or (cell_fig_width_in if in_table_cell else 4.5))
                            if in_table_cell:
                                eff_w = min(eff_w or cell_fig_width_in, cell_fig_width_in)
                            # FIX-D: current_p ممکن است None باشد
                            if current_p is not None and self._is_paragraph_empty(current_p):
                                fig_p = current_p
                            else:
                                fig_p = container.add_paragraph()
                            fig_p.alignment = WD_ALIGN_PARAGRAPH.CENTER
                            fig_p.paragraph_format.space_before = Pt(3)
                            fig_p.paragraph_format.space_after = Pt(3)
                            try:
                                self._insert_inline_picture(
                                    fig_p, png_b, width_in=eff_w,
                                    max_height_in=3.4 if in_table_cell else 7.2, svg=reg_svg,
                                )
                                if reg_cap and not in_table_cell:
                                    cap_p = container.add_paragraph()
                                    set_paragraph_rtl(cap_p, align=WD_ALIGN_PARAGRAPH.CENTER)
                                    add_styled_run(cap_p, reg_cap, bold=True, size_pt=9.5,
                                                   color_rgb=(71, 85, 105), font_fa=self.font_fa)
                            except Exception as e:
                                errors.append({"type": "HybridFigure", "line": line_no,
                                               "source": f"[[fig:{fid}]]", "error": str(e)})
                            current_p = None
                        else:
                            errors.append({"type": "HybridFigure", "line": line_no,
                                           "source": f"[[fig:{fid}]]",
                                           "error": f"شکل با شناسهٔ «{fid}» تعریف نشده است."})
                            current_p = self._ensure_p(container, current_p, align, default_rtl, in_table_cell)
                            add_styled_run(current_p, f"[شکل یافت نشد: {fid}]", size_pt=10.0,
                                           color_rgb=(185, 28, 28), font_fa=self.font_fa)
                        continue

                    current_p = self._ensure_p(container, current_p, align, default_rtl, in_table_cell)

                    # ۳) بولد متقاطع (حفظ ***)
                    parts = _STANDALONE_BOLD_RE.split(c_val) if track_cross_bold else [c_val]
                    for p_idx, part in enumerate(parts):
                        if track_cross_bold and p_idx > 0:
                            bold_open = not bold_open
                        if not part:
                            continue
                        eff_bold = base_bold or bold_open
                        for tok in _INLINE_EMPH_RE.split(part):
                            if not tok:
                                continue
                            if tok.startswith("***") and tok.endswith("***") and len(tok) > 6:
                                self._add_bidi_styled_text(current_p, tok[3:-3], bold=True, italic=True,
                                                           size_pt=base_size, color_rgb=base_color, default_rtl=default_rtl)
                            elif tok.startswith("**") and tok.endswith("**") and len(tok) > 4:
                                self._add_bidi_styled_text(current_p, tok[2:-2], bold=True, italic=False,
                                                           size_pt=base_size, color_rgb=base_color, default_rtl=default_rtl)
                            elif tok.startswith("*") and tok.endswith("*") and len(tok) > 2:
                                self._add_bidi_styled_text(current_p, tok[1:-1], bold=eff_bold, italic=True,
                                                           size_pt=base_size, color_rgb=base_color, default_rtl=default_rtl)
                            else:
                                self._add_bidi_styled_text(current_p, tok, bold=eff_bold, italic=False,
                                                           size_pt=base_size, color_rgb=base_color, default_rtl=default_rtl)

    # ---- Tables, Code Boxes & Images ----

    def _insert_table(self, doc: Document, rows_data: List[List[str]], errors: list, line_no: int = 0):
        if not rows_data:
            return
        num_cols = max((len(r) for r in rows_data), default=0)
        if num_cols <= 0:
            return

        table = doc.add_table(rows=len(rows_data), cols=num_cols)
        try:
            table.style = "Table Grid"
        except KeyError:
            pass
        table.alignment = WD_TABLE_ALIGNMENT.CENTER
        table.autofit = False
        upsert_ooxml_child(table._tbl.tblPr, OxmlElement("w:bidiVisual"), CT_TBLPR_ORDER)

        # FIX-K: عرض واقعی ستون بر مبنای ۶.۵ اینچ قابل چاپ
        printable_in = 6.5
        col_w_in = printable_in / float(num_cols)
        cell_fig_w = max(0.9, min(2.6, col_w_in - 0.25))
        for row in table.rows:
            for cell in row.cells:
                cell.width = Inches(col_w_in)

        for r_idx, row in enumerate(rows_data):
            for c_idx in range(num_cols):
                cell_text = row[c_idx].strip() if c_idx < len(row) else ""
                cell = table.cell(r_idx, c_idx)
                set_cell_shading(cell, "1E3A8A" if r_idx == 0 else ("F8FAFC" if r_idx % 2 == 1 else "FFFFFF"))
                set_cell_margins(cell, top=105, bottom=105, left=120, right=120)
                cell.vertical_alignment = WD_ALIGN_VERTICAL.CENTER

                cp = cell.paragraphs[0]
                cp.paragraph_format.space_before = Pt(2)
                cp.paragraph_format.space_after = Pt(2)
                set_paragraph_rtl(cp, align=WD_ALIGN_PARAGRAPH.CENTER)

                try:
                    self._render_inline_runs(
                        cell, cp, cell_text, errors,
                        base_size=11.5 if r_idx == 0 else 11.0,
                        base_bold=(r_idx == 0) or (c_idx == 0),
                        base_color=(255, 255, 255) if r_idx == 0 else None,
                        align=WD_ALIGN_PARAGRAPH.CENTER,
                        default_rtl=True,
                        in_table_cell=True,
                        cell_fig_width_in=cell_fig_w,
                        line_no=line_no + r_idx,
                    )
                except Exception as e:
                    errors.append({"type": "TableCell", "line": line_no + r_idx,
                                   "source": cell_text[:60], "error": str(e)})
                    add_styled_run(cp, cell_text, size_pt=10.5, font_fa=self.font_fa)

        spacer = doc.add_paragraph()
        spacer.paragraph_format.space_before = Pt(4)
        spacer.paragraph_format.space_after = Pt(4)

    def _insert_code_or_ascii_box(self, doc: Document, code_text: str, title: str = ""):
        if title:
            tp = doc.add_paragraph()
            set_paragraph_rtl(tp, align=WD_ALIGN_PARAGRAPH.CENTER)
            add_styled_run(tp, title, bold=True, size_pt=10.5,
                           color_rgb=(30, 64, 175), font_fa=self.font_fa)

        tbl = doc.add_table(rows=1, cols=1)
        tbl.alignment = WD_TABLE_ALIGNMENT.CENTER
        cell = tbl.cell(0, 0)
        set_cell_borders(cell, color_hex="CBD5E1", sz=6, val="single")
        set_cell_shading(cell, "F1F5F9")
        set_cell_margins(cell, top=115, bottom=115, left=170, right=170)

        cp = cell.paragraphs[0]
        set_paragraph_ltr(cp, align=WD_ALIGN_PARAGRAPH.LEFT)
        cp.paragraph_format.space_before = Pt(2)
        cp.paragraph_format.space_after = Pt(2)
        add_styled_run(
            cp, (code_text or "").strip("\n"), size_pt=10.0, color_rgb=(15, 23, 42),
            font_fa="Consolas", font_en="Consolas", is_rtl=False,
        )

    def _insert_centered_image(self, doc: Document, png_bytes: bytes, caption: str = "",
                               width_in: float = 4.6, max_height_in: float = 7.4, svg: Optional[str] = None):
        p = doc.add_paragraph()
        p.alignment = WD_ALIGN_PARAGRAPH.CENTER
        p.paragraph_format.space_before = Pt(8)
        p.paragraph_format.space_after = Pt(4)
        self._insert_inline_picture(p, png_bytes, width_in=width_in, max_height_in=max_height_in, svg=svg)
        if caption:
            cp = doc.add_paragraph()
            set_paragraph_rtl(cp, align=WD_ALIGN_PARAGRAPH.CENTER)
            cp.paragraph_format.space_after = Pt(8)
            add_styled_run(cp, caption, bold=True, size_pt=10.5,
                           color_rgb=(71, 85, 105), font_fa=self.font_fa)

    # ---- Engine Rendering Helpers ----

    @staticmethod
    def _is_circuit_block(block: ParsedBlock) -> bool:
        if block.tag in _CIRCUIT_FENCE_TAGS:
            return True
        if block.kind == "tikz" or block.tag in {"tikz", "tikzpicture"}:
            return block.tag != "axis" and "\\begin{axis}" not in block.body and "\\addplot" not in block.body
        return False

    @classmethod
    def _is_visual_block(cls, block: ParsedBlock) -> bool:
        return cls._is_circuit_block(block) or block.tag in _PLOT_FENCE_TAGS or block.kind == "tikz"

    def _render_circuit_result(self, block: ParsedBlock, dpi: int):
        tag = block.tag
        if tag in {"tikz", "tikzpicture"}:
            has_circuit_symbols = _CIRCUIT_BODY_RE.search(block.body) or _CIRCUIT_TO_COMP_RE.search(block.body)
            tag = "circuitikz" if has_circuit_symbols else "tikz-latex"
        return self.circuit_engine.render_result(block.body, tag=tag, dpi=dpi, strict=True,
                                                 allow_unsafe_python=self.allow_unsafe_python)

    def _render_plot_result(self, block: ParsedBlock, dpi: int):
        return self.diagram_engine.render_result(block.body, block_tag=block.tag, dpi=dpi, strict=True,
                                                 allow_unsafe_python=self.allow_unsafe_python)

    def _render_visual_block(self, block: ParsedBlock, warnings: list) -> Tuple[bytes, float, Optional[str]]:
        if self._is_circuit_block(block):
            if self.circuit_engine is None:
                raise RuntimeError("موتور مدار (engine_circuit.py) در دسترس نیست.")
            if hasattr(self.circuit_engine, "render_result"):
                res = self._render_circuit_result(block, dpi=160)
                for w in (getattr(res, "warnings", None) or []):
                    warnings.append({"type": f"Circuit ({block.tag})", "line": block.line_start,
                                     "source": block.body[:60], "error": str(w)})
                return res.png, (block.width_in or 4.6), getattr(res, "svg", None)
            return self.circuit_engine.render_any_circuit(block.body), (block.width_in or 4.6), None

        if self.diagram_engine is None:
            raise RuntimeError("موتور نمودار (engine_plots_3d.py) در دسترس نیست.")
        if hasattr(self.diagram_engine, "render_result"):
            res = self._render_plot_result(block, dpi=160)
            for w in (getattr(res, "warnings", None) or []):
                warnings.append({"type": f"Plot ({block.tag})", "line": block.line_start,
                                 "source": block.body[:60], "error": str(w)})
            return res.png, (block.width_in or 4.8), getattr(res, "svg", None)
        return self.diagram_engine.render_any_plot_or_3d(block.body, block_tag=block.tag), (block.width_in or 4.8), None

    # ---- Line-by-Line Prose Processor ----

    def _try_handle_circuit_preset(self, doc: Document, lines: List[str], i: int,
                                   errors: list, base_line: int) -> Optional[int]:
        stripped = lines[i].strip()
        presets = (
            ("شماتیک مداری یکسوساز نیم‌موج", "render_half_wave_preset",
             "شکل ۱: شماتیک مداری یکسوساز نیم‌موج", 4.5),
            ("شماتیک مداری یکسوساز تمام‌موج پل", "render_full_wave_bridge_preset",
             "شکل ۲: شماتیک مداری یکسوساز تمام‌موج پل دیودی", 4.7),
        )
        n = len(lines)
        for phrase, method_name, caption, width_in in presets:
            if phrase not in stripped:
                continue
            peek = i + 1
            while peek < n and not lines[peek].strip():
                peek += 1
            followed_by_ascii = (peek < n) and _is_ascii_schematic_line(lines[peek])
            is_standalone = _is_standalone_preset_line(stripped, phrase)
            if not is_standalone and not followed_by_ascii:
                return None

            if not is_standalone and followed_by_ascii:
                p = doc.add_paragraph()
                p.paragraph_format.space_before = Pt(2)
                p.paragraph_format.space_after = Pt(4)
                p.paragraph_format.line_spacing = 1.25
                set_paragraph_rtl(p)
                self._render_inline_runs(doc, p, stripped, errors, base_size=12.0, line_no=base_line + i)

            try:
                if self.circuit_engine is None or not hasattr(self.circuit_engine, method_name):
                    raise RuntimeError("CircuitEngine یا پریست موردنظر در دسترس نیست.")
                png_bytes = getattr(self.circuit_engine, method_name)()
                self._insert_centered_image(doc, png_bytes, caption=caption, width_in=width_in)
            except Exception as e:
                errors.append({"type": "Circuit Preset", "line": base_line + i,
                               "source": stripped[:80], "error": str(e)})

            next_i = peek if followed_by_ascii else (i + 1)
            if followed_by_ascii:
                while next_i < n and _is_ascii_schematic_line(lines[next_i]):
                    next_i += 1
            return max(next_i, i + 1)
        return None

    def _process_text_chunk(self, doc: Document, text_chunk: str, errors: list, base_line: int = 1):
        lines = text_chunk.splitlines()
        i, n = 0, len(lines)

        while i < n:
            raw_line = lines[i]
            stripped = raw_line.strip()
            ln_no = base_line + i

            if not stripped:
                i += 1
                continue

            if _HR_LINE_RE.match(stripped):
                hr_p = doc.add_paragraph()
                hr_p.paragraph_format.space_before = Pt(4)
                hr_p.paragraph_format.space_after = Pt(6)
                set_paragraph_border(hr_p, edge="bottom", color_hex="CBD5E1", sz=6)
                i += 1
                continue

            if stripped.startswith(">"):
                q_start = i
                q_lines = []
                while i < n and lines[i].strip().startswith(">"):
                    q_lines.append(lines[i].strip().lstrip(">").strip())
                    i += 1
                q_text = " ".join(q for q in q_lines if q)
                if q_text:
                    qp = doc.add_paragraph()
                    is_rtl_q = bool(_PERSIAN_CHAR_RE.search(q_text))
                    if is_rtl_q:
                        set_paragraph_rtl(qp)
                        set_paragraph_border(qp, edge="right", color_hex="2563EB", sz=18)
                        qp.paragraph_format.right_indent = Inches(0.18)
                    else:
                        set_paragraph_ltr(qp)
                        set_paragraph_border(qp, edge="left", color_hex="2563EB", sz=18)
                        qp.paragraph_format.left_indent = Inches(0.18)
                    set_paragraph_shading(qp, "F1F5F9")
                    qp.paragraph_format.space_before = Pt(4)
                    qp.paragraph_format.space_after = Pt(6)
                    qp.paragraph_format.line_spacing = 1.25
                    self._render_inline_runs(
                        doc, qp, q_text, errors, base_size=11.5, base_color=(30, 41, 59),
                        align=WD_ALIGN_PARAGRAPH.RIGHT if is_rtl_q else WD_ALIGN_PARAGRAPH.LEFT,
                        default_rtl=is_rtl_q, line_no=base_line + q_start,
                    )
                continue

            preset_next = self._try_handle_circuit_preset(doc, lines, i, errors, base_line)
            if preset_next is not None:
                i = preset_next
                continue

            if "پارامتر مداری" in stripped and "مقدار با دیود" in stripped:
                split_pos = -1
                for marker in ("۵.۳.", "5.3.", "۶. پاسخ", "6. پاسخ"):
                    pos = stripped.find(marker)
                    if pos != -1:
                        split_pos = pos
                        break
                table_str = stripped[:split_pos].strip() if split_pos != -1 else stripped
                tail_str = stripped[split_pos:].strip() if split_pos != -1 else ""
                parsed_rows = LabTableParser.parse_concatenated_lab_table(table_str)
                if parsed_rows:
                    self._insert_table(doc, parsed_rows, errors, line_no=ln_no)
                    if tail_str:
                        lines.insert(i + 1, tail_str)
                        n = len(lines)
                    i += 1
                    continue

            if _is_markdown_table_line(stripped):
                md_rows: List[List[str]] = []
                start_i = i
                while i < n and _is_markdown_table_line(lines[i].strip()):
                    cells = parse_markdown_table_row(lines[i].strip())
                    if not is_markdown_separator_row(cells):
                        md_rows.append(cells)
                    i += 1
                if md_rows and any(any(c for c in r) for r in md_rows):
                    self._insert_table(doc, md_rows, errors, line_no=base_line + start_i)
                else:
                    for k in range(start_i, i):
                        p = doc.add_paragraph()
                        set_paragraph_rtl(p)
                        self._render_inline_runs(doc, p, lines[k].strip(), errors,
                                                 base_size=12.0, line_no=base_line + k)
                continue

            if _PSEUDO_IF_RE.match(stripped):
                code_lines = [raw_line.rstrip()]
                j = i + 1
                max_lookahead = min(n, i + 60)
                while j < max_lookahead:
                    nxt_raw = lines[j]
                    nxt = nxt_raw.strip()
                    if not nxt or _PERSIAN_CHAR_RE.search(nxt):
                        break
                    is_indented = len(nxt_raw) > len(nxt_raw.lstrip(" \t"))
                    if _PSEUDO_END_RE.match(nxt):
                        code_lines.append(nxt_raw.rstrip())
                        j += 1
                        break
                    if is_indented or _PSEUDO_CONT_RE.match(nxt):
                        code_lines.append(nxt_raw.rstrip())
                        j += 1
                    else:
                        break
                self._insert_code_or_ascii_box(doc, "\n".join(code_lines))
                i = max(j, i + 1)
                continue

            if (
                (stripped.startswith(r"\[") and stripped.endswith(r"\]") and len(stripped) > 4 and r"\]" not in stripped[2:-2])
                or (stripped.startswith("$$") and stripped.endswith("$$") and len(stripped) > 4 and "$$" not in stripped[2:-2])
            ):
                self._append_display_math_paragraph(doc, stripped, errors, line_no=ln_no)
                i += 1
                continue

            m_heading = _MD_HEADING_RE.match(stripped)
            if m_heading:
                level = min(len(m_heading.group(1)), 4)
                title_txt = m_heading.group(2).strip()
                is_rtl_h = bool(_PERSIAN_CHAR_RE.search(title_txt))
                p = doc.add_paragraph()
                if is_rtl_h:
                    set_paragraph_rtl(p)
                else:
                    set_paragraph_ltr(p)
                p.paragraph_format.keep_with_next = True
                p.paragraph_format.space_before = Pt(12 if level == 1 else 9)
                p.paragraph_format.space_after = Pt(4)
                sz = {1: 16.0, 2: 14.5, 3: 13.0, 4: 12.0}.get(level, 12.5)
                clr = (30, 58, 138) if level <= 2 else (15, 23, 42)
                self._render_inline_runs(
                    doc, p, title_txt, errors, base_size=sz, base_bold=True, base_color=clr,
                    align=WD_ALIGN_PARAGRAPH.RIGHT if is_rtl_h else WD_ALIGN_PARAGRAPH.LEFT,
                    default_rtl=is_rtl_h, line_no=ln_no,
                )
                i += 1
                continue

            if stripped.startswith("پیش‌گزارش آزمایشگاه") or stripped.startswith("آزمایش شماره"):
                p = doc.add_paragraph()
                set_paragraph_rtl(p, align=WD_ALIGN_PARAGRAPH.CENTER)
                p.paragraph_format.space_before = Pt(14)
                p.paragraph_format.space_after = Pt(6)
                sz = 16.0 if stripped.startswith("پیش‌گزارش") else 14.5
                clr = (30, 58, 138) if stripped.startswith("پیش‌گزارش") else (37, 99, 235)
                self._render_inline_runs(doc, p, stripped, errors, base_size=sz, base_bold=True,
                                         base_color=clr, align=WD_ALIGN_PARAGRAPH.CENTER, line_no=ln_no)
                i += 1
                continue

            bullet_math = _BULLET_MATH_RE.match(stripped)
            if bullet_math and len(bullet_math.group(1)) > 4:
                self._append_display_math_paragraph(doc, bullet_math.group(1), errors, line_no=ln_no)
                i += 1
                continue

            num_math = _NUM_MATH_RE.match(stripped)
            if num_math and len(num_math.group(2)) > 4:
                num_prefix, math_expr = num_math.group(1), num_math.group(2)
                tail_note = num_math.group(3).strip()
                p = doc.add_paragraph()
                set_paragraph_rtl(p)
                p.paragraph_format.space_before = Pt(4)
                p.paragraph_format.space_after = Pt(4)
                add_styled_run(p, f"{num_prefix}. ", bold=True, size_pt=12.0,
                               font_fa=self.font_fa, is_rtl=True)
                self._append_inline_math(p, math_expr, errors, line_no=ln_no)
                if tail_note:
                    add_styled_run(p, " ", size_pt=12.0, font_fa=self.font_fa, is_rtl=True)
                    self._render_inline_runs(doc, p, tail_note, errors, base_size=11.5, line_no=ln_no)
                i += 1
                continue

            if _EN_CITATION_RE.match(stripped):
                p = doc.add_paragraph()
                p.paragraph_format.space_before = Pt(2)
                p.paragraph_format.space_after = Pt(4)
                p.paragraph_format.line_spacing = 1.25
                set_paragraph_ltr(p, align=WD_ALIGN_PARAGRAPH.LEFT)
                self._render_inline_runs(doc, p, stripped, errors, base_size=11.0,
                                         align=WD_ALIGN_PARAGRAPH.LEFT, default_rtl=False, line_no=ln_no)
                i += 1
                continue

            if (
                _MULTILEVEL_HEADING_RE.match(stripped)
                and len(stripped) < 95
                and not stripped.endswith((".", "؟", "؛", "!"))
                and _PERSIAN_CHAR_RE.search(stripped)
            ):
                p = doc.add_paragraph()
                set_paragraph_rtl(p)
                p.paragraph_format.space_before = Pt(10)
                p.paragraph_format.space_after = Pt(3)
                self._render_inline_runs(doc, p, stripped, errors, base_size=13.0, base_bold=True,
                                         base_color=(30, 64, 175), line_no=ln_no)
                i += 1
                continue

            p = doc.add_paragraph()
            p.paragraph_format.space_before = Pt(2)
            p.paragraph_format.space_after = Pt(4)
            p.paragraph_format.line_spacing = 1.25
            is_rtl_p = bool(_PERSIAN_CHAR_RE.search(stripped))
            if is_rtl_p:
                set_paragraph_rtl(p)
            else:
                set_paragraph_ltr(p)

            m_num_list = _NUMBERED_LIST_RE.match(stripped)
            if stripped.startswith(("- ", "• ", "* ")):
                if is_rtl_p:
                    p.paragraph_format.right_indent = Inches(0.22)
                else:
                    p.paragraph_format.left_indent = Inches(0.22)
                clean_item = "•  " + stripped[2:].strip()
                self._render_inline_runs(
                    doc, p, clean_item, errors, base_size=12.0,
                    align=WD_ALIGN_PARAGRAPH.RIGHT if is_rtl_p else WD_ALIGN_PARAGRAPH.LEFT,
                    default_rtl=is_rtl_p, line_no=ln_no,
                )
            elif m_num_list and is_rtl_p:
                p.paragraph_format.right_indent = Inches(0.22)
                add_styled_run(p, f"{m_num_list.group(1)}. ", bold=True, size_pt=12.0,
                               font_fa=self.font_fa, is_rtl=True)
                self._render_inline_runs(doc, p, m_num_list.group(2).strip(), errors,
                                         base_size=12.0, line_no=ln_no)
            elif stripped.startswith(("سؤال", "سوال", "پاسخ")):
                self._render_inline_runs(doc, p, stripped, errors, base_size=12.0,
                                         base_bold=stripped.startswith(("سؤال", "سوال")), line_no=ln_no)
            else:
                self._render_inline_runs(
                    doc, p, stripped, errors, base_size=12.0,
                    align=WD_ALIGN_PARAGRAPH.RIGHT if is_rtl_p else WD_ALIGN_PARAGRAPH.LEFT,
                    default_rtl=is_rtl_p, line_no=ln_no,
                )
            i += 1

    # ---- Top-Level Build Pipeline ----

    def build(
        self,
        raw_text: str,
        output_file: str = "output.docx",
        overwrite: bool = True,
        progress_cb: Optional[Callable[[int, str], None]] = None,
    ) -> dict:
        t0 = time.time()
        errors: List[dict] = []
        warnings: List[dict] = []
        unsupported_blocks: List[dict] = []
        self._fig_registry = {}

        def _report(pct: int, msg: str) -> None:
            if callable(progress_cb):
                try:
                    progress_cb(max(0, min(100, int(pct))), str(msg))
                except Exception:
                    pass

        if not isinstance(raw_text, str):
            resolved = str(Path(output_file).resolve()) if output_file else ""
            errors.append({"type": "InputValidation", "line": 0, "source": "raw_text",
                           "error": f"Expected str, got {type(raw_text).__name__}."})
            return {"success": False, "filepath": resolved, "errors": errors,
                    "warnings": warnings, "unsupported_blocks": unsupported_blocks}

        if not output_file or not isinstance(output_file, (str, os.PathLike)):
            errors.append({"type": "InputValidation", "line": 0, "source": "output_file",
                           "error": "output_file must be a non-empty path."})
            return {"success": False, "filepath": "", "errors": errors,
                    "warnings": warnings, "unsupported_blocks": unsupported_blocks}

        requested = Path(output_file)
        out_path = requested.parent.resolve() / requested.name
        self._image_folder = out_path.parent
        if not overwrite and (out_path.exists() or out_path.is_symlink()):
            return {
                "success": False, "needs_confirmation": True, "filepath": str(out_path),
                "error": "فایل همنام در پوشهٔ مقصد وجود دارد.",
                "errors": errors, "warnings": warnings, "unsupported_blocks": unsupported_blocks,
            }

        # FIX-J: گزارش شفاف خطاهای import موتورها
        for mod_name, err_txt in _IMPORT_ERRORS.items():
            warnings.append({"type": "EngineImport", "line": 0, "source": mod_name,
                             "error": f"بارگذاری {mod_name} ناموفق بود → {err_txt}"})

        _report(5, "آماده‌سازی سند Word…")
        doc = Document()
        self._setup_page_layout(doc)

        _report(12, "تحلیل ساختار بلوک‌ها و شکل‌های هیبریدی…")
        try:
            blocks = parse_document_blocks(raw_text)
        except Exception as e:
            errors.append({"type": "Parse", "line": 0, "source": "raw_text", "error": str(e)})
            blocks = [ParsedBlock("text", "", raw_text, line_start=1,
                                  line_end=max(1, len(raw_text.splitlines())))]

        referenced_figs: Set[str] = set()
        for blk in blocks:
            if blk.kind == "text":
                for fm in _FIG_REF_RE.finditer(blk.body):
                    referenced_figs.add(fm.group(1))

        for blk in blocks:
            if blk.kind in ("fenced", "tikz") and blk.fig_id and (blk.fig_id in referenced_figs or blk.defer):
                if blk.tag not in _MATH_FENCE_TAGS and self._is_visual_block(blk):
                    try:
                        png_bytes, w_in, vector = self._render_visual_block(blk, warnings)
                        self._fig_registry[blk.fig_id] = (png_bytes, blk.width_in or w_in, blk.caption, vector)
                    except Exception as e:
                        errors.append({
                            "type": f"Figure ({blk.fig_id})", "line": blk.line_start,
                            "source": blk.body[:80], "error": str(e),
                            "hint": "کد شکل دارای خطا بود و در جدول درج نشد.",
                        })

        total_blocks = max(len(blocks), 1)
        stats = {"blocks": len(blocks), "images": 0, "math_blocks": 0, "code_blocks": 0, "tables": 0}

        for b_idx, block in enumerate(blocks):
            _report(15 + int(((b_idx + 1) / total_blocks) * 72),
                    f"پردازش بخش {b_idx + 1} از {total_blocks}…")
            if not block.body.strip():
                continue

            consumed = block.fig_id and block.fig_id in referenced_figs
            if consumed:
                continue
            if block.fig_id and block.defer and not consumed:
                # FIX-H: حذف بی‌صدا ممنوع → هشدار + رندر عادی
                warnings.append({
                    "type": "DeferredFigure", "line": block.line_start,
                    "source": f"[[fig:{block.fig_id}]]",
                    "error": "شکل با defer علامت خورد ولی هیچ ارجاعی نداشت؛ به‌صورت عادی درج شد.",
                })

            if block.kind == "math_block":
                stats["math_blocks"] += 1
                self._append_display_math_paragraph(doc, block.body.strip(), errors, line_no=block.line_start)
                continue

            if block.kind in ("fenced", "tikz"):
                try:
                    if block.tag in _MATH_FENCE_TAGS:
                        stats["math_blocks"] += 1
                        self._append_display_math_paragraph(doc, block.body.strip(), errors,
                                                            line_no=block.line_start)
                        continue

                    # FIX-I: پایتون بدون opt-in → کادر کد + هشدار (نه کارت خطا)
                    if block.tag in _PYTHON_FENCE_TAGS and not self.allow_unsafe_python:
                        stats["code_blocks"] += 1
                        warnings.append({
                            "type": "PythonDisabled", "line": block.line_start,
                            "source": block.body[:60],
                            "error": "اجرای پایتون غیرفعال است؛ کد به‌صورت کادر متنی درج شد "
                                     "(allow_unsafe_python=True برای رندر).",
                        })
                        self._insert_code_or_ascii_box(doc, block.body, title=block.caption or "کد پایتون")
                        continue

                    if self._is_visual_block(block):
                        png_bytes, w_in, vector = self._render_visual_block(block, warnings)
                        self._insert_centered_image(doc, png_bytes, caption=block.caption, width_in=w_in, svg=vector)
                        continue

                    stats["code_blocks"] += 1
                    if block.tag:
                        unsupported_blocks.append({
                            "type": block.tag, "line": block.line_start, "source": block.body[:60],
                            "error": f"زبان «{block.tag}» رندرر گرافیکی اختصاصی ندارد؛ به‌صورت کادر کد درج شد.",
                        })
                    self._insert_code_or_ascii_box(doc, block.body, title=block.caption)
                except Exception as e:
                    errors.append({
                        "type": f"Block ({block.tag or block.kind})", "line": block.line_start,
                        "source": block.body[:80], "error": str(e),
                        "hint": "کد اصلی برای حفظ محتوا به‌صورت کادر کد در سند درج شد.",
                    })
                    try:
                        self._insert_code_or_ascii_box(doc, block.body,
                                                       title=f"خطای رندر ({block.tag or block.kind})")
                    except Exception:
                        pass
                continue

            # FIX-E: ایزوله‌سازی خطای هر بلوک متنی
            try:
                before_tables = len(doc.tables)
                self._process_text_chunk(doc, block.body, errors, base_line=block.line_start)
                stats["tables"] += max(0, len(doc.tables) - before_tables)
            except Exception as e:
                errors.append({
                    "type": "TextBlock", "line": block.line_start,
                    "source": block.body[:80], "error": str(e),
                    "hint": "این بخش به‌صورت متن ساده درج شد تا ساخت سند متوقف نشود.",
                })
                try:
                    for ln in block.body.splitlines():
                        if ln.strip():
                            fp = doc.add_paragraph()
                            set_paragraph_rtl(fp)
                            add_styled_run(fp, ln.strip(), size_pt=11.5, font_fa=self.font_fa)
                except Exception:
                    pass

        stats["images"] = len(doc.element.xpath(".//wp:inline"))
        _report(90, "ذخیره‌سازی اتمیک فایل خروجی…")
        tmp_path: Optional[Path] = None
        try:
            out_path.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp_name = tempfile.mkstemp(dir=str(out_path.parent),
                                            prefix=".mcw_", suffix=".tmp")
            os.close(fd)
            tmp_path = Path(tmp_name)
            doc.save(str(tmp_path))

            with zipfile.ZipFile(str(tmp_path)) as zf:
                bad = zf.testzip()
                if bad is not None or "word/document.xml" not in zf.namelist():
                    raise RuntimeError(f"فایل DOCX ساخته‌شده نامعتبر است ({bad or 'missing document.xml'}).")

            if overwrite:
                os.replace(tmp_path, out_path)
                tmp_path = None
            else:
                try:
                    # Publish the completed file without replacing a file created during rendering.
                    if os.name == "nt":
                        # Windows rename fails if the destination already exists.
                        tmp_path.rename(out_path)
                        tmp_path = None
                    else:
                        os.link(tmp_path, out_path)
                except FileExistsError:
                    return {
                        "success": False, "needs_confirmation": True, "filepath": str(out_path),
                        "error": "فایل همنام در پوشهٔ مقصد وجود دارد.",
                        "errors": errors, "warnings": warnings, "unsupported_blocks": unsupported_blocks,
                    }
            dur_ms = int((time.time() - t0) * 1000)
            _report(100, "تکمیل شد")
            return {
                "success": True, "filepath": str(out_path),
                "status": "partial" if errors or unsupported_blocks else "complete",
                "errors": errors, "warnings": warnings,
                "unsupported_blocks": unsupported_blocks,
                "stats": stats, "duration_ms": dur_ms,
                "processing_summary": (
                    f"سند در {dur_ms / 1000:.2f} ثانیه ساخته شد — "
                    f"{stats['blocks']} بلوک، {stats['images']} تصویر، "
                    f"{stats['math_blocks']} معادلهٔ نمایشی، {stats['tables']} جدول | "
                    f"{len(errors)} خطا، {len(warnings)} هشدار"
                ),
            }
        except Exception as e:
            errors.append({"type": "FileSave", "line": 0, "source": str(out_path), "error": str(e)})
            return {
                "success": False, "filepath": str(out_path),
                "error": f"خطا در ذخیره فایل: {e}",
                "error_hint": "مطمئن شوید فایل در Microsoft Word باز نباشد و پوشه قابل نوشتن باشد.",
                "errors": errors, "warnings": warnings,
                "unsupported_blocks": unsupported_blocks,
                "duration_ms": int((time.time() - t0) * 1000),
            }
        finally:
            if tmp_path is not None and tmp_path.exists():
                try:
                    tmp_path.unlink()
                except OSError:
                    pass


@dataclass
class _SimpleSeg:
    kind: str
    content: str


def _fallback_tokenize(line: str):
    pos = 0
    for m in _FORMULA_SPAN_RE.finditer(line):
        if m.start() > pos:
            yield _SimpleSeg("text", line[pos:m.start()])
        tok = m.group(0)
        kind = "display" if tok.startswith((r"\[", "$$")) else "inline"
        yield _SimpleSeg(kind, tok)
        pos = m.end()
    if pos < len(line):
        yield _SimpleSeg("text", line[pos:])


def build_word_document(
    text: str,
    output_file: str = "output.docx",
    font_fa: str = "B Nazanin",
    overwrite: bool = True,
    progress_cb: Optional[Callable[[int, str], None]] = None,
    allow_unsafe_python: bool = False,
) -> dict:
    builder = WordDocumentBuilder(font_fa=font_fa, allow_unsafe_python=allow_unsafe_python)
    return builder.build(text, output_file=output_file, overwrite=overwrite, progress_cb=progress_cb)


# ---------------------------------------------------------------------------
# App Integration, Diagnostics & Live Preview API
# ---------------------------------------------------------------------------

def get_capabilities() -> dict:
    circuit = bool(_HAS_CIRCUIT_ENGINE and CircuitEngine.has_rasterizer())
    plots = circuit and _HAS_PLOT_ENGINE
    composite = circuit and CircuitEngine.has_composite_backend()
    return {
        "version": __version__,
        "import_errors": dict(_IMPORT_ERRORS),
        "renderers": {
            "math": {"supported": _HAS_MATH_ENGINE},
            "circuit": {"supported": circuit},
            "spice": {"supported": circuit},
            "spice-sim": {"supported": circuit and CircuitEngine.has_spice_simulator()},
            "logic": {"supported": circuit},
            "logic-sim": {"supported": circuit},
            "ladder": {"supported": circuit},
            "ladder-sim": {"supported": circuit},
            "phasor": {"supported": circuit},
            "wiring": {"supported": circuit},
            "svg": {"supported": circuit},
            "pid": {"supported": circuit},
            "tikz-latex": {"supported": circuit},
            "pcb": {"supported": circuit},
            "blockdiag": {"supported": circuit},
            "composite": {"supported": composite},
            "plot2d": {"supported": plots},
            "plot-polar": {"supported": plots},
            "plot-multi": {"supported": plots},
            "plot-oblique": {"supported": plots},
            "plot3d": {"supported": plots},
            "plot3d-implicit": {"supported": plots},
            "mermaid": {"supported": plots},
            "fsm": {"supported": plots},
            "table": {"supported": True},
            "hybrid_figure": {"supported": True},
        },
    }


def diagnose() -> dict:
    """FIX-J: عیب‌یابی سریع محیط اجرا برای app.py."""
    caps = get_capabilities()
    checks: List[dict] = []
    for mod in ("docx", "engine_math", "engine_circuit", "engine_plots_3d", "PIL"):
        try:
            __import__(mod)
            checks.append({"module": mod, "ok": True, "error": ""})
        except Exception as e:
            checks.append({"module": mod, "ok": False, "error": f"{type(e).__name__}: {e}"})
    return {
        "version": __version__,
        "python": sys.version.split()[0],
        "modules": checks,
        "xelatex": bool(shutil.which("xelatex") or shutil.which("pdflatex")),
        "capabilities": caps,
    }


@functools.lru_cache(maxsize=1)
def _discover_installed_fonts() -> frozenset:
    installed: Set[str] = set()
    if sys.platform.startswith("win"):
        try:
            import winreg
            for hive, subkey in (
                (winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Windows NT\CurrentVersion\Fonts"),
                (winreg.HKEY_CURRENT_USER, r"SOFTWARE\Microsoft\Windows NT\CurrentVersion\Fonts"),
            ):
                try:
                    with winreg.OpenKey(hive, subkey) as key:
                        for idx in range(winreg.QueryInfoKey(key)[1]):
                            val_name, val_data, _ = winreg.EnumValue(key, idx)
                            installed.add(str(val_name).lower())
                            installed.add(str(val_data).lower())
                except OSError:
                    continue
        except Exception:
            pass

    font_dirs: List[Path] = []
    if sys.platform.startswith("win"):
        font_dirs.append(Path(os.environ.get("WINDIR", r"C:\Windows")) / "Fonts")
        local_app = os.environ.get("LOCALAPPDATA")
        if local_app:
            font_dirs.append(Path(local_app) / "Microsoft" / "Windows" / "Fonts")
    elif sys.platform == "darwin":
        font_dirs.extend([Path("/System/Library/Fonts"), Path("/Library/Fonts"), Path.home() / "Library" / "Fonts"])
    else:
        font_dirs.extend([Path("/usr/share/fonts"), Path("/usr/local/share/fonts"),
                          Path.home() / ".local" / "share" / "fonts"])

    for fdir in font_dirs:
        if fdir.is_dir():
            try:
                for p in fdir.rglob("*"):
                    if p.suffix.lower() in (".ttf", ".otf", ".ttc"):
                        installed.add(p.stem.lower())
                        installed.add(p.name.lower())
            except OSError:
                continue
    return frozenset(installed)


@functools.lru_cache(maxsize=1)
def _compact_font_index() -> frozenset:
    return frozenset(re.sub(r"[\s_\-]+", "", e) for e in _discover_installed_fonts())


def check_fonts(names: Sequence[str]) -> List[dict]:
    if isinstance(names, str):
        names = [names]
    installed = _discover_installed_fonts()
    compact_index = _compact_font_index()
    results: List[dict] = []
    for raw_name in (names or []):
        fname = str(raw_name or "").strip()
        if not fname:
            continue
        norm = fname.lower()
        compact = re.sub(r"[\s_\-]+", "", norm)
        found = any(norm in entry for entry in installed) or any(compact in ce for ce in compact_index)
        results.append({"name": fname, "installed": bool(found)})
    return results


def sanitize_filename(filename: str) -> Tuple[str, List[str]]:
    problems: List[str] = []
    raw = str(filename or "").strip()
    if not raw:
        return "output.docx", problems

    if any(sep in raw for sep in ("/", "\\")):
        problems.append("نام فایل نباید شامل مسیر پوشه باشد؛ بخش مسیر حذف شد.")
        raw = re.split(r"[/\\]", raw)[-1].strip()

    if raw.lower() == ".docx":
        problems.append("نام فایل بدون عنوان بود؛ نام پیش‌فرض انتخاب شد.")
        return "output.docx", problems

    if _INVALID_FILENAME_RE.search(raw):
        problems.append("نام فایل دارای کاراکترهای غیرمجاز بود و اصلاح شد.")
        raw = _INVALID_FILENAME_RE.sub("_", raw)

    raw = raw.strip(" .")
    if not raw:
        return "output.docx", problems

    stem = raw[:-5] if raw.lower().endswith(".docx") else raw
    stem = stem.strip(" .")
    if not stem:
        problems.append("نام فایل بدون عنوان بود؛ نام پیش‌فرض انتخاب شد.")
        return "output.docx", problems

    base_dev = stem.split(".", 1)[0].strip(" .").upper()
    if base_dev in _WINDOWS_RESERVED_NAMES:
        problems.append("نام فایل جزو نام‌های رزروشدهٔ ویندوز است و اصلاح شد.")
        stem = f"doc_{stem}"

    if len(stem) > 120:
        problems.append("نام فایل بیش از حد طولانی است (حداکثر ۱۲۰ کاراکتر).")
        stem = stem[:120].rstrip(" .") or "output"

    encoded_stem = stem.encode("utf-8")
    if len(encoded_stem) > 250:
        problems.append("نام فایل برای سیستم فایل طولانی بود و کوتاه شد.")
        stem = encoded_stem[:250].decode("utf-8", "ignore").rstrip(" .") or "output"

    return f"{stem}.docx", problems


def validate_output_folder(folder: str) -> Tuple[bool, str]:
    """بررسی نوشتن‌پذیری مقصد بدون ساخت پوشه (read-only)."""
    raw = str(folder or "").strip()
    if not raw:
        return False, "مسیر پوشهٔ خروجی خالی است."
    try:
        p = Path(raw).expanduser().resolve()
        if not p.exists():
            return False, f"پوشه مقصد وجود ندارد: {p}"
        if not p.is_dir():
            return False, "مسیر انتخاب‌شده یک فایل است، نه پوشه."
        with tempfile.TemporaryFile(dir=p, prefix=".mcw_write_test_") as probe:
            probe.write(b"ok")
        return True, ""
    except PermissionError:
        return False, f"مجوز نوشتن در پوشه مقصد وجود ندارد: {raw}"
    except OSError as e:
        return False, f"پوشه قابل نوشتن نیست: {e}"


def validate_document(content: str) -> dict:
    text = content or ""
    counts: Dict[str, int] = {}
    issues: List[dict] = []

    def _inc(key: str, n: int = 1) -> None:
        counts[key] = counts.get(key, 0) + n

    try:
        blocks = parse_document_blocks(text)
    except Exception as e:
        return {"issues": [{"type": "Parse", "line": 0, "error": str(e)}], "stats": {"counts": {}}}

    referenced: Set[str] = set()
    for block in blocks:
        if block.kind == "text":
            for fm in _FIG_REF_RE.finditer(block.body):
                referenced.add(fm.group(1))

    defined: Set[str] = set()
    for block in blocks:
        if block.fig_id:
            defined.add(block.fig_id)

    for block in blocks:
        if not block.body.strip():
            continue
        if block.kind == "math_block":
            _inc("display_math")
            continue
        if block.kind in ("fenced", "tikz"):
            tag = block.tag
            if tag in _MATH_FENCE_TAGS:
                _inc("display_math")
            elif tag == "spice":
                _inc("spice")
            elif WordDocumentBuilder._is_circuit_block(block):
                _inc("circuit")
            elif tag in ("mermaid", "flowchart", "fsm", "dot", "graphviz"):
                _inc("mermaid")
            elif tag in ("plot3d", "3d", "surface", "diagram3d", "plot3d-implicit", "implicit3d", "quadric"):
                _inc("plot3d")
            elif tag in _PLOT_FENCE_TAGS or block.kind == "tikz":
                _inc("plot2d")
            else:
                _inc("code")
            continue

        lines = block.body.splitlines()
        i, n = 0, len(lines)
        while i < n:
            s = lines[i].strip()
            if not s:
                i += 1
                continue
            if _HR_LINE_RE.match(s):
                _inc("hr")
            elif _is_markdown_table_line(s):
                _inc("table")
                while i < n and _is_markdown_table_line(lines[i].strip()):
                    i += 1
                continue
            elif _MD_HEADING_RE.match(s):
                _inc("heading")
            elif s.startswith(">"):
                _inc("quote")
                while i < n and lines[i].strip().startswith(">"):
                    i += 1
                continue
            elif s.startswith(("- ", "• ", "* ")) or _NUMBERED_LIST_RE.match(s):
                _inc("list_item")
            else:
                _inc("paragraph")
            hits = len(_FORMULA_SPAN_RE.findall(s))
            if hits:
                _inc("math", hits)
            i += 1

    for fid in sorted(referenced - defined):
        issues.append({
            "type": "FigureRef", "line": 0,
            "error": f"ارجاع [[fig:{fid}]] وجود دارد ولی شکلی با id={fid} تعریف نشده است.",
            "hint": f"به بلوک شکل، شناسهٔ id={fid} بدهید.",
        })

    open_fence = None
    for ln_no, raw_line in enumerate(text.splitlines(), 1):
        m = _FENCE_OPEN_RE.match(raw_line)
        if open_fence is None:
            if m and not (m.group(1)[0] == "`" and "`" in m.group(2)):
                open_fence = (m.group(1)[0], len(m.group(1)), ln_no)
        else:
            f_ch, f_len, _ = open_fence
            if re.match(rf"^ {{0,3}}{re.escape(f_ch)}{{{f_len},}}\s*$", raw_line):
                open_fence = None
    if open_fence is not None:
        issues.append({
            "type": "Fence", "line": open_fence[2],
            "error": f"بلوک کد در خط {open_fence[2]} باز شده ولی بسته نشده است.",
            "hint": "خط بستن بلوک (```) را اضافه کنید.",
        })

    return {"issues": issues, "stats": {"counts": counts}}


# ---------------------------------------------------------------------------
# Safe, Line-Synced Live Preview HTML Renderer
# ---------------------------------------------------------------------------

_PREVIEW_MATH_SYMS = sorted((
    (r"\alpha", "α"), (r"\beta", "β"), (r"\gamma", "γ"), (r"\delta", "δ"),
    (r"\theta", "θ"), (r"\lambda", "λ"), (r"\mu", "μ"), (r"\pi", "π"),
    (r"\sigma", "σ"), (r"\phi", "φ"), (r"\omega", "ω"), (r"\Omega", "Ω"),
    (r"\Delta", "Δ"), (r"\Sigma", "Σ"), (r"\int", "∫"), (r"\sum", "∑"),
    (r"\prod", "∏"), (r"\infty", "∞"), (r"\pm", "±"), (r"\times", "×"),
    (r"\cdot", "·"), (r"\approx", "≈"), (r"\leq", "≤"), (r"\geq", "≥"),
    (r"\le", "≤"), (r"\ge", "≥"), (r"\neq", "≠"), (r"\implies", "⇒"),
    (r"\to", "→"), (r"\partial", "∂"),
), key=lambda pair: -len(pair[0]))


def _preview_math_html(tex: str, display: bool = False) -> str:
    raw = (tex or "").strip()
    for a, b in ((r"\[", r"\]"), ("$$", "$$"), (r"\(", r"\)"), ("$", "$")):
        if raw.startswith(a) and raw.endswith(b) and len(raw) >= len(a) + len(b):
            raw = raw[len(a): -len(b)].strip()
            break
    cls = "omml-display" if display else "omml-inline"
    safe_tex = _html.escape(raw, quote=True)
    if MathEngine is not None:
        try:
            mathml = MathEngine.latex_to_mathml(raw)
            return f'<span class="{cls}" dir="ltr" data-has-mml="1" data-tex="{safe_tex}">{mathml}</span>'
        except Exception:
            pass
    s = re.sub(r"\\(?:text|mathrm|mathbf|operatorname)\{([^{}]*)\}", r"\1", raw)
    for cmd, sym in _PREVIEW_MATH_SYMS:
        s = s.replace(cmd, sym)
    esc = _html.escape(s)
    esc = re.sub(
        r"\\frac\{([^{}]+)\}\{([^{}]+)\}",
        r'<span class="m-frac"><span class="m-num">\1</span><span class="m-den">\2</span></span>',
        esc,
    )
    esc = re.sub(r"\^\{([^{}]+)\}", r"<sup>\1</sup>", esc)
    esc = re.sub(r"_\{([^{}]+)\}", r"<sub>\1</sub>", esc)
    esc = re.sub(r"\^([A-Za-z0-9])", r"<sup>\1</sup>", esc)
    esc = re.sub(r"_([A-Za-z0-9])", r"<sub>\1</sub>", esc)
    return f'<span class="{cls}" dir="ltr" data-tex="{safe_tex}">{esc}</span>'


def _preview_inline_html(text: str) -> str:
    out: List[str] = []
    for is_code, payload in _iter_code_spans(text or ""):
        if is_code:
            out.append(f'<code class="inline-code" dir="ltr">{_html.escape(payload)}</code>')
            continue
        s = _normalize_escaped_math_delimiters(payload)
        pos = 0
        for match in _FORMULA_SPAN_RE.finditer(s):
            out.append(_preview_plain_md(s[pos:match.start()]))
            tex = match.group(0)
            out.append(_preview_math_html(tex, display=tex.startswith((r"\[", "$$"))))
            pos = match.end()
        out.append(_preview_plain_md(s[pos:]))
    return "".join(out)


def _preview_plain_md(text: str) -> str:
    out: List[str] = []
    for tok in _INLINE_EMPH_RE.split(text):
        if not tok:
            continue
        if tok.startswith("***") and tok.endswith("***") and len(tok) > 6:
            out.append(f"<strong><em>{_html.escape(tok[3:-3])}</em></strong>")
        elif tok.startswith("**") and tok.endswith("**") and len(tok) > 4:
            out.append(f"<strong>{_html.escape(tok[2:-2])}</strong>")
        elif tok.startswith("*") and tok.endswith("*") and len(tok) > 2:
            out.append(f"<em>{_html.escape(tok[1:-1])}</em>")
        else:
            escaped = _html.escape(tok)
            escaped = _FIG_REF_RE.sub(
                lambda fm: f'<span class="inline-code" dir="ltr">🖼 fig:{_html.escape(fm.group(1))}</span>',
                escaped,
            )
            out.append(escaped)
    return "".join(out)


def render_circuit_preview(content: str, line: int) -> dict:
    """Render a selected diagram through the same backend as Word."""
    builder = WordDocumentBuilder()
    block = next((b for b in parse_document_blocks(content)
                  if b.line_start == line and builder._is_visual_block(b) and b.tag not in _PYTHON_FENCE_TAGS), None)
    if block is None:
        raise ValueError("بلوک شکل در این خط یافت نشد")
    if builder._is_circuit_block(block):
        if builder.circuit_engine is None:
            raise RuntimeError("موتور مدار در دسترس نیست")
        result = builder._render_circuit_result(block, dpi=108)
    else:
        if builder.diagram_engine is None:
            raise RuntimeError("موتور نمودار در دسترس نیست")
        result = builder._render_plot_result(block, dpi=108)
    board = result.meta.get("board")
    return {"success": True, "png": base64.b64encode(result.png).decode("ascii"),
            "warnings": result.warnings, "pcb": board.kicad() if board else ""}


def render_preview_html(content: str, font_fa: str = "B Nazanin") -> dict:
    """پیش‌نمایش همگام با Word، بدون <style> و کاملاً escape شده."""
    text = content or ""
    val = validate_document(text)
    if not text.strip():
        return {
            "success": True,
            "html": (
                '<div class="doc-empty">محیط پیش‌نمایش سند آماده است؛ با تایپ در ویرایشگر یا انتخاب از '
                '«المان‌های آماده»، خروجی هماهنگ با Word بلافاصله در این برگه نمایش داده می‌شود.</div>'
            ),
            "stats": val["stats"], "issues": val["issues"],
        }

    blocks = parse_document_blocks(text)
    parts: List[str] = []

    badge_colors = {
        "circuit": "#0072b2", "circuitikz": "#0072b2", "spice": "#0f766e", "blockdiag": "#4f46e5",
        "logic": "#7c3aed", "ladder": "#b45309", "phasor": "#d55e00",
        "spice-sim": "#0f766e", "logic-sim": "#7c3aed", "ladder-sim": "#b45309",
        "pcb": "#166534", "pid": "#1d4ed8",
        "wiring": "#0891b2", "svg": "#009e73", "tikz-latex": "#1d4ed8",
        "plot2d": "#2563eb", "plot-polar": "#cc79a7", "plot-multi": "#0072b2",
        "plot-oblique": "#0f766e", "plot3d": "#9333ea", "plot3d-implicit": "#7c3aed",
        "mermaid": "#0d9488", "fsm": "#d97706", "composite": "#4f46e5",
    }

    for blk in blocks:
        if not blk.body.strip():
            continue
        ls, le = blk.line_start, blk.line_end

        if blk.kind == "math_block" or (blk.kind == "fenced" and blk.tag in _MATH_FENCE_TAGS):
            parts.append(
                f'<div class="doc-math-block" dir="ltr" data-line="{ls}" data-line-start="{ls}" data-line-end="{le}">'
                f'{_preview_math_html(blk.body, display=True)}</div>'
            )
            continue

        if blk.kind in ("fenced", "tikz"):
            tag_lbl = blk.tag or blk.kind
            col = badge_colors.get(tag_lbl, "#475569")
            id_suffix = f" #{_html.escape(blk.fig_id)}" if blk.fig_id else ""
            render_button = ('<button class="btn vc-render" type="button">نمایش شکل</button>'
                             if WordDocumentBuilder._is_visual_block(blk) and blk.tag not in _PYTHON_FENCE_TAGS else "")
            parts.append(
                f'<div class="doc-visual-card" style="--badge:{col}" data-line="{ls}" data-line-start="{ls}" data-line-end="{le}">'
                f'<div class="vc-head"><span class="vc-badge">{_html.escape(tag_lbl)}{id_suffix}</span>'
                f'<span class="vc-meta">خطوط {ls} تا {le}</span>{render_button}</div>'
                f'<pre class="vc-code" dir="ltr">{_html.escape(blk.body)}</pre></div>'
            )
            continue

        lines = blk.body.splitlines()
        i, n = 0, len(lines)
        while i < n:
            s = lines[i].strip()
            ln = ls + i
            if not s:
                i += 1
                continue

            if _HR_LINE_RE.match(s):
                parts.append(f'<hr class="doc-hr" data-line="{ln}" data-line-start="{ln}" data-line-end="{ln}"/>')
                i += 1
                continue

            if s.startswith(">"):
                q_start = ln
                q_lines = []
                while i < n and lines[i].strip().startswith(">"):
                    q_lines.append(lines[i].strip().lstrip(">").strip())
                    i += 1
                q_txt = " ".join(q for q in q_lines if q)
                d = "rtl" if _PERSIAN_CHAR_RE.search(q_txt) else "ltr"
                parts.append(
                    f'<blockquote class="doc-quote" dir="{d}" data-line="{q_start}" '
                    f'data-line-start="{q_start}" data-line-end="{ls + i - 1}">{_preview_inline_html(q_txt)}</blockquote>'
                )
                continue

            if _is_markdown_table_line(s):
                t_start = ln
                rows: List[List[str]] = []
                while i < n and _is_markdown_table_line(lines[i].strip()):
                    cells = parse_markdown_table_row(lines[i].strip())
                    if not is_markdown_separator_row(cells):
                        rows.append(cells)
                    i += 1
                if rows:
                    ncols = max(len(r) for r in rows)
                    tbl_html = [
                        f'<div class="doc-table-wrap" data-line="{t_start}" data-line-start="{t_start}" data-line-end="{ls + i - 1}">'
                        f'<table class="doc-table" dir="rtl">'
                    ]
                    for r_idx, r in enumerate(rows):
                        tag_c = "th" if r_idx == 0 else "td"
                        cells_html = "".join(
                            f"<{tag_c}>{_preview_inline_html(r[c] if c < len(r) else '')}</{tag_c}>"
                            for c in range(ncols)
                        )
                        tbl_html.append(f"<tr>{cells_html}</tr>")
                    tbl_html.append("</table></div>")
                    parts.append("".join(tbl_html))
                continue

            m_h = _MD_HEADING_RE.match(s)
            if m_h:
                lvl = min(len(m_h.group(1)), 4)
                txt = m_h.group(2).strip()
                d = "rtl" if _PERSIAN_CHAR_RE.search(txt) else "ltr"
                parts.append(
                    f'<h{lvl} class="doc-h doc-h{lvl}" dir="{d}" data-line="{ln}" '
                    f'data-line-start="{ln}" data-line-end="{ln}">{_preview_inline_html(txt)}</h{lvl}>'
                )
                i += 1
                continue

            if s.startswith(("- ", "• ", "* ")):
                l_start = ln
                items = []
                while i < n and lines[i].strip().startswith(("- ", "• ", "* ")):
                    it_txt = lines[i].strip()[2:].strip()
                    it_ln = ls + i
                    d = "rtl" if _PERSIAN_CHAR_RE.search(it_txt) else "ltr"
                    items.append(
                        f'<li dir="{d}" data-line="{it_ln}" data-line-start="{it_ln}" data-line-end="{it_ln}">'
                        f'{_preview_inline_html(it_txt)}</li>'
                    )
                    i += 1
                parts.append(
                    f'<ul class="doc-list" data-line="{l_start}" data-line-start="{l_start}" '
                    f'data-line-end="{ls + i - 1}">{"".join(items)}</ul>'
                )
                continue

            # FIX-L: لیست شماره‌دار در پیش‌نمایش هم رندر می‌شود
            m_nl = _NUMBERED_LIST_RE.match(s)
            if m_nl:
                l_start = ln
                items = []
                first_num = m_nl.group(1)
                while i < n:
                    cur = lines[i].strip()
                    mm = _NUMBERED_LIST_RE.match(cur)
                    if not mm or cur.startswith(("- ", "• ", "* ")):
                        break
                    it_ln = ls + i
                    d = "rtl" if _PERSIAN_CHAR_RE.search(mm.group(2)) else "ltr"
                    items.append(
                        f'<li dir="{d}" data-line="{it_ln}" data-line-start="{it_ln}" data-line-end="{it_ln}">'
                        f'{_preview_inline_html(mm.group(2).strip())}</li>'
                    )
                    i += 1
                start_attr = f' start="{first_num.translate(_PERSIAN_DIGITS)}"'
                parts.append(
                    f'<ol class="doc-list doc-ol"{start_attr} data-line="{l_start}" data-line-start="{l_start}" '
                    f'data-line-end="{ls + i - 1}">{"".join(items)}</ol>'
                )
                continue

            d = "rtl" if _PERSIAN_CHAR_RE.search(s) else "ltr"
            parts.append(
                f'<p class="doc-p" dir="{d}" data-line="{ln}" data-line-start="{ln}" data-line-end="{ln}">'
                f'{_preview_inline_html(s)}</p>'
            )
            i += 1

    return {
        "success": True,
        "html": "\n".join(parts),
        "stats": val["stats"],
        "issues": val["issues"],
    }


# ---------------------------------------------------------------------------
# Self-test (اجرای مستقیم فایل)
# ---------------------------------------------------------------------------

def _self_test() -> None:
    """آزمون رگرسیون باگ‌های A تا L (بدون نیاز به موتورها)."""
    passed: List[str] = []

    def chk(name: str, cond: bool) -> None:
        if not cond:
            raise AssertionError(f"self-test FAILED: {name}")
        passed.append(name)

    # FIX-A
    cells = parse_markdown_table_row("| a | \\(x^2\\) | [[fig:e|width=2.4]] |")
    chk("A: fig pipe inside table cell", len(cells) == 3 and cells[2] == "[[fig:e|width=2.4]]")

    # FIX-B
    spans = list(_iter_code_spans("متن ``x**2`` پایان"))
    chk("B: double-backtick code span", any(c and p == "x**2" for c, p in spans))

    # FIX-C
    chk("C: malformed width rejected by regex", _FIG_REF_RE.search("[[fig:a|width=2.4.5]]") is None)
    chk("C: safe width fallback", _safe_width("bad", 2.0) == 2.0 and _safe_width("2.4") == 2.4)

    # FIX-D
    chk("D: _is_paragraph_empty(None)", WordDocumentBuilder._is_paragraph_empty(None) is False)

    # FIX-F
    kinds = [s.kind for s in _fallback_tokenize("$$x=1$$ و $$y=2$$")]
    chk("F: dual same-line math tokenized", kinds == ["display", "text", "display"])

    # emphasis safety
    toks = [t for t in _INLINE_EMPH_RE.split("***bold***") if t]
    chk("emph: triple star intact", toks and toks[0] == "***bold***")
    chk("emph: standalone ** ignores ***", len(_STANDALONE_BOLD_RE.findall("***x***")) == 0)

    # filename hardening
    chk("sanitize: traversal", sanitize_filename("../../x.docx")[0] == "x.docx")
    chk("sanitize: reserved", sanitize_filename("CON.docx")[0] == "doc_CON.docx")

    # preview XSS
    pv = render_preview_html("<script>alert(1)</script> `x**2`")
    chk("preview: XSS escaped", "<script>" not in pv["html"])

    # table + heading routing
    blks = parse_document_blocks("# T\n\n| a | b |\n|---|---|\n| 1 | 2 |\n")
    chk("lexer: heading + table", any(b.kind == "text" for b in blks))

    print(f"self-test: OK ({len(passed)} checks)")

if __name__ == "__main__":
    _self_test()
    print(f"در حال تست یکپارچه word_engine.py v{__version__} ...")

    # فنس و بک‌تیک بدون نوشتن کاراکتر خام در سورس (ضد خرابی کپی/رندر)
    F = chr(96) * 3        # معادل ```
    B1 = chr(96)           # معادل `
    B2 = chr(96) * 2       # معادل ``

    sample_parts = [
        "# گزارش آزمایش جامع مهندسی (نسخه ۳.۲.۱)",
        "",
        "> **نکته کلیدی:** معادلات، کدهای " + B1 + "x**2" + B1
        + " و " + B2 + "y**3" + B2 + " و ***تاکید ترکیبی*** با هم آزمایش می‌شوند.",
        "",
        F + 'plot3d-implicit id=ellipsoid width=2.2 caption="بیضی‌گون سه‌بعدی"',
        "[domain=-2.5:2.5] {x^2/4 + y^2/2.25 + z^2 - 1}",
        F,
        "",
        "## ۱.۱ جدول هیبریدی (شکل درون سلول با عرض سفارشی)",
        "",
        "| نام رویه | معادله ضمنی | تصویر سه‌بعدی |",
        "|---|---|---|",
        r"| بیضی‌گون | \(\frac{x^2}{4} + \frac{y^2}{2.25} + z^2 = 1\) | [[fig:ellipsoid|width=1.8]] |",
        "",
        "## ۱.۲ دو معادله در یک خط",
        "",
        "$$x=1$$ و $$y=2$$",
        "",
        "## ۱.۳ مدار منطقی و منحنی قطبی",
        "",
        F + "logic",
        "IN CLK",
        "U1 = JKFF(1, 1, CLK)",
        "U2 = JKFF(1, 1, U1.Q)",
        "OUT U1.Q, U2.Q",
        F,
        "",
        F + "plot-polar",
        "title: منحنی قطبی با دوره خودکار 10π",
        "r(theta) = 2 + sin(2.4*theta)",
        F,
        "",
    ]
    sample_doc = "\n".join(sample_parts)

    # نگهبان ساختار: اگر کپی خراب شده باشد، همین‌جا لو می‌رود
    assert sample_doc.count(F) == 6, "ساختار فنس‌های نمونه خراب است (باید ۶ فنس باشد)"

    res = build_word_document(sample_doc, "test_integrated_v321.docx")
    print("نتیجه ساخت:", res["success"], "| فایل:", res["filepath"])
    print("خطاها:", len(res["errors"]), "| هشدارها:", len(res["warnings"]))
    print("آمار:", res.get("stats"))
    for e in res["errors"][:5]:
        print("  ERR:", e.get("type"), "|", str(e.get("error"))[:110])
    print("پایان.")
