# -*- coding: utf-8 -*-
"""
app.py — رابط کاربری «Sarv Word Studio» (نسخه ۳.۱ — بازنویسی کامل و مقاوم‌سازی‌شده)
====================================================================================
معماری: PyWebView (HTML/CSS/JS) ↔ Api پایتونی ↔ word_engine (موتور تولید و پیش‌نمایش DOCX)

ویژگی‌های مهندسی و اصلاحات اعمال‌شده:
  - لاگ‌نویسی امن در مسیر قابل نوشتن کاربر (AppData / XDG / Temp) با fallback به NullHandler (BUG-01)
  - نمایش کامل و ایمن لیست خطاها، هشدارها و بلوک‌های پشتیبانی‌نشده + ریست دقیق دکمه باز کردن (BUG-02)
  - حذف کامل <style> از پیش‌نمایش جایگزین و افزودن DOM Sanitizer پیش از تزریق به صفحه پیش‌نمایش (BUG-03)
  - یکسان‌سازی دقیق ارتفاع خط (24px) و چیدمان بدون شکست نرم در ویرایشگر و شماره‌خط (BUG-04)
  - پارسر کامل پیش‌نمایش جایگزین با پشتیبانی از فرمول‌های چندخطی، جدول، لیست، نقل‌قول و کد محصور (BUG-05)
  - قفل غیربازگشتی در generate()، تسویه تضمینی Promise مودال و مسدودسازی میان‌برها هنگام باز بودن مودال (BUG-06)
  - تایید خروج بومی ویندوز (بدون قفل شدن ترد WebView2) و رفتار fail-open در صورت برگشت None (BUG-07)
  - جایگزینی setInterval با setTimeout ترتیبی در pollLoop() برای جلوگیری از اجرای تکراری renderResult (BUG-08)
  - کش پیش‌نمایش در سطح هر نمونه ApiCore، عدم کش خطا/fallback و پشتیبانی از force=True در بازخوانی (BUG-09)
  - جستجوی هوشمند المان‌های آماده روی عنوان گروه و کلیدواژه‌های نرمال‌شده فارسی + مخفی‌سازی گروه‌های خالی (BUG-10)
  - کپی آدرس پوشه با ۳ لایه fallback (Clipboard API → execCommand → کلیپ‌بورد بومی پایتون) (BUG-11)
  - اعتبارسنجی سفیدلیستی localStorage و بارگذاری فوری تم/چیدمان پیش از pywebviewready (BUG-12)
  - بزرگ‌نمایی Layout-Aware، ریست کشیدن جداکننده در رویداد blur و سوییچ خودکار از فقط-پیش‌نمایش (BUG-13)
  - پاک شدن پرچم dirty روی ویرایشگر خالی، وضعیت خنثی فونت در خطا، حذف replace مرده و هدر Grid (BUG-14)
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import html as html_lib
import logging
import os
import re
import subprocess
import sys
import tempfile
import threading
import unicodedata
import uuid
from bisect import bisect_right
from collections import OrderedDict
from pathlib import Path
from typing import Any, List, Optional, Sequence, Tuple

import word_engine
from word_engine import (
    build_word_document,
    check_fonts,
    get_capabilities,
    sanitize_filename,
    validate_document,
    validate_output_folder,
)

APP_VERSION = str(getattr(word_engine, "__version__", "3.1.0"))


# ---------------------------------------------------------------------------
# Safe User-Writable Logging Setup (Fixes BUG-01)
# ---------------------------------------------------------------------------

def _resolve_log_path() -> Optional[Path]:
    """Return a user-writable path for mcw_app.log without touching read-only install dirs."""
    candidates: List[Path] = []
    if sys.platform.startswith("win"):
        local_app = os.environ.get("LOCALAPPDATA") or os.environ.get("APPDATA")
        if local_app:
            candidates.append(Path(local_app) / "SarvStudio" / "mcw_app.log")
    else:
        xdg = os.environ.get("XDG_STATE_HOME") or os.environ.get("XDG_DATA_HOME")
        if xdg:
            candidates.append(Path(xdg) / "sarv-studio" / "mcw_app.log")
        candidates.append(Path.home() / ".local" / "share" / "sarv-studio" / "mcw_app.log")

    candidates.append(Path(tempfile.gettempdir()) / "SarvStudio" / "mcw_app.log")

    for cand in candidates:
        try:
            cand.parent.mkdir(parents=True, exist_ok=True)
            with cand.open("a", encoding="utf-8"):
                pass
            return cand.resolve()
        except OSError:
            continue
    return None


def _configure_logger() -> Tuple[logging.Logger, Optional[Path]]:
    logger = logging.getLogger("mcw")
    logger.setLevel(logging.INFO)
    logger.propagate = False
    if logger.handlers:
        return logger, None

    fmt = logging.Formatter("%(asctime)s | %(levelname)s | %(message)s")
    resolved = _resolve_log_path()
    if resolved is not None:
        try:
            fh = logging.FileHandler(str(resolved), encoding="utf-8")
            fh.setFormatter(fmt)
            logger.addHandler(fh)
            return logger, resolved
        except OSError:
            pass

    logger.addHandler(logging.NullHandler())
    return logger, None


log, LOG_PATH = _configure_logger()

try:
    import webview
    _HAS_WEBVIEW = True
except Exception:
    webview = None
    _HAS_WEBVIEW = False

try:
    from latex2mathml import converter as _l2m_converter
    _HAS_LATEX2MATHML = True
except Exception:
    _l2m_converter = None
    _HAS_LATEX2MATHML = False

# Regex constants for _fallback_preview_html (BUG-03 & BUG-05)
_FENCE_OPEN_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})([^\n]*)$")
_MATH_ENV_BEGIN_RE = re.compile(
    r"^\\begin\{(?P<env>equation|align|gather|multline|eqnarray|flalign|alignat)(?P<star>\*?)\}"
)
_HR_RE = re.compile(r"^(?:-{3,}|\*{3,}|_{3,})$")
_UL_RE = re.compile(r"^[-*•]\s+(.*)$")
_OL_RE = re.compile(r"^(?:[0-9]+|[۰-۹]+)\.\s+(.*)$")
_MD_SEP_CELL_RE = re.compile(r"^:?-+:?$")
_INLINE_TOKEN_RE = re.compile(
    r"(`[^`\n]+`|"
    r"\\\\\([\s\S]+?\\\\\)|"
    r"\\\([\s\S]+?\\\)|"
    r"(?<!\$)\$(?!\$)[^$\n]+?(?<!\$)\$(?!\$)|"
    r"\*\*\*(?!\s)(?:(?!\*\*\*).)+?(?<!\s)\*\*\*|"
    r"\*\*(?!\s)(?:(?!\*\*).)+?(?<!\s)\*\*|"
    r"(?<!\*)\*(?!\s|\*)(?:[^*\n])+?(?<!\s)\*(?!\*))"
)


def _detect_dir(text: str) -> str:
    for ch in text or "":
        direction = unicodedata.bidirectional(ch)
        if direction == "L":
            return "ltr"
        if direction in ("R", "AL"):
            return "rtl"
    return "rtl"


def _count_preceding_backslashes(s: str, index: int) -> int:
    count = 0
    pos = index - 1
    while pos >= 0 and s[pos] == "\\":
        count += 1
        pos -= 1
    return count


def _is_table_line(stripped: str) -> bool:
    return (
        len(stripped) >= 3
        and stripped.startswith("|")
        and stripped.endswith("|")
        and (_count_preceding_backslashes(stripped, len(stripped) - 1) % 2 == 0)
    )


def _split_table_row(line: str) -> List[str]:
    """Math- and escape-aware Markdown table row splitter for fallback preview."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and (_count_preceding_backslashes(s, len(s) - 1) % 2 == 0):
        s = s[:-1]

    cells: List[str] = []
    buf: List[str] = []
    i, n = 0, len(s)
    in_code = False
    in_dollar = 0
    in_paren = False
    in_bracket = False

    while i < n:
        ch = s[i]
        if in_code:
            buf.append(ch)
            if ch == "`":
                in_code = False
            i += 1
            continue
        if ch == "\\" and i + 1 < n:
            nxt = s[i + 1]
            in_math = (in_dollar > 0) or in_paren or in_bracket
            if not in_math and nxt == "(":
                in_paren = True
                buf.append("\\(")
                i += 2
                continue
            if in_paren and nxt == ")":
                in_paren = False
                buf.append("\\)")
                i += 2
                continue
            if not in_math and nxt == "[":
                in_bracket = True
                buf.append("\\[")
                i += 2
                continue
            if in_bracket and nxt == "]":
                in_bracket = False
                buf.append("\\]")
                i += 2
                continue
            if nxt == "|":
                buf.append("\\|" if in_math else "|")
                i += 2
                continue
            buf.append(ch)
            buf.append(nxt)
            i += 2
            continue
        if ch == "`" and in_dollar == 0 and not in_paren and not in_bracket:
            in_code = True
            buf.append(ch)
            i += 1
            continue
        if ch == "$" and not in_paren and not in_bracket:
            if i + 1 < n and s[i + 1] == "$":
                in_dollar = 0 if in_dollar == 2 else (2 if in_dollar == 0 else in_dollar)
                buf.append("$$")
                i += 2
                continue
            in_dollar = 0 if in_dollar == 1 else (1 if in_dollar == 0 else in_dollar)
            buf.append("$")
            i += 1
            continue
        if ch == "|" and in_dollar == 0 and not in_paren and not in_bracket:
            cells.append("".join(buf).strip())
            buf = []
            i += 1
            continue
        buf.append(ch)
        i += 1

    cells.append("".join(buf).strip())
    return cells


def _is_sep_row(cells: Sequence[str]) -> bool:
    return bool(cells) and all(bool(_MD_SEP_CELL_RE.match(c.strip())) for c in cells)


def _strip_math_delimiters(expr: str) -> str:
    """Strip outer LaTeX math delimiters (single/double \\(, \\[, $, $$)."""
    s = (expr or "").strip()
    for op, cl in (
        (r"\\(", r"\\)"),
        (r"\\[", r"\\]"),
        (r"\(", r"\)"),
        (r"\[", r"\]"),
        ("$$", "$$"),
        ("$", "$"),
    ):
        if len(s) >= len(op) + len(cl) and s.startswith(op) and s.endswith(cl):
            return s[len(op):-len(cl)].strip()
    return s


def _latex_to_offline_mathml(tex: str, display: bool = False) -> Optional[str]:
    """Convert LaTeX to native Chromium/WebView2 MathML offline via latex2mathml."""
    if not (_HAS_LATEX2MATHML and _l2m_converter is not None and tex):
        return None
    try:
        disp = "block" if display else "inline"
        mml = _l2m_converter.convert(tex, display=disp)
        if mml and "<math" in mml:
            return mml
    except Exception:
        pass
    return None


def _render_math_span(raw_math: str, display: bool = False) -> str:
    """
    Emit a BiDi-isolated math span carrying:
      1. Native offline MathML (rendered natively by WebView2/Chromium in Cambria Math)
      2. Clean TeX in data-tex so KaTeX can optionally upgrade it if CDN is reachable
    """
    tex = _strip_math_delimiters(raw_math)
    safe_tex = html_lib.escape(tex, quote=True)
    offline_mml = _latex_to_offline_mathml(tex, display=display)
    inner_html = offline_mml if offline_mml is not None else html_lib.escape(tex or raw_math)
    cls = "omml-display" if display else "omml-inline"
    mode = "display" if display else "inline"
    has_mml = "1" if offline_mml is not None else "0"
    return (
        f'<span class="{cls}" dir="ltr" data-math-mode="{mode}" '
        f'data-has-mml="{has_mml}" data-tex="{safe_tex}">{inner_html}</span>'
    )


def _format_inline_html(text: str, _depth: int = 0) -> str:
    """
    Recursively render inline code, inline math (even inside **bold** / *italic*),
    bold-italic, bold, and italic as escaped HTML.
    """
    if not text:
        return ""
    if _depth > 4:
        return html_lib.escape(text)
    out: List[str] = []
    pos = 0
    for m in _INLINE_TOKEN_RE.finditer(text):
        if m.start() > pos:
            out.append(html_lib.escape(text[pos:m.start()]))
        tok = m.group(0)
        if tok.startswith("`") and tok.endswith("`") and len(tok) >= 2:
            out.append(f'<code class="inline-code" dir="ltr">{html_lib.escape(tok[1:-1])}</code>')
        elif (
            (tok.startswith(r"\\(") and tok.endswith(r"\\)"))
            or (tok.startswith(r"\(") and tok.endswith(r"\)"))
            or (tok.startswith("$") and tok.endswith("$") and len(tok) >= 2)
        ):
            out.append(_render_math_span(tok, display=False))
        elif tok.startswith("***") and tok.endswith("***") and len(tok) > 6:
            inner = _format_inline_html(tok[3:-3], _depth + 1)
            out.append(f"<strong><em>{inner}</em></strong>")
        elif tok.startswith("**") and tok.endswith("**") and len(tok) > 4:
            inner = _format_inline_html(tok[2:-2], _depth + 1)
            out.append(f"<strong>{inner}</strong>")
        elif tok.startswith("*") and tok.endswith("*") and len(tok) > 2:
            inner = _format_inline_html(tok[1:-1], _depth + 1)
            out.append(f"<em>{inner}</em>")
        else:
            out.append(html_lib.escape(tok))
        pos = m.end()
    if pos < len(text):
        out.append(html_lib.escape(text[pos:]))
    return "".join(out)


def _fallback_preview_html(content: str, font_fa: str = "B Nazanin") -> str:
    """
    Safe, pure-HTML fallback preview renderer (zero <style> injection — BUG-03)
    with full support for CommonMark fences, multi-line display math, LaTeX math
    environments, Markdown tables, ordered/unordered lists, HRs, blockquotes,
    headings, and inline formatting (BUG-05).
    """
    _ = font_fa  # Applied safely via JS CSSOM on #word-page (never injected into <style>)
    lines = (content or "").replace("\r\n", "\n").replace("\r", "\n").split("\n")
    if not (content or "").strip():
        return (
            '<div class="doc-empty">محیط پیش‌نمایش سند آماده است؛ با تایپ در ویرایشگر یا انتخاب از «المان‌های آماده»، '
            "خروجی هماهنگ با Word بلافاصله در این برگه رندر می‌شود.</div>"
        )

    parts: List[str] = []
    i = 0
    n = len(lines)
    math_closers: dict[str, list[int]] = {}

    def next_math_closer(delimiter: str, after: int) -> int:
        if delimiter not in math_closers:
            math_closers[delimiter] = [
                idx for idx, line in enumerate(lines) if line.rstrip().endswith(delimiter)
            ]
        positions = math_closers[delimiter]
        at = bisect_right(positions, after)
        return positions[at] if at < len(positions) else -1

    while i < n:
        raw_line = lines[i]
        s = raw_line.strip()
        line_no = i + 1

        if not s:
            i += 1
            continue

        # 1. CommonMark fenced code block (``` or ~~~, matching char & >= length)
        m_fence = _FENCE_OPEN_RE.match(raw_line)
        if m_fence:
            f_str = m_fence.group(1)
            f_info = m_fence.group(2).strip()
            f_char = f_str[0]
            f_len = len(f_str)
            if not (f_char == "`" and "`" in f_info):
                fence_lang = f_info.split()[0] if f_info else "code"
                fence_start = line_no
                close_re = re.compile(rf"^ {{0,3}}{re.escape(f_char)}{{{f_len},}}\s*$")
                fence_lines: List[str] = []
                i += 1
                closed = False
                while i < n:
                    if close_re.match(lines[i]):
                        closed = True
                        end_line = i + 1
                        i += 1
                        break
                    fence_lines.append(lines[i])
                    i += 1
                if not closed:
                    end_line = n
                code_body = html_lib.escape("\n".join(fence_lines))
                safe_lang = html_lib.escape(fence_lang)
                badge_txt = safe_lang if closed else f"{safe_lang} (بسته‌نشده)"
                meta_txt = f"خطوط {fence_start} تا {end_line}" if closed else f"خط {fence_start}"
                parts.append(
                    f'<div class="doc-visual-card" data-line="{fence_start}" '
                    f'data-line-start="{fence_start}" data-line-end="{end_line}">'
                    f'<div class="vc-head"><span class="vc-badge">{badge_txt}</span>'
                    f'<span class="vc-meta">{meta_txt}</span></div>'
                    f'<pre class="vc-code" dir="ltr">{code_body}</pre></div>'
                )
                continue

        # 2. Multi-line & single-line display math: \[ ... \], $$ ... $$, \begin{align|equation|...}
        m_env = _MATH_ENV_BEGIN_RE.match(s)
        if m_env:
            env_full = f"{m_env.group('env')}{m_env.group('star')}"
            end_tok = f"\\end{{{env_full}}}"
            start_ln = line_no
            math_lines = [raw_line]
            j = i + 1
            if end_tok not in raw_line:
                while j < n:
                    math_lines.append(lines[j])
                    if end_tok in lines[j]:
                        j += 1
                        break
                    j += 1
            end_ln = j
            math_raw = "\n".join(math_lines).strip()
            parts.append(
                f'<div class="doc-math-block" dir="ltr" data-line="{start_ln}" '
                f'data-line-start="{start_ln}" data-line-end="{end_ln}">'
                f'{_render_math_span(math_raw, display=True)}</div>'
            )
            i = j
            continue

        if s.startswith(r"\\[") or s.startswith(r"\["):
            is_dbl = s.startswith(r"\\[")
            close_tok = r"\\]" if is_dbl else r"\]"
            min_len = 6 if is_dbl else 4
            start_ln = line_no
            if len(s) > min_len and s.endswith(close_tok):
                parts.append(
                    f'<div class="doc-math-block" dir="ltr" data-line="{start_ln}" '
                    f'data-line-start="{start_ln}" data-line-end="{start_ln}">'
                    f'{_render_math_span(s, display=True)}</div>'
                )
                i += 1
                continue
            close_idx = next_math_closer(close_tok, i)
            if close_idx != -1:
                end_ln = close_idx + 1
                math_raw = "\n".join(lines[i:close_idx + 1]).strip()
                parts.append(
                    f'<div class="doc-math-block" dir="ltr" data-line="{start_ln}" '
                    f'data-line-start="{start_ln}" data-line-end="{end_ln}">'
                    f'{_render_math_span(math_raw, display=True)}</div>'
                )
                i = close_idx + 1
                continue

        if s.startswith("$$"):
            start_ln = line_no
            if len(s) > 4 and s.endswith("$$"):
                parts.append(
                    f'<div class="doc-math-block" dir="ltr" data-line="{start_ln}" '
                    f'data-line-start="{start_ln}" data-line-end="{start_ln}">'
                    f'{_render_math_span(s, display=True)}</div>'
                )
                i += 1
                continue
            if s == "$$" or (len(s) > 2 and "$$" not in s[2:]):
                close_idx = next_math_closer("$$", i)
                if close_idx != -1:
                    end_ln = close_idx + 1
                    math_raw = "\n".join(lines[i:close_idx + 1]).strip()
                    parts.append(
                        f'<div class="doc-math-block" dir="ltr" data-line="{start_ln}" '
                        f'data-line-start="{start_ln}" data-line-end="{end_ln}">'
                        f'{_render_math_span(math_raw, display=True)}</div>'
                    )
                    i = close_idx + 1
                    continue

        # 3. Markdown Table
        if _is_table_line(s):
            start_ln = line_no
            raw_rows: List[List[str]] = []
            while i < n and _is_table_line(lines[i].strip()):
                cells = _split_table_row(lines[i])
                if not _is_sep_row(cells):
                    raw_rows.append(cells)
                i += 1
            end_ln = i
            if raw_rows and any(any(c for c in r) for r in raw_rows):
                cols = max(len(r) for r in raw_rows)
                t_parts = [
                    f'<div class="doc-table-wrap" dir="rtl" data-line="{start_ln}" '
                    f'data-line-start="{start_ln}" data-line-end="{end_ln}">'
                    '<table class="doc-table" dir="rtl"><thead><tr>'
                ]
                header = raw_rows[0]
                for c_idx in range(cols):
                    val = header[c_idx] if c_idx < len(header) else ""
                    t_parts.append(f"<th>{_format_inline_html(val)}</th>")
                t_parts.append("</tr></thead><tbody>")
                for row in raw_rows[1:]:
                    t_parts.append("<tr>")
                    for c_idx in range(cols):
                        val = row[c_idx] if c_idx < len(row) else ""
                        t_parts.append(f"<td>{_format_inline_html(val)}</td>")
                    t_parts.append("</tr>")
                t_parts.append("</tbody></table></div>")
                parts.append("".join(t_parts))
            continue

        # 4. Horizontal Rule
        if _HR_RE.match(s):
            parts.append(
                f'<hr class="doc-hr" data-line="{line_no}" '
                f'data-line-start="{line_no}" data-line-end="{line_no}">'
            )
            i += 1
            continue

        # 5. Headings (# .. ####)
        if s.startswith("#") and (len(s) > 1 and (s.lstrip("#").startswith(" ") or s.lstrip("#") == "")):
            hashes = len(s) - len(s.lstrip("#"))
            lvl = max(1, min(4, hashes))
            title_raw = s[hashes:].strip() or s
            d = _detect_dir(title_raw)
            parts.append(
                f'<h{lvl} class="doc-h doc-h{lvl}" dir="{d}" data-line="{line_no}" '
                f'data-line-start="{line_no}" data-line-end="{line_no}">'
                f'{_format_inline_html(title_raw)}</h{lvl}>'
            )
            i += 1
            continue

        # 6. Blockquote
        if s.startswith(">"):
            start_ln = line_no
            q_lines: List[str] = []
            while i < n and lines[i].strip().startswith(">"):
                q_lines.append(lines[i].strip().lstrip(">").strip())
                i += 1
            end_ln = i
            q_raw = " ".join(q_lines)
            d = _detect_dir(q_raw)
            parts.append(
                f'<blockquote class="doc-quote" dir="{d}" data-line="{start_ln}" '
                f'data-line-start="{start_ln}" data-line-end="{end_ln}">'
                f'{_format_inline_html(q_raw)}</blockquote>'
            )
            continue

        # 7. Unordered List
        if _UL_RE.match(s):
            start_ln = line_no
            items: List[str] = []
            d = _detect_dir(s)
            while i < n:
                m_ul = _UL_RE.match(lines[i].strip())
                if not m_ul:
                    break
                cur_ln = i + 1
                item_txt = m_ul.group(1).strip()
                items.append(
                    f'<li data-line="{cur_ln}" data-line-start="{cur_ln}" data-line-end="{cur_ln}">'
                    f'{_format_inline_html(item_txt)}</li>'
                )
                i += 1
            end_ln = i
            parts.append(
                f'<ul class="doc-list" dir="{d}" data-line="{start_ln}" '
                f'data-line-start="{start_ln}" data-line-end="{end_ln}">'
                + "".join(items)
                + "</ul>"
            )
            continue

        # 8. Ordered List
        if _OL_RE.match(s):
            start_ln = line_no
            items = []
            d = _detect_dir(s)
            while i < n:
                m_ol = _OL_RE.match(lines[i].strip())
                if not m_ol:
                    break
                cur_ln = i + 1
                item_txt = m_ol.group(1).strip()
                items.append(
                    f'<li data-line="{cur_ln}" data-line-start="{cur_ln}" data-line-end="{cur_ln}">'
                    f'{_format_inline_html(item_txt)}</li>'
                )
                i += 1
            end_ln = i
            parts.append(
                f'<ol class="doc-list" dir="{d}" data-line="{start_ln}" '
                f'data-line-start="{start_ln}" data-line-end="{end_ln}">'
                + "".join(items)
                + "</ol>"
            )
            continue

        # 9. Normal Paragraph
        d = _detect_dir(s)
        parts.append(
            f'<p class="doc-p" dir="{d}" data-line="{line_no}" '
            f'data-line-start="{line_no}" data-line-end="{line_no}">'
            f'{_format_inline_html(s)}</p>'
        )
        i += 1

    return "\n".join(parts)


# ---------------------------------------------------------------------------
# OS Clipboard & Native Close Confirmation Helpers (BUG-07 & BUG-11)
# ---------------------------------------------------------------------------

def _os_copy_to_clipboard(text: str) -> bool:
    """Cross-platform native clipboard helper for opaque PyWebView html= origins."""
    if not isinstance(text, str):
        return False
    try:
        if sys.platform.startswith("win"):
            proc = subprocess.run(
                ["clip"],
                input=text.encode("utf-16le"),
                check=False,
                timeout=3,
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
            )
            if proc.returncode == 0:
                return True
        elif sys.platform == "darwin":
            proc = subprocess.run(["pbcopy"], input=text.encode("utf-8"), check=False, timeout=3)
            if proc.returncode == 0:
                return True
        else:
            commands = (["wl-copy"], ["xclip", "-selection", "clipboard"], ["xsel", "--clipboard", "--input"])
            for cmd in commands:
                try:
                    proc = subprocess.run(cmd, input=text.encode("utf-8"), check=False, timeout=3)
                    if proc.returncode == 0:
                        return True
                except (FileNotFoundError, subprocess.TimeoutExpired):
                    continue
    except Exception:
        log.exception("_os_copy_to_clipboard subprocess failed")

    return False


def _confirm_close_if_dirty(api: "ApiCore", window: Any = None) -> bool:
    """
    Safe close confirmation (BUG-07):
      - Returns True immediately if not dirty.
      - Uses native Windows MessageBoxW to avoid WebView2 evaluate_js/confirm deadlocks.
      - On fallback JS evaluation, treats None as True (fail-open) so the user is never trapped.
    """
    try:
        if not api.is_dirty():
            return True

        if sys.platform.startswith("win"):
            try:
                MB_YESNO = 0x00000004
                MB_ICONWARNING = 0x00000030
                MB_DEFBUTTON2 = 0x00000100
                IDYES = 6
                res = ctypes.windll.user32.MessageBoxW(  # type: ignore[attr-defined]
                    0,
                    "تغییرات ذخیره‌نشده دارید. آیا مطمئن هستید که می‌خواهید برنامه بسته شود؟",
                    "Sarv Studio — تأیید خروج",
                    MB_YESNO | MB_ICONWARNING | MB_DEFBUTTON2,
                )
                if res:
                    return res == IDYES
            except Exception:
                log.exception("native MessageBoxW close confirmation failed")

        if window is not None:
            ok = window.evaluate_js("window.mcwConfirmClose ? window.mcwConfirmClose() : true")
            if ok is None:
                return True  # Fail-open: never trap the window open!
            return bool(ok)
    except Exception:
        log.exception("closing check")
    return True


# ---------------------------------------------------------------------------
# Backend Service Layer (ApiCore & Desktop Api)
# ---------------------------------------------------------------------------

class ApiCore:
    def __init__(self):
        self._lock = threading.Lock()
        self._task: Optional[dict] = None
        self._completed_tasks: OrderedDict[str, dict] = OrderedDict()
        self._generated: set = set()
        self._dirty = False
        self._caps_cache = None
        # Instance-scoped preview cache protected by self._lock (fixes BUG-09)
        self._preview_cache: OrderedDict[tuple[str, bytes], dict] = OrderedDict()
        self._preview_cache_max = 32
        self._preview_entry_max_bytes = 512 * 1024

    def get_capabilities(self):
        if self._caps_cache is None:
            try:
                self._caps_cache = get_capabilities()
            except Exception:
                log.exception("get_capabilities")
                return {"version": APP_VERSION, "renderers": {}}
        return self._caps_cache

    def check_fonts(self, names):
        if isinstance(names, str):
            names = [names]
        if not isinstance(names, (list, tuple)):
            return []
        try:
            return check_fonts(names)
        except Exception:
            log.exception("check_fonts")
            return [{"name": str(n), "installed": None} for n in names]

    def copy_to_clipboard(self, text):
        """Python-side clipboard bridge for PyWebView opaque origins (BUG-11)."""
        ok = _os_copy_to_clipboard(str(text or ""))
        return {"success": ok}

    def get_default_folder(self):
        try:
            home = Path.home()
            cands = [
                home / "Documents" / "WordStudio",
                home / "WordStudio",
                home / "Desktop",
            ]
            for c in cands:
                try:
                    c.mkdir(parents=True, exist_ok=True)
                    probe = c / f".mcw_probe_{os.getpid()}_{uuid.uuid4().hex[:6]}"
                    probe.write_text("ok", encoding="utf-8")
                    probe.unlink()
                    return str(c.resolve())
                except OSError:
                    continue
            return str(Path.cwd().resolve())
        except Exception:
            return str(Path.cwd())

    def select_output_folder(self):
        return {
            "success": False,
            "error": "انتخاب پوشه در این حالت در دسترس نیست.",
        }

    def validate_document(self, content):
        try:
            return validate_document(content or "")
        except Exception:
            log.exception("validate_document")
            return {"issues": [{"type": "Validation", "error": "اعتبارسنجی سند ناموفق بود."}], "stats": {}}

    def render_circuit_preview(self, content, line):
        try:
            if not isinstance(content, str) or type(line) is not int or line < 1:
                return {"success": False, "error": "خط یا محتوای بلوک مدار نامعتبر است"}
            return word_engine.render_circuit_preview(content, line)
        except Exception as exc:
            return {"success": False, "error": str(exc)}

    def render_preview(self, content, font_fa="B Nazanin", force=False):
        if not isinstance(content, str) and content is not None:
            return {"success": False, "html": "", "stats": {}, "issues": []}

        text = content or ""
        font = font_fa if isinstance(font_fa, str) and font_fa else "B Nazanin"
        digest = hashlib.sha256(text.encode("utf-8", "surrogatepass")).digest()
        cache_key = (font, digest)
        if not force:
            with self._lock:
                cached = self._preview_cache.get(cache_key)
                if cached is not None:
                    self._preview_cache.move_to_end(cache_key)
                    return cached

        try:
            out = word_engine.render_preview_html(text, font_fa=font)
            if isinstance(out, str):
                out = {"html": out, **self.validate_document(text)}
            if (
                isinstance(out, dict)
                and out.get("success", True)
                and isinstance(out.get("html"), str)
            ):
                result = {
                    "success": True,
                    "html": out["html"],
                    "stats": out.get("stats") or {},
                    "issues": out.get("issues") or [],
                }
                if sys.getsizeof(result["html"]) <= self._preview_entry_max_bytes:
                    with self._lock:
                        self._preview_cache[cache_key] = result
                        self._preview_cache.move_to_end(cache_key)
                        if len(self._preview_cache) > self._preview_cache_max:
                            self._preview_cache.popitem(last=False)
                return result
        except Exception:
            log.exception("render_preview_html in word_engine failed; falling back")

        val = self.validate_document(text)
        try:
            return {
                "success": True,
                "html": _fallback_preview_html(text, font),
                "stats": val.get("stats", {}),
                "issues": val.get("issues", []),
                "fallback": True,
            }
        except Exception:
            log.exception("render_preview fallback failed")
            return {
                "success": False,
                "html": '<div class="doc-empty">خطا در رندر پیش‌نمایش.</div>',
                "stats": val.get("stats", {}),
                "issues": val.get("issues", []),
            }

    def _output_target(self, folder, filename):
        clean, problems = sanitize_filename(filename or "")
        destination = Path(folder.strip()).expanduser().resolve() if folder.strip() else None
        ok, message = validate_output_folder(str(destination) if destination else "")
        if not ok or destination is None:
            return None, clean, problems, message
        target = destination / clean
        if target.is_symlink() or (target.exists() and not target.is_file()):
            return None, clean, problems, "مسیر مقصد باید یک فایل عادی باشد."
        return target, clean, problems, ""

    def check_target(self, folder, filename):
        try:
            target, clean, problems, message = self._output_target(folder or "", filename)
            return {
                "valid": target is not None,
                "sanitized": clean,
                "exists": target is not None and target.exists(),
                "problems": problems,
                "folder_error": message,
            }
        except Exception as e:
            log.exception("check_target")
            return {
                "valid": False,
                "sanitized": "",
                "exists": False,
                "problems": [str(e)],
                "folder_error": str(e),
            }

    def start_generation(self, params):
        if not isinstance(params, dict):
            return {"started": False, "error": "تنظیمات تولید سند معتبر نیست."}
        params = dict(params)
        content = params.get("content")
        if not isinstance(content, str) or not content.strip():
            return {"started": False, "error": "متن سند خالی است یا معتبر نیست."}
        folder = params.get("folder")
        font = params.get("font_fa") or "B Nazanin"
        overwrite = params.get("overwrite", True)
        if (
            (folder is not None and not isinstance(folder, str))
            or not isinstance(font, str)
            or not isinstance(overwrite, bool)
        ):
            return {"started": False, "error": "تنظیمات تولید سند معتبر نیست."}

        with self._lock:
            if self._task is not None:
                return {
                    "started": False,
                    "error": "یک عملیات تولید هم‌اکنون در حال اجراست؛ لطفاً صبر کنید.",
                }
            task_id = uuid.uuid4().hex[:10]
            self._task = {
                "id": task_id,
                "state": "running",
                "percent": 0,
                "message": "آماده‌سازی…",
                "result": None,
            }

        def _cb(pct, msg):
            with self._lock:
                if self._task and self._task["id"] == task_id:
                    self._task["percent"] = max(0, min(100, int(pct or 0)))
                    self._task["message"] = str(msg or "")

        def _run():
            try:
                target, _, problems, message = self._output_target(
                    folder or self.get_default_folder(), params.get("filename")
                )
                if target is None:
                    res = {"success": False, "error": message}
                else:
                    res = build_word_document(
                        content, str(target), font_fa=font,
                        overwrite=overwrite, progress_cb=_cb,
                    )
                if res.get("success") and res.get("filepath"):
                    if problems:
                        res["warnings"] = [*problems, *res.get("warnings", [])]
                    resolved_fp = str(Path(res["filepath"]).resolve())
                    res["filepath"] = resolved_fp
                    with self._lock:
                        self._generated.add(resolved_fp)
            except Exception as e:
                log.exception("generation crashed")
                log_hint = str(LOG_PATH) if LOG_PATH else "mcw_app.log"
                res = {
                    "success": False,
                    "error": f"خطای داخلی: {e}",
                    "error_hint": f"جزئیات فنی در فایل {log_hint} ثبت شد.",
                }
            with self._lock:
                if self._task and self._task["id"] == task_id:
                    self._task["state"] = "done"
                    self._task["percent"] = 100
                    self._task["message"] = "پایان"
                    self._task["result"] = res
                    self._completed_tasks[task_id] = self._task
                    if len(self._completed_tasks) > 16:
                        self._completed_tasks.popitem(last=False)
                    self._task = None

        try:
            threading.Thread(target=_run, daemon=True, name=f"mcw-gen-{task_id}").start()
        except RuntimeError:
            log.exception("generation worker did not start")
            with self._lock:
                self._task = None
            return {"started": False, "error": "شروع پردازش ناموفق بود؛ دوباره تلاش کنید."}
        return {"started": True, "task_id": task_id}

    def poll_generation(self, task_id):
        with self._lock:
            t = self._task
            if not t or t["id"] != task_id:
                t = self._completed_tasks.get(task_id) if isinstance(task_id, str) else None
            if not t:
                return {"state": "unknown", "percent": 0, "message": "", "result": None}
            snap = {
                "state": t["state"],
                "percent": t["percent"],
                "message": t["message"],
                "result": t["result"] if t["state"] == "done" else None,
            }
        return snap

    def open_file(self, filepath):
        try:
            if not filepath:
                return {"success": False, "error": "مسیر فایل مشخص نشده است."}
            p = Path(filepath).resolve()
            if not p.is_file():
                return {
                    "success": False,
                    "error": "فایل پیدا نشد (شاید جابه‌جا یا حذف شده است).",
                }
            with self._lock:
                allowed = str(p) in self._generated
            if not allowed:
                return {
                    "success": False,
                    "error": "برای امنیت، فقط فایل‌های تولیدشدهٔ همین اجرا باز می‌شوند.",
                }
            if sys.platform.startswith("win"):
                os.startfile(str(p))  # type: ignore[attr-defined]
            else:
                launcher = "open" if sys.platform == "darwin" else "xdg-open"
                process = subprocess.Popen([launcher, str(p)])
                try:
                    if process.wait(timeout=0.5) != 0:
                        return {"success": False, "error": "سیستم نتوانست فایل را با برنامهٔ پیش‌فرض باز کند."}
                except subprocess.TimeoutExpired:
                    pass  # Some desktop launchers remain active while the document is open.
            return {"success": True}
        except FileNotFoundError:
            return {
                "success": False,
                "error": "برنامه‌ای برای باز کردن .docx پیدا نشد (آیا Word یا LibreOffice نصب است؟).",
            }
        except Exception as e:
            log.exception("open_file")
            return {"success": False, "error": f"باز کردن فایل ناموفق بود: {e}"}

    def set_dirty(self, flag):
        with self._lock:
            self._dirty = bool(flag)
        return True

    def is_dirty(self):
        with self._lock:
            return self._dirty


class Api(ApiCore):
    def __init__(self, window=None):
        super().__init__()
        self._window = window

    def bind_window(self, window):
        self._window = window

    def select_output_folder(self):
        if not (_HAS_WEBVIEW and self._window is not None):
            return super().select_output_folder()
        try:
            dialog = webview.FileDialog.FOLDER if hasattr(webview, "FileDialog") else webview.FOLDER_DIALOG
            res = self._window.create_file_dialog(dialog)
            if res:
                path = res[0] if isinstance(res, (list, tuple)) else res
                resolved_path = str(Path(str(path)).resolve())
                ok, msg = validate_output_folder(resolved_path)
                if ok:
                    return {"success": True, "path": resolved_path}
                return {"success": False, "error": msg}
            return {"success": False, "cancelled": True}
        except Exception as e:
            log.exception("select_output_folder")
            return {"success": False, "error": str(e)}

    def save_pcb(self, board):
        if not (_HAS_WEBVIEW and self._window is not None):
            return {"success": False, "error": "پنجرهٔ ذخیره در دسترس نیست"}
        if not isinstance(board, str) or not board.startswith("(kicad_pcb ") or len(board) > 2_000_000:
            return {"success": False, "error": "دادهٔ برد KiCad نامعتبر است"}
        try:
            dialog = webview.FileDialog.SAVE if hasattr(webview, "FileDialog") else webview.SAVE_DIALOG
            result = self._window.create_file_dialog(dialog, save_filename="circuit.kicad_pcb",
                                                     file_types=("KiCad PCB (*.kicad_pcb)",))
            if not result:
                return {"success": False, "cancelled": True}
            path = Path(result[0] if isinstance(result, (tuple, list)) else result)
            if not path.suffix:
                path = path.with_suffix(".kicad_pcb")
                if path.exists():
                    return {"success": False, "error": "فایل وجود دارد؛ نام کامل آن را در پنجرهٔ ذخیره انتخاب کنید"}
            elif path.suffix.casefold() != ".kicad_pcb":
                return {"success": False, "error": "پسوند فایل برد باید .kicad_pcb باشد"}
            with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as file:
                temp = Path(file.name)
                try:
                    file.write(board)
                    file.close()
                    os.replace(temp, path)
                finally:
                    temp.unlink(missing_ok=True)
            return {"success": True, "filepath": str(path)}
        except Exception as exc:
            return {"success": False, "error": str(exc)}


# ---------------------------------------------------------------------------
# Embedded Frontend UI (Hardened HTML / CSS / JS)
# ---------------------------------------------------------------------------

HTML_UI = r"""<!DOCTYPE html>
<html lang="fa" dir="rtl" data-theme="light">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Sarv Studio — سرو</title>
<script>
/* Pre-paint theme hydration (eliminates Dark/SoftBlue flash — BUG-12) */
(function(){
  try {
    var raw = localStorage.getItem("mcw.theme");
    var t = raw ? JSON.parse(raw) : "light";
    if (["light", "dark", "gray", "softblue"].indexOf(t) !== -1) {
      document.documentElement.setAttribute("data-theme", t);
    }
  } catch(e) {}
})();
</script>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Cinzel:wght@400..900&family=Cormorant+Garamond:ital,wght@1,400..700&family=Eczar:wght@400..800&family=Vazirmatn:wght@400;500;700&display=swap" rel="stylesheet">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css" crossorigin="anonymous">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js" crossorigin="anonymous"></script>
<style>
.cormorant-garamond-motto {
  font-family: "Cormorant Garamond", serif;
  font-optical-sizing: auto;
  font-weight: 600;
  font-style: italic;
}
.cinzel-brand {
  font-family: "Cinzel", serif;
  font-optical-sizing: auto;
  font-weight: 700;
  font-style: normal;
}
.eczar-ui {
  font-family: "Eczar", "Vazirmatn", Tahoma, serif;
  font-optical-sizing: auto;
  font-weight: 500;
  font-style: normal;
}

/* ================= ۱. حالت روشن (Light) ================= */
:root, [data-theme="light"] {
  --bg: #f1f5f9;
  --bg-elev: #f8fafc;
  --card: #ffffff;
  --card-hover: #f8fafc;
  --primary: #2563eb;
  --primary-d: #1d4ed8;
  --primary-glow: rgba(37, 99, 235, 0.18);
  --teal: #0f766e;
  --ink: #0f172a;
  --ink-soft: #334155;
  --line: #e2e8f0;
  --line-d: #cbd5e1;
  --ok: #166534;
  --ok-bg: #dcfce7;
  --warn: #9a3412;
  --warn-bg: #ffedd5;
  --err: #991b1b;
  --err-bg: #fee2e2;
  --info: #1e3a8a;
  --info-bg: #dbeafe;
  --muted: #64748b;
  --doc-bg: #ffffff;
  --doc-ink: #111827;
  --viewport-bg: #e2e8f0;
  --shadow: 0 4px 18px rgba(15, 23, 42, 0.06);
  --doc-font: "B Nazanin", Tahoma, serif;
}

/* ================= ۲. حالت تاریک (Dark) ================= */
[data-theme="dark"] {
  --bg: #090d16;
  --bg-elev: #0f172a;
  --card: #141e30;
  --card-hover: #1e293b;
  --primary: #3b82f6;
  --primary-d: #60a5fa;
  --primary-glow: rgba(59, 130, 246, 0.25);
  --teal: #14b8a6;
  --ink: #f1f5f9;
  --ink-soft: #cbd5e1;
  --line: #1e293b;
  --line-d: #334155;
  --ok: #4ade80;
  --ok-bg: rgba(22, 101, 52, 0.35);
  --warn: #fb923c;
  --warn-bg: rgba(154, 52, 18, 0.35);
  --err: #f87171;
  --err-bg: rgba(153, 27, 27, 0.35);
  --info: #93c5fd;
  --info-bg: rgba(30, 58, 138, 0.45);
  --muted: #94a3b8;
  --doc-bg: #ffffff;
  --doc-ink: #111827;
  --viewport-bg: #0b1120;
  --shadow: 0 6px 24px rgba(0, 0, 0, 0.45);
}

/* ================= ۳. حالت خاکستری (Gray) ================= */
[data-theme="gray"] {
  --bg: #d4d8dd;
  --bg-elev: #e5e7eb;
  --card: #f3f4f6;
  --card-hover: #e5e7eb;
  --primary: #374151;
  --primary-d: #1f2937;
  --primary-glow: rgba(55, 65, 81, 0.2);
  --teal: #0f766e;
  --ink: #111827;
  --ink-soft: #374151;
  --line: #cbd5e1;
  --line-d: #9ca3af;
  --ok: #166534;
  --ok-bg: #dcfce7;
  --warn: #9a3412;
  --warn-bg: #ffedd5;
  --err: #991b1b;
  --err-bg: #fee2e2;
  --info: #1f2937;
  --info-bg: #e5e7eb;
  --muted: #4b5563;
  --doc-bg: #ffffff;
  --doc-ink: #111827;
  --viewport-bg: #c7cdd4;
  --shadow: 0 4px 16px rgba(17, 24, 39, 0.08);
}

/* ================= ۴. حالت آبی تیره و ملایم (Soft Blue) ================= */
[data-theme="softblue"] {
  --bg: #0f1b33;
  --bg-elev: #162647;
  --card: #1b2e54;
  --card-hover: #233b6b;
  --primary: #60a5fa;
  --primary-d: #93c5fd;
  --primary-glow: rgba(96, 165, 250, 0.25);
  --teal: #2dd4bf;
  --ink: #eff6ff;
  --ink-soft: #dbeafe;
  --line: #264073;
  --line-d: #345494;
  --ok: #86efac;
  --ok-bg: rgba(20, 83, 45, 0.45);
  --warn: #fdba74;
  --warn-bg: rgba(124, 45, 18, 0.45);
  --err: #fca5a5;
  --err-bg: rgba(127, 29, 29, 0.45);
  --info: #bfdbfe;
  --info-bg: rgba(37, 99, 235, 0.35);
  --muted: #93c5fd;
  --doc-bg: #ffffff;
  --doc-ink: #0f172a;
  --viewport-bg: #12203d;
  --shadow: 0 6px 24px rgba(7, 14, 28, 0.5);
}

* { box-sizing: border-box; }
html, body { height: 100%; margin: 0; }
body {
  padding: 10px 14px 14px;
  background: var(--bg);
  color: var(--ink);
  font-family: "Eczar", "Vazirmatn", Tahoma, serif;
  font-size: 13.5px;
  display: flex;
  flex-direction: column;
  gap: 10px;
  min-width: 780px;
  overflow-y: auto;
  transition: background-color 0.25s ease, color 0.25s ease;
}
body.is-dragging, body.is-dragging * { cursor: col-resize !important; user-select: none !important; }

.card {
  background: var(--card);
  border: 1px solid var(--line);
  border-radius: 14px;
  padding: 10px 14px;
  box-shadow: var(--shadow);
  transition: background-color 0.25s ease, border-color 0.25s ease, box-shadow 0.25s ease;
}

/* ================= هدر ۳بخشی Grid بدون هم‌پوشانی (BUG-14) ================= */
header.card {
  display: grid;
  grid-template-columns: 1fr auto 1fr;
  align-items: center;
  gap: 12px;
  padding: 8px 18px;
  min-height: 62px;
  flex: 0 0 auto;
}
.header-brand {
  display: flex;
  align-items: center;
  gap: 12px;
  justify-self: start;
  min-width: 0;
}
.sarv-logo-wrap {
  width: 44px;
  height: 44px;
  border-radius: 12px;
  background: linear-gradient(135deg, var(--primary), var(--teal));
  display: flex;
  align-items: center;
  justify-content: center;
  box-shadow: 0 4px 12px var(--primary-glow);
  flex: 0 0 auto;
  transition: transform 0.2s ease;
}
.sarv-logo-wrap:hover { transform: translateY(-1px) scale(1.03); }
.sarv-logo-svg { width: 30px; height: 30px; fill: #ffffff; }
.brand-titles { display: flex; flex-direction: column; min-width: 0; }
.brand-titles h1 {
  font-family: "Cinzel", serif;
  font-size: 18px;
  font-weight: 700;
  margin: 0;
  color: var(--ink);
  letter-spacing: 0.8px;
  white-space: nowrap;
}
.brand-titles .brand-fa {
  font-size: 11.5px;
  color: var(--muted);
  margin-top: 1px;
  white-space: nowrap;
  overflow: hidden;
  text-overflow: ellipsis;
}

.header-center {
  text-align: center;
  justify-self: center;
  pointer-events: none;
}
.header-center .motto-en {
  font-family: "Cormorant Garamond", serif;
  font-style: italic;
  font-weight: 600;
  font-size: 21px;
  color: var(--primary);
  letter-spacing: 0.6px;
  line-height: 1.15;
  white-space: nowrap;
}
.header-center .motto-fa {
  font-size: 11px;
  color: var(--muted);
  margin-top: 2px;
}
@media (max-width: 960px) {
  header.card { grid-template-columns: 1fr auto; }
  .header-center { display: none; }
}

.header-controls {
  display: flex;
  align-items: center;
  gap: 10px;
  justify-self: end;
}
.theme-dropdown { position: relative; display: inline-block; }
.theme-btn-circle {
  width: 42px;
  height: 42px;
  border-radius: 50%;
  background: var(--bg-elev);
  color: var(--ink);
  border: 2px solid var(--primary);
  cursor: pointer;
  display: flex;
  align-items: center;
  justify-content: center;
  box-shadow: 0 3px 10px var(--primary-glow);
  transition: transform 0.2s ease, background-color 0.2s ease, border-color 0.2s ease;
  position: relative;
}
.theme-btn-circle:hover {
  transform: scale(1.08) rotate(12deg);
  background: var(--info-bg);
}
.theme-btn-circle svg { width: 20px; height: 20px; fill: var(--primary); }
.theme-dot-indicator {
  position: absolute;
  bottom: -2px;
  right: -2px;
  width: 12px;
  height: 12px;
  border-radius: 50%;
  border: 2px solid var(--card);
  background: var(--primary);
}
.theme-dropdown-content {
  display: none;
  position: absolute;
  left: 0;
  top: 50px;
  background: var(--card);
  border: 1px solid var(--line-d);
  border-radius: 12px;
  box-shadow: 0 12px 32px rgba(0, 0, 0, 0.28);
  min-width: 215px;
  z-index: 120;
  padding: 6px;
}
.theme-dropdown.show .theme-dropdown-content {
  display: block;
  animation: popIn 0.16s ease-out;
}
@keyframes popIn {
  from { opacity: 0; transform: translateY(-6px) scale(0.97); }
  to { opacity: 1; transform: translateY(0) scale(1); }
}
.theme-menu-header {
  font-size: 11px;
  font-weight: bold;
  color: var(--muted);
  padding: 6px 10px 4px;
  border-bottom: 1px dashed var(--line);
  margin-bottom: 4px;
}
.theme-option {
  width: 100%;
  display: flex;
  align-items: center;
  gap: 10px;
  text-align: right;
  padding: 8px 10px;
  background: transparent;
  border: none;
  border-radius: 8px;
  color: var(--ink);
  font: inherit;
  font-size: 12.5px;
  cursor: pointer;
  transition: background 0.15s;
}
.theme-option:hover { background: var(--bg-elev); }
.theme-option.active {
  background: var(--info-bg);
  color: var(--info);
  font-weight: bold;
}
.swatch {
  width: 16px;
  height: 16px;
  border-radius: 50%;
  border: 1px solid rgba(128,128,128,0.4);
  flex: 0 0 16px;
}

/* ================= بخش تنظیمات سه‌گانه در یک ستون ================= */
.settings-card {
  flex: 0 0 auto;
  padding: 10px 16px;
}
.settings-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  margin-bottom: 8px;
  cursor: pointer;
  user-select: none;
}
.settings-header-title {
  font-size: 12.5px;
  font-weight: bold;
  color: var(--primary);
  display: flex;
  align-items: center;
  gap: 8px;
}
.settings-toggle-btn {
  background: var(--bg-elev);
  border: 1px solid var(--line-d);
  color: var(--muted);
  border-radius: 6px;
  padding: 2px 8px;
  font-size: 11px;
  cursor: pointer;
}
.settings-card.collapsed .settings-column { display: none; }
.settings-card.collapsed .settings-header { margin-bottom: 0; }

.settings-column {
  display: flex;
  flex-direction: column;
  gap: 8px;
}
.setting-item {
  display: flex;
  flex-direction: column;
  gap: 4px;
  padding: 8px 12px;
  background: var(--bg-elev);
  border: 1px solid var(--line);
  border-radius: 10px;
  transition: border-color 0.15s;
}
.setting-item:focus-within {
  border-color: var(--primary);
  box-shadow: 0 0 0 3px var(--primary-glow);
}
.setting-row-top {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
}
.setting-item label {
  font-weight: bold;
  font-size: 12.5px;
  color: var(--ink);
  display: flex;
  align-items: center;
  gap: 6px;
}
.setting-control-wrap {
  display: flex;
  align-items: center;
  gap: 8px;
  width: 100%;
}
.setting-control-wrap input[type=text],
.setting-control-wrap select {
  width: 100%;
  padding: 6px 10px;
  border: 1px solid var(--line-d);
  border-radius: 8px;
  font: inherit;
  font-size: 13px;
  background: var(--card);
  color: var(--ink);
  transition: border-color 0.15s;
}
.setting-control-wrap input:focus,
.setting-control-wrap select:focus {
  outline: none;
  border-color: var(--primary);
}
.folder-input {
  direction: ltr;
  text-align: left;
  font-family: Consolas, monospace !important;
  font-size: 12px !important;
}
.hint-badge { font-size: 11px; color: var(--muted); }
.hint-badge.err { color: var(--err); font-weight: bold; }
.hint-badge.warn { color: var(--warn); }
.hint-badge.ok { color: var(--ok); }

/* ================= دکمه‌ها و نوار ابزار ================= */
.btn {
  border: 1px solid var(--line-d);
  background: var(--card);
  color: var(--ink);
  border-radius: 8px;
  padding: 5px 11px;
  font: inherit;
  font-size: 12px;
  cursor: pointer;
  transition: all 0.15s ease;
  white-space: nowrap;
  display: inline-flex;
  align-items: center;
  gap: 5px;
}
.btn:hover:not(:disabled) {
  background: var(--bg-elev);
  border-color: var(--primary);
  color: var(--primary);
}
.btn.active {
  background: var(--info-bg);
  border-color: var(--primary);
  color: var(--info);
  font-weight: bold;
}
.btn:disabled { opacity: 0.45; cursor: not-allowed; }

.ready-elements-wrap { position: relative; display: inline-block; }
.btn-ready-elements {
  background: linear-gradient(135deg, var(--primary), var(--teal));
  color: #ffffff !important;
  border: none;
  padding: 6px 14px;
  border-radius: 9px;
  font-weight: bold;
  font-size: 12.5px;
  cursor: pointer;
  box-shadow: 0 3px 10px var(--primary-glow);
  display: inline-flex;
  align-items: center;
  gap: 6px;
}
.btn-ready-elements:hover { filter: brightness(1.08); transform: translateY(-1px); }
.ready-menu-panel {
  display: none;
  position: absolute;
  right: 0;
  top: 42px;
  width: 500px;
  max-width: 90vw;
  background: var(--card);
  border: 1px solid var(--line-d);
  border-radius: 14px;
  box-shadow: 0 16px 42px rgba(0, 0, 0, 0.32);
  padding: 12px;
  z-index: 110;
}
.ready-elements-wrap.open .ready-menu-panel {
  display: block;
  animation: popIn 0.16s ease-out;
}
.ready-search-box {
  width: 100%;
  padding: 7px 11px;
  border: 1px solid var(--line-d);
  border-radius: 8px;
  background: var(--bg-elev);
  color: var(--ink);
  font: inherit;
  font-size: 12px;
  margin-bottom: 10px;
}
.ready-search-box:focus { outline: none; border-color: var(--primary); }
.ready-grid {
  display: grid;
  grid-template-columns: repeat(2, 1fr);
  gap: 10px;
  max-height: 320px;
  overflow-y: auto;
}
.ready-empty-msg {
  display: none;
  grid-column: 1 / -1;
  text-align: center;
  padding: 18px 8px;
  font-size: 12px;
  color: var(--muted);
}
.ready-group {
  background: var(--bg-elev);
  border: 1px solid var(--line);
  border-radius: 10px;
  padding: 8px 10px;
}
.ready-group-title {
  font-size: 11.5px;
  font-weight: bold;
  color: var(--primary);
  margin-bottom: 6px;
  display: block;
  border-bottom: 1px dashed var(--line-d);
  padding-bottom: 3px;
}
.ready-group-btns { display: flex; flex-wrap: wrap; gap: 5px; }
.btn-item-insert {
  padding: 4px 9px;
  font-size: 11.5px;
  border-radius: 6px;
  background: var(--card);
  border: 1px solid var(--line-d);
  color: var(--ink);
  cursor: pointer;
  transition: all 0.12s;
}
.btn-item-insert:hover:not(:disabled) {
  background: var(--primary);
  color: #fff;
  border-color: var(--primary);
  transform: translateY(-1px);
}
.btn-item-insert.unsup::after { content: " ⚠"; color: var(--warn); }
.vc-render, .vc-save-pcb { padding: 3px 9px; font-size: 0.8rem; }
.vc-graphic { margin: 8px; }
.vc-graphic img { display: block; max-width: 100%; height: auto; margin: auto; }
.vc-graphic ul { color: var(--warn); padding-inline-start: 1.5rem; }


/* ================= محیط دوپنجره‌ای ================= */
.workspace-card {
  display: flex;
  flex-direction: column;
  gap: 8px;
  flex: 1 1 auto;
  min-height: 440px;
}
.workspace-bar {
  display: flex;
  align-items: center;
  justify-content: space-between;
  flex-wrap: wrap;
  gap: 8px;
  padding: 6px 10px;
  background: var(--bg-elev);
  border: 1px solid var(--line);
  border-radius: 10px;
}
.bar-group { display: flex; align-items: center; gap: 5px; flex-wrap: wrap; }
.quick-format-btns {
  display: inline-flex;
  align-items: center;
  gap: 3px;
  padding-inline-start: 6px;
  border-inline-start: 1px solid var(--line-d);
}
.btn-qf { padding: 3px 8px; font-size: 11.5px; font-family: Consolas, serif; border-radius: 6px; }

.split-workspace {
  display: flex;
  flex: 1;
  min-height: 360px;
  border: 1px solid var(--line-d);
  border-radius: 12px;
  overflow: hidden;
  background: var(--card);
  position: relative;
}
.split-workspace.mode-editor .pane-preview,
.split-workspace.mode-editor .split-gutter { display: none !important; }
.split-workspace.mode-editor .pane-editor { width: 100% !important; flex: 1 1 100% !important; }
.split-workspace.mode-preview .pane-editor,
.split-workspace.mode-preview .split-gutter { display: none !important; }
.split-workspace.mode-preview .pane-preview { width: 100% !important; flex: 1 1 100% !important; }

.pane { display: flex; flex-direction: column; min-width: 240px; height: 100%; overflow: hidden; }
.pane-editor { width: 50%; background: var(--card); flex: 0 0 auto; }
.pane-preview { flex: 1 1 0%; background: var(--viewport-bg); }

.pane-header {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 8px;
  padding: 6px 12px;
  background: var(--bg-elev);
  border-bottom: 1px solid var(--line-d);
  font-size: 11.5px;
  color: var(--ink-soft);
  user-select: none;
}
.pane-header .ph-title { font-weight: bold; display: flex; align-items: center; gap: 6px; }
.pane-header .dots { display: inline-flex; gap: 4px; margin-inline-end: 4px; }
.pane-header .dots i { width: 9px; height: 9px; border-radius: 50%; display: inline-block; }
.pane-header .dots i:nth-child(1) { background: #ef4444; }
.pane-header .dots i:nth-child(2) { background: #f59e0b; }
.pane-header .dots i:nth-child(3) { background: #22c55e; }
.pane-header .ph-meta { font-size: 11px; color: var(--muted); display: flex; align-items: center; gap: 6px; }

.split-gutter {
  width: 8px;
  background: var(--bg-elev);
  border-inline: 1px solid var(--line-d);
  cursor: col-resize;
  flex: 0 0 8px;
  display: flex;
  align-items: center;
  justify-content: center;
  transition: background 0.15s;
  user-select: none;
  z-index: 2;
}
.split-gutter:hover, .split-gutter.dragging { background: var(--primary); }
.split-gutter::after { content: "⋮"; color: var(--muted); font-size: 14px; font-weight: bold; }
.split-gutter:hover::after, .split-gutter.dragging::after { color: #ffffff; }

/* Exact pixel-locked 24px line-height & 1:1 row mapping (fixes BUG-04) */
.code-area { display: flex; flex: 1; min-height: 0; position: relative; overflow: hidden; direction: ltr; }
.line-nums {
  width: 46px;
  padding: 12px 6px 12px 4px;
  background: var(--bg-elev);
  border-right: 1px solid var(--line);
  color: var(--muted);
  font-family: Consolas, "Courier New", monospace;
  font-size: 12.5px;
  line-height: 24px;
  text-align: right;
  overflow: hidden;
  user-select: none;
  flex: 0 0 46px;
  white-space: pre;
}
textarea#editor {
  width: 100%;
  flex: 1;
  border: none;
  border-radius: 0;
  resize: none;
  padding: 12px 14px;
  font-family: Consolas, "Vazirmatn", Tahoma, monospace;
  font-size: 13.5px;
  line-height: 24px;
  white-space: pre;
  overflow-wrap: normal;
  background: var(--card);
  color: var(--ink);
  unicode-bidi: plaintext;
  outline: none;
  overflow: auto;
}

.pane-statusbar {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 8px;
  padding: 4px 12px;
  background: var(--bg-elev);
  border-top: 1px solid var(--line);
  font-size: 11px;
  color: var(--muted);
}

.preview-viewport {
  flex: 1;
  overflow: auto;
  padding: 20px;
  display: flex;
  justify-content: center;
  align-items: flex-start;
  position: relative;
}
.word-page {
  width: 100%;
  max-width: 760px;
  min-height: 100%;
  background: var(--doc-bg);
  color: var(--doc-ink);
  box-shadow: 0 6px 24px rgba(0, 0, 0, 0.18), 0 0 1px rgba(0, 0, 0, 0.25);
  border-radius: 4px;
  padding: 34px 42px;
  font-family: var(--doc-font), Tahoma, serif;
  font-size: 15px;
  line-height: 1.85;
  flex: 0 0 auto;
}
.word-page .doc-empty { color: #64748b; text-align: center; padding: 60px 20px; font-family: "Vazirmatn", Tahoma, sans-serif; font-size: 13px; }
.word-page .doc-h { color: #0f172a; font-weight: bold; margin: 18px 0 8px; line-height: 1.4; border-bottom: 1px solid #e2e8f0; padding-bottom: 4px; }
.word-page .doc-h1 { font-size: 22px; color: #1e3a8a; border-bottom: 2px solid #cbd5e1; }
.word-page .doc-h2 { font-size: 18.5px; color: #1e40af; }
.word-page .doc-h3 { font-size: 16px; color: #1d4ed8; }
.word-page .doc-h4 { font-size: 14.5px; color: #334155; }
.word-page .doc-p { margin: 0 0 12px; text-align: justify; }
.word-page .doc-quote {
  margin: 12px 0; padding: 8px 16px; border-inline-start: 3.5px solid #64748b;
  background: #f8fafc; color: #475569; font-style: italic; border-radius: 4px;
}
.word-page .doc-list { margin: 8px 0 14px; padding-inline-start: 24px; }
.word-page .doc-list li { margin: 4px 0; }
.word-page .doc-hr { border: none; border-top: 1px solid #cbd5e1; margin: 18px 0; }
.word-page .doc-link { color: #2563eb; text-decoration: underline; }
.word-page .inline-code {
  font-family: Consolas, monospace; font-size: 12.5px; background: #f1f5f9;
  border: 1px solid #e2e8f0; border-radius: 4px; padding: 1px 5px; color: #0f766e;
  direction: ltr; unicode-bidi: isolate; display: inline-block;
}
.word-page .doc-code {
  background: #0f172a; color: #f8fafc; padding: 12px 14px; border-radius: 6px;
  font-family: Consolas, monospace; font-size: 12px; line-height: 1.6; overflow-x: auto; margin: 12px 0;
}
.word-page .omml-inline {
  font-family: "Cambria Math", "Times New Roman", serif;
  padding: 0 3px; border-radius: 4px; display: inline-block;
  direction: ltr; unicode-bidi: isolate; vertical-align: baseline;
}
.word-page .omml-inline.katex-fallback {
  background: #f8fafc; border: 1px dashed #cbd5e1; padding: 1px 5px;
}
.word-page .doc-math-block {
  margin: 14px 0; padding: 10px 14px; text-align: center; overflow-x: auto;
  direction: ltr; unicode-bidi: isolate;
}
.word-page .omml-display {
  font-family: "Cambria Math", "Times New Roman", serif; font-size: 16.5px;
  color: #0f172a; display: inline-block; white-space: pre-wrap;
  direction: ltr; unicode-bidi: isolate;
}
.word-page math { font-family: "Cambria Math", "STIX Two Math", "Latin Modern Math", serif; font-size: 1.06em; direction: ltr; unicode-bidi: isolate; }
.word-page .katex { font-size: 1.06em; direction: ltr; unicode-bidi: isolate; }
.word-page .katex-display { margin: 0.25em 0 !important; }
.word-page .m-frac { display: inline-flex; flex-direction: column; vertical-align: middle; text-align: center; padding: 0 4px; }
.word-page .m-num { border-bottom: 1px solid #0f172a; padding: 0 3px; font-size: .9em; }
.word-page .m-den { padding: 0 3px; font-size: .9em; }
.word-page .doc-table-wrap { overflow-x: auto; margin: 14px 0; }
.word-page .doc-table { width: 100%; border-collapse: collapse; font-size: 13.5px; }
.word-page .doc-table th, .word-page .doc-table td { border: 1px solid #94a3b8; padding: 7px 10px; text-align: center; }
.word-page .doc-table th { background: #1e3a8a; color: #ffffff; font-weight: bold; }
.word-page .doc-table tr:nth-child(even) td { background: #f8fafc; }
.word-page .doc-figure { margin: 16px 0; text-align: center; }
.word-page .doc-figure img { max-width: 100%; height: auto; border: 1px solid #e2e8f0; border-radius: 6px; }
.word-page .doc-figure figcaption { font-size: 12px; color: #475569; margin-top: 6px; }
.word-page .doc-visual-card {
  margin: 14px 0; border: 1px solid #cbd5e1; border-inline-start: 4px solid var(--badge, #2563eb);
  border-radius: 8px; background: #f8fafc; overflow: hidden; font-family: Tahoma, sans-serif;
}
.word-page .vc-head {
  display: flex; justify-content: space-between; align-items: center; padding: 6px 12px;
  background: #f1f5f9; border-bottom: 1px solid #e2e8f0; font-size: 11.5px;
}
.word-page .vc-badge { font-weight: bold; color: var(--badge, #2563eb); }
.word-page .vc-meta { font-size: 10.5px; color: #64748b; }
.word-page .vc-code {
  margin: 0; padding: 10px 12px; font-family: Consolas, monospace; font-size: 11.5px;
  color: #1e293b; overflow-x: auto; background: #ffffff;
}
.word-page [data-line], .word-page [data-line-start] {
  cursor: pointer; transition: background-color 0.15s, box-shadow 0.15s; border-radius: 4px;
}
.word-page [data-line]:hover, .word-page [data-line-start]:hover {
  background-color: rgba(37, 99, 235, 0.06);
}
.word-page .active-preview-block {
  background-color: rgba(37, 99, 235, 0.09) !important;
  box-shadow: -3px 0 0 #2563eb;
}

.ed-foot { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; font-size: 11.5px; color: var(--muted); }
.chip { background: var(--bg-elev); border: 1px solid var(--line-d); border-radius: 999px; padding: 2px 10px; font-size: 11px; color: var(--ink); }
.chip b { color: var(--primary); }
.ed-tools { display: flex; gap: 6px; margin-inline-start: auto; }

.actions { display: flex; gap: 10px; flex-wrap: wrap; margin-top: 4px; }
.btn-primary {
  flex: 2 1 260px;
  background: linear-gradient(135deg, var(--primary), var(--primary-d));
  border: none;
  color: #fff;
  font-weight: bold;
  font-size: 14.5px;
  padding: 11px;
  border-radius: 10px;
  cursor: pointer;
  font-family: inherit;
  box-shadow: 0 4px 14px var(--primary-glow);
  transition: transform 0.15s, filter 0.15s;
}
.btn-primary:hover:not(:disabled) { filter: brightness(1.07); transform: translateY(-1px); }
.btn-primary:disabled { opacity: 0.6; cursor: wait; }
.btn-secondary {
  flex: 1 1 150px; background: var(--teal); border: none; color: #fff; font-weight: bold; font-size: 13.5px;
  padding: 11px; border-radius: 10px; cursor: pointer; font-family: inherit; display: none;
}
.btn-danger { color: var(--err); border-color: var(--err-bg); }
.btn-danger:hover { background: var(--err-bg); color: var(--err); }

.spin {
  display: inline-block; width: 14px; height: 14px; border: 2px solid #fff; border-top-color: transparent;
  border-radius: 50%; animation: rot .8s linear infinite; vertical-align: -2px; margin-inline-end: 6px;
}
@keyframes rot { to { transform: rotate(360deg); } }

#status { border-radius: 10px; padding: 10px 14px; font-size: 12.5px; line-height: 1.7; display: none; }
#status.ok { display: block; background: var(--ok-bg); color: var(--ok); border: 1px solid var(--ok); }
#status.warn { display: block; background: var(--warn-bg); color: var(--warn); border: 1px solid var(--warn); }
#status.err { display: block; background: var(--err-bg); color: var(--err); border: 1px solid var(--err); }
#status.info { display: block; background: var(--info-bg); color: var(--info); border: 1px solid var(--info); }
#status .title { font-weight: bold; font-size: 13px; }
#status .mono { direction: ltr; display: inline-block; font-family: Consolas, monospace; font-size: 11.5px; background: rgba(128,128,128,0.15); padding: 1px 6px; border-radius: 5px; margin-top: 3px; }
#status .diag-head { font-weight: bold; margin-top: 6px; font-size: 12px; }
#status ul { margin: 4px 0 0; padding-inline-start: 18px; }
#status li.diag-jump { cursor: pointer; text-decoration: underline; text-decoration-style: dotted; }
.pbar { height: 7px; background: var(--line); border-radius: 99px; overflow: hidden; display: none; }
.pbar .fill { height: 100%; width: 0%; background: linear-gradient(90deg, var(--primary), var(--teal)); transition: width 0.25s; }

#toast-box {
  position: fixed;
  bottom: 18px;
  left: 18px;
  z-index: 200;
  display: flex;
  flex-direction: column;
  gap: 6px;
  pointer-events: none;
}
.toast-msg {
  background: var(--card);
  color: var(--ink);
  border: 1px solid var(--primary);
  border-inline-start: 4px solid var(--primary);
  padding: 8px 14px;
  border-radius: 8px;
  font-size: 12px;
  box-shadow: 0 8px 24px rgba(0,0,0,0.25);
  animation: popIn 0.2s ease-out;
}
.toast-msg.toast-err {
  border-color: var(--err);
  border-inline-start-color: var(--err);
  color: var(--err);
}

.modal-bg {
  position: fixed; inset: 0; background: rgba(0,0,0,.6); display: none; align-items: center; justify-content: center; z-index: 150;
}
.modal-bg.show { display: flex; }
.modal { background: var(--card); border-radius: 12px; padding: 18px 20px; max-width: 430px; width: 92%; box-shadow: 0 10px 40px rgba(0,0,0,.35); color: var(--ink); border: 1px solid var(--line-d); }
.modal h3 { margin: 0 0 8px; font-size: 14.5px; color: var(--primary); }
.modal p { margin: 0 0 14px; font-size: 12.5px; line-height: 1.7; }
.modal .row { display: flex; gap: 8px; justify-content: flex-start; }
</style>
</head>
<body class="eczar-ui">

<!-- ۱. هدر مینیمال (Grid سه‌ستونه بدون هم‌پوشانی) -->
<header class="card">
  <div class="header-brand">
    <div class="sarv-logo-wrap" title="سرو — استودیو هوشمند اسناد علمی">
      <svg class="sarv-logo-svg" viewBox="0 0 64 64" xmlns="http://www.w3.org/2000/svg">
        <path d="M32 6 C22 18 16 32 20 44 C23 52 29 55 32 56 C35 55 41 52 44 44 C48 32 42 18 32 6 Z M32 16 C37 24 39 34 36 42 C34 46 32 48 32 48 C32 48 30 46 28 42 C25 34 27 24 32 16 Z"/>
        <rect x="30" y="53" width="4" height="7" rx="1.5"/>
      </svg>
    </div>
    <div class="brand-titles">
      <h1 class="cinzel-brand">SARV STUDIO</h1>
      <span class="brand-fa">استودیو جامع تولید و پیش‌نمایش اسناد علمی Word</span>
    </div>
  </div>

  <div class="header-center">
    <div class="motto-en cormorant-garamond-motto">Sarv, With You in Hardships</div>
    <div class="motto-fa">سرو، همراه تو در سختی‌ها</div>
  </div>

  <div class="header-controls">
    <div class="theme-dropdown" id="theme-dropdown">
      <button class="theme-btn-circle" id="theme-btn-toggle" type="button" title="انتخاب حالت نمایه (Theme)">
        <svg viewBox="0 0 24 24" xmlns="http://www.w3.org/2000/svg">
          <path d="M12 2C6.49 2 2 6.49 2 12s4.49 10 10 10c1.38 0 2.5-1.12 2.5-2.5 0-.61-.23-1.2-.64-1.67-.08-.1-.13-.21-.13-.33 0-.28.22-.5.5-.5H16c3.31 0 6-2.69 6-6 0-4.96-4.49-9-10-9zm-5.5 9c-.83 0-1.5-.67-1.5-1.5S5.67 8 6.5 8 8 8.67 8 9.5 7.33 11 6.5 11zm3-4C8.67 7 8 6.33 8 5.5S8.67 4 9.5 4s1.5.67 1.5 1.5S10.33 7 9.5 7zm5 0c-.83 0-1.5-.67-1.5-1.5S13.67 4 14.5 4s1.5.67 1.5 1.5S15.33 7 14.5 7zm3 4c-.83 0-1.5-.67-1.5-1.5S16.67 8 17.5 8s1.5.67 1.5 1.5-.67 1.5-1.5 1.5z"/>
        </svg>
        <span class="theme-dot-indicator" id="theme-dot"></span>
      </button>
      <div class="theme-dropdown-content">
        <div class="theme-menu-header">حالت نمایه (پالت رنگ برنامه)</div>
        <button class="theme-option" type="button" data-theme-val="light">
          <span class="swatch" style="background:#f8fafc;border-color:#2563eb"></span>
          <span>حالت روشن (Light)</span>
        </button>
        <button class="theme-option" type="button" data-theme-val="dark">
          <span class="swatch" style="background:#090d16;border-color:#3b82f6"></span>
          <span>حالت تاریک (Dark)</span>
        </button>
        <button class="theme-option" type="button" data-theme-val="gray">
          <span class="swatch" style="background:#9ca3af;border-color:#374151"></span>
          <span>حالت خاکستری (Gray)</span>
        </button>
        <button class="theme-option" type="button" data-theme-val="softblue">
          <span class="swatch" style="background:#1b2e54;border-color:#60a5fa"></span>
          <span>حالت آبی تیره و ملایم</span>
        </button>
      </div>
    </div>
  </div>
</header>

<!-- ۲. بخش تنظیمات سه‌گانه در یک ستون عمودی -->
<section class="card settings-card" id="settings-card">
  <div class="settings-header" id="settings-header-toggle" title="کلیک برای باز/بسته کردن تنظیمات مسیر و فونت">
    <span class="settings-header-title">⚙ مشخصات فایل خروجی، آدرس پوشه و فونت سند (چیدمان ستونی)</span>
    <button class="settings-toggle-btn" id="btn-collapse-settings" type="button">جمع کردن پنل ▴</button>
  </div>

  <div class="settings-column">
    <div class="setting-item">
      <div class="setting-row-top">
        <label for="fname">۱. نام فایل خروجی</label>
        <span class="hint-badge ok" id="fname-hint">✓ Electronic_Lab_Report.docx</span>
      </div>
      <div class="setting-control-wrap">
        <input type="text" id="fname" value="Electronic_Lab_Report" autocomplete="off" placeholder="نام فایل Word را وارد کنید…">
      </div>
    </div>

    <div class="setting-item">
      <div class="setting-row-top">
        <label for="folder">۲. آدرس پوشهٔ ذخیره‌سازی فایل</label>
        <span class="hint-badge" id="folder-hint">مسیر ذخیرهٔ خروجی نهایی</span>
      </div>
      <div class="setting-control-wrap">
        <input type="text" id="folder" class="folder-input" readonly placeholder="در حال دریافت مسیر پیش‌فرض…">
        <button class="btn" id="btn-copy-folder" type="button" title="کپی کردن آدرس پوشه">کپی آدرس</button>
        <button class="btn active" id="btn-folder" type="button">انتخاب پوشه…</button>
      </div>
    </div>

    <div class="setting-item">
      <div class="setting-row-top">
        <label for="font_fa">۳. فونت فارسی سند و پیش‌نمایش</label>
        <span class="hint-badge ok" id="font-hint">✓ فونت آماده است</span>
      </div>
      <div class="setting-control-wrap">
        <select id="font_fa">
          <option value="B Nazanin" selected>B Nazanin (بی‌نازنین — استاندارد دانشگاهی)</option>
          <option value="Vazirmatn">Vazirmatn (وزیرمتن — مدرن و خوانا)</option>
          <option value="B Zar">B Zar (بی‌زر — رسمی)</option>
          <option value="Lotus">Lotus (لوتوس)</option>
          <option value="Iranian Yekan">Iranian Yekan (ایران یکان)</option>
          <option value="Tahoma">Tahoma (تاهوما)</option>
        </select>
      </div>
    </div>
  </div>
</section>

<!-- ۳. محیط تعاملی دوپنجره‌ای -->
<section class="card workspace-card">
  <div class="workspace-bar">
    <div class="bar-group">
      <div class="ready-elements-wrap" id="ready-elements-wrap">
        <button class="btn-ready-elements" id="btn-ready-toggle" type="button" title="درج سریع فرمول، مدار، نمودار و جدول (Ctrl+K)">
          <span>✦ المان‌های آماده</span>
          <span>▾</span>
        </button>
        <div class="ready-menu-panel" id="ready-menu-panel">
          <input type="text" id="ready-search" class="ready-search-box" placeholder="جستجوی المان (مثلاً: ماتریس، مدار، SPICE، نمودار سه‌بعدی، جدول)…">
          <div class="ready-grid" id="ready-grid">
            <div class="ready-group">
              <span class="ready-group-title">∑ فرمول‌های ریاضی (OMML بومی Word)</span>
              <div class="ready-group-btns">
                <button class="btn-item-insert" data-cap="math" data-s="math_inline" data-keywords="فرمول ریاضی درون خطی inline latex omml" type="button">فرمول درون‌خطی</button>
                <button class="btn-item-insert" data-cap="math" data-s="math_display" data-keywords="فرمول ریاضی نمایشی انتگرال display latex omml" type="button">فرمول نمایشی</button>
                <button class="btn-item-insert" data-cap="math" data-s="math_multi" data-keywords="معادله معادلات چندخطی align فرمول ریاضی" type="button">معادلات چندخطی (align)</button>
                <button class="btn-item-insert" data-cap="math" data-s="matrix" data-keywords="ماتریس pmatrix بردار فرمول ریاضی" type="button">ماتریس (pmatrix)</button>
                <button class="btn-item-insert" data-cap="math" data-s="system" data-keywords="دستگاه معادلات ضابطه‌دار cases فرمول ریاضی" type="button">دستگاه معادلات (cases)</button>
              </div>
            </div>
            <div class="ready-group">
              <span class="ready-group-title">⚡ مدارهای الکتریکی و الکترونیکی</span>
              <div class="ready-group-btns">
                <button class="btn-item-insert" data-cap="circuit" data-s="circuit" data-keywords="مدار الکتریکی الکترونیکی شماتیک دیود مقاومت circuitikz tikz" type="button">شماتیک CircuiTikZ</button>
                <button class="btn-item-insert" data-cap="spice" data-s="spice" data-keywords="مدار الکتریکی نت لیست شبیه سازی spice netlist" type="button">نت‌لیست SPICE</button>
                <button class="btn-item-insert" data-cap="spice-sim" data-s="spiceSim" data-keywords="تحلیل گذرا آنالوگ ngspice" type="button">تحلیل گذرای SPICE</button>
                <button class="btn-item-insert" data-cap="spice" data-s="spiceFiles" data-keywords="کتابخانه مدل فایل include lib spice" type="button">پیوست فایل مدل SPICE</button>
                <button class="btn-item-insert" data-cap="logic" data-s="logic" data-keywords="دیجیتال باس منطق گیت" type="button">مدار منطقی</button>
                <button class="btn-item-insert" data-cap="logic-sim" data-s="logicSim" data-keywords="دیجیتال باس زمان‌بندی گیت" type="button">زمان‌بندی دیجیتال</button>
                <button class="btn-item-insert" data-cap="ladder" data-s="ladder" data-keywords="نردبانی کنترل صنعتی" type="button">شماتیک Ladder</button>
                <button class="btn-item-insert" data-cap="ladder-sim" data-s="ladderSim" data-keywords="تایمر plc نردبانی" type="button">اجرای PLC</button>
                <button class="btn-item-insert" data-cap="pcb" data-s="pcb" data-keywords="برد مدار چاپی کای‌کد kicad pcb مسیرکشی" type="button">مسیرکشی PCB</button>
                <button class="btn-item-insert" data-cap="pid" data-s="pid" data-keywords="لوله کشی ابزار دقیق فرآیند pid" type="button">دیاگرام P&amp;ID</button>
                <button class="btn-item-insert" data-cap="tikz-latex" data-s="tikzLatex" data-keywords="لاتک تک زی لاتک فارسی xepersian" type="button">TikZ با XeLaTeX</button>
                <input id="spice-model-files" type="file" multiple hidden aria-label="فایل‌های مدل SPICE">
              </div>
            </div>
            <div class="ready-group">
              <span class="ready-group-title">📈 نمودارهای علمی ۲بعدی و ۳بعدی</span>
              <div class="ready-group-btns">
                <button class="btn-item-insert" data-cap="plot2d" data-s="plot2d" data-keywords="نمودار دوبعدی دو بعدی 2بعدی 2d pgfplots plot گراف" type="button">نمودار ۲بعدی (PGFPlots)</button>
                <button class="btn-item-insert" data-cap="plot3d" data-s="plot3d" data-keywords="نمودار سه‌بعدی سه بعدی 3بعدی 3d سطح plot3d گراف" type="button">سطح ۳بعدی z=f(x,y)</button>
              </div>
            </div>
            <div class="ready-group">
              <span class="ready-group-title">📑 جدول، فلوچارت و ساختار سند</span>
              <div class="ready-group-btns">
                <button class="btn-item-insert" data-cap="table" data-s="table" data-keywords="جدول علمی مارک داون markdown table" type="button">جدول علمی Markdown</button>
                <button class="btn-item-insert" data-cap="mermaid" data-s="mermaid" data-keywords="فلوچارت بلوک دیاگرام نمودار جریان mermaid flowchart" type="button">بلوک‌دیاگرام Mermaid</button>
                <button class="btn-item-insert" data-cap="" data-s="heading" data-keywords="عنوان تیتر بخش سرفصل heading" type="button">عنوان بخش (#)</button>
                <button class="btn-item-insert" data-cap="" data-s="quote" data-keywords="نکته نقل قول یادداشت quote blockquote" type="button">نکته و نقل‌قول (&gt;)</button>
              </div>
            </div>
            <div class="ready-empty-msg" id="ready-empty-msg">موردی مطابق با جستجوی شما یافت نشد.</div>
          </div>
        </div>
      </div>

      <div class="quick-format-btns">
        <button class="btn btn-qf" id="qf-bold" type="button" title="ضخیم (Ctrl+B)"><b>B</b></button>
        <button class="btn btn-qf" id="qf-italic" type="button" title="ایتالیک (Ctrl+I)"><i>I</i></button>
        <button class="btn btn-qf" id="qf-inline-math" type="button" title="فرمول درون‌خطی (Ctrl+M)">\(x\)</button>
        <button class="btn btn-qf" id="qf-block-math" type="button" title="فرمول نمایشی (Ctrl+Shift+M)">\[\Sigma\]</button>
      </div>
    </div>

    <div class="bar-group">
      <button class="btn active" id="mode-split" type="button">◫ دوپنجره‌ای</button>
      <button class="btn" id="mode-editor" type="button">✎ فقط ویرایشگر</button>
      <button class="btn" id="mode-preview" type="button">📄 فقط پیش‌نمایش</button>
    </div>

    <div class="bar-group">
      <button class="btn active" id="btn-sync-scroll" type="button" title="همگام‌سازی اسکرول دو پنجره">⇅ اسکرول هماهنگ: فعال</button>
      <select id="preview-zoom" class="btn" title="بزرگ‌نمایی برگه پیش‌نمایش">
        <option value="0.75">بزرگ‌نمایی ۷۵٪</option>
        <option value="0.85">بزرگ‌نمایی ۸۵٪</option>
        <option value="1" selected>بزرگ‌نمایی ۱۰۰٪</option>
        <option value="1.15">بزرگ‌نمایی ۱۱۵٪</option>
        <option value="1.25">بزرگ‌نمایی ۱۲۵٪</option>
      </select>
      <button class="btn" id="btn-refresh-preview" type="button" title="رندر مجدد پیش‌نمایش (بدون کش)">↻ بازخوانی</button>
    </div>
  </div>

  <div class="split-workspace" id="split-workspace">
    <div class="pane pane-editor" id="pane-editor">
      <div class="pane-header">
        <span class="ph-title">
          <span class="dots"><i></i><i></i><i></i></span>
          <span id="ed-tab-name">Electronic_Lab_Report.md</span>
        </span>
        <span class="ph-meta">ویرایشگر هوشمند (پشتیبانی از Tab و میان‌برها)</span>
      </div>
      <div class="code-area">
        <div class="line-nums" id="line-nums">1</div>
        <textarea id="editor" spellcheck="false" wrap="off"
          placeholder="متن گزارش، فرمول‌های LaTeX، جداول Markdown یا کدهای مدار/نمودار را اینجا وارد کنید یا از دکمهٔ «المان‌های آماده» در بالا انتخاب نمایید…"></textarea>
      </div>
      <div class="pane-statusbar">
        <span id="cursor-pos" dir="ltr">Line 1, Column 1</span>
        <span id="word-count">۰ کلمه | ۰ کاراکتر</span>
      </div>
    </div>

    <div class="split-gutter" id="split-gutter" title="برای تغییر نسبت عرض دو پنجره بکشید"></div>

    <div class="pane pane-preview" id="pane-preview">
      <div class="pane-header">
        <span class="ph-title">
          <span class="dots"><i></i><i></i><i></i></span>
          <span>پیش‌نمایش زنده سند (هماهنگ با موتور Word)</span>
        </span>
        <span class="ph-meta" id="preview-state">آماده و هماهنگ</span>
      </div>
      <div class="preview-viewport" id="preview-viewport">
        <article class="word-page" id="word-page"></article>
      </div>
      <div class="pane-statusbar">
        <span>کلیک روی هر بخش از پیش‌نمایش، مکان‌نما را به خط متناظر در ویرایشگر می‌برد</span>
        <span id="preview-font-badge">فونت: B Nazanin</span>
      </div>
    </div>
  </div>

  <div class="ed-foot">
    <span id="chips"></span>
    <span class="ed-tools">
      <button class="btn" id="btn-sample-doc" type="button">درج سند نمونه کامل</button>
      <button class="btn" id="btn-dir" type="button">جهت: خودکار</button>
      <button class="btn btn-danger" id="btn-clear" type="button">پاک کردن متن</button>
    </span>
  </div>

  <div class="actions">
    <button class="btn-primary" id="btn-gen" type="button">تولید و ذخیره فایل Word (.docx)</button>
    <button class="btn-secondary" id="btn-open" type="button">باز کردن در Word</button>
  </div>

  <div id="status" role="status" aria-live="polite"></div>
  <div class="pbar" id="pbar"><div class="fill" id="pfill"></div></div>
</section>

<div id="toast-box"></div>

<div class="modal-bg" id="modal-bg" role="dialog" aria-modal="true" aria-labelledby="modal-title" aria-describedby="modal-body">
  <div class="modal">
    <h3 id="modal-title"></h3>
    <p id="modal-body"></p>
    <div class="row">
      <button class="btn" id="modal-ok" type="button" style="background:var(--primary);color:#fff;border:none">تأیید</button>
      <button class="btn" id="modal-cancel" type="button">انصراف</button>
    </div>
  </div>
</div>

<script>
"use strict";
const FENCE = "\x60\x60\x60";
const LS = {
  get(k, d){ try{ const v = localStorage.getItem("mcw." + k); return v === null ? d : JSON.parse(v); }catch(e){ return d; } },
  set(k, v){ try{ localStorage.setItem("mcw." + k, JSON.stringify(v)); }catch(e){} }
};
const S = {
  caps: null, task: null, pollTimer: null, busy: false, genLock: false,
  lastFile: "", draftTimer: null, previewTimer: null, syncLockTimer: null,
  dirMode: LS.get("dir", "auto"),
  syncScroll: LS.get("syncScroll", true) !== false,
  viewMode: LS.get("viewMode", "split"),
  splitPct: LS.get("splitPct", 50),
  previewZoom: LS.get("previewZoom", 1),
  theme: LS.get("theme", "light"),
  settingsCollapsed: LS.get("settingsCollapsed", false) === true,
  syncing: false, previewSeq: 0, previewRunning: false, pendingPreview: null,
  previewBlocks: [], activePreviewBlock: null, lineStarts: [0], gutterLineCount: 0, fontSeq: 0,
  uiHydrated: false, backendInitialized: false
};
const $ = (id) => document.getElementById(id);
const ed = () => $("editor");
const hasApi = () => Boolean(window.pywebview && window.pywebview.api);
const api = () => window.pywebview.api;

function showToast(msg, isError){
  const box = $("toast-box");
  if (!box) return;
  const item = document.createElement("div");
  item.className = isError ? "toast-msg toast-err" : "toast-msg";
  item.textContent = msg;
  box.appendChild(item);
  setTimeout(() => {
    item.style.opacity = "0";
    item.style.transition = "opacity 0.25s";
    setTimeout(() => item.remove(), 260);
  }, 2400);
}

function sanitizeFontName(name){
  const clean = String(name || "").replace(/[^A-Za-z0-9\s\-_]/g, "").trim();
  return clean || "B Nazanin";
}

/* Client-side DOM Sanitizer for Live Preview (fixes BUG-03 + safe native MathML) */
const _MATHML_NS = "http://www.w3.org/1998/Math/MathML";
const _SAFE_MATHML_TAGS = new Set([
  "math", "mrow", "mi", "mn", "mo", "ms", "mtext", "mspace",
  "msup", "msub", "msubsup", "mfrac", "msqrt", "mroot",
  "mover", "munder", "munderover", "mtable", "mtr", "mtd",
  "mstyle", "mpadded", "mphantom", "mfenced", "menclose",
  "mmultiscripts", "mprescripts", "none", "semantics"
]);
const _SAFE_HTML_TAGS = new Set([
  "div", "p", "span", "h1", "h2", "h3", "h4", "hr", "blockquote", "pre", "code",
  "strong", "em", "sup", "sub", "ul", "ol", "li", "table", "thead", "tbody",
  "tr", "th", "td", "button"
]);
const _SAFE_HTML_ATTRS = new Set([
  "class", "dir", "start", "type", "data-line", "data-line-start", "data-line-end",
  "data-tex", "data-has-mml", "data-math-mode"
]);
const _SAFE_MATHML_ATTRS = new Set([
  "display", "dir", "mathvariant", "mathsize", "mathcolor", "mathbackground",
  "displaystyle", "scriptlevel", "stretchy", "symmetric", "fence", "separator",
  "accent", "accentunder", "movablelimits", "largeop", "form", "lspace", "rspace",
  "minsize", "maxsize", "linethickness", "width", "height", "depth", "voffset",
  "columnalign", "rowalign", "columnspacing", "rowspacing", "columnspan", "rowspan",
  "columnlines", "rowlines", "frame", "framespacing", "notation", "open", "close",
  "separators", "align"
]);

function sanitizePreviewHtml(rawHtml){
  const template = document.createElement("template");
  template.innerHTML = String(rawHtml || "");
  const frag = document.createDocumentFragment();

  function cleanNode(node){
    if (node.nodeType === Node.TEXT_NODE) {
      return document.createTextNode(node.nodeValue || "");
    }
    if (node.nodeType !== Node.ELEMENT_NODE) return null;
    const isMathNs = node.namespaceURI === _MATHML_NS;
    const tag = node.localName;
    if (!(isMathNs ? _SAFE_MATHML_TAGS : _SAFE_HTML_TAGS).has(tag)) return null;

    const copy = isMathNs
      ? document.createElementNS(_MATHML_NS, tag)
      : document.createElement(tag);
    const attrs = isMathNs ? _SAFE_MATHML_ATTRS : _SAFE_HTML_ATTRS;
    for (const attr of node.attributes) {
      if (attrs.has(attr.name)) copy.setAttribute(attr.name, attr.value);
    }
    const badge = !isMathNs && /^\s*--badge:\s*(#[0-9a-f]{6});?\s*$/i.exec(node.getAttribute("style") || "");
    if (badge) copy.style.setProperty("--badge", badge[1]);
    for (let i = 0; i < node.childNodes.length; i++) {
      const childCopy = cleanNode(node.childNodes[i]);
      if (childCopy) copy.appendChild(childCopy);
    }
    return copy;
  }

  const children = template.content.childNodes;
  for (let i = 0; i < children.length; i++) {
    const c = cleanNode(children[i]);
    if (c) frag.appendChild(c);
  }
  return frag;
}

function renderMathNodes(root){
  if (!root) return;
  const nodes = root.querySelectorAll(".omml-inline, .omml-display");
  if (!nodes.length) return;
  const hasKatex = Boolean(window.katex && typeof window.katex.render === "function");
  nodes.forEach((node) => {
    const isDisplay = node.classList.contains("omml-display") || node.getAttribute("data-math-mode") === "display";
    const tex = node.getAttribute("data-tex");
    if (!tex || node.querySelector(".katex")) return;
    if (hasKatex) {
      try {
        window.katex.render(tex, node, {
          displayMode: isDisplay,
          throwOnError: true,
          strict: false,
          trust: false
        });
        node.classList.remove("katex-fallback");
        return;
      } catch(e) {}
    }
    if (node.getAttribute("data-has-mml") === "1" || node.querySelector("math")) {
      node.classList.remove("katex-fallback");
      return;
    }
    node.classList.add("katex-fallback");
  });
}

function mountPreviewHtml(page, rawHtml){
  page.replaceChildren(sanitizePreviewHtml(rawHtml));
  S.previewBlocks = Array.from(page.querySelectorAll("[data-line-start], [data-line]"), (node) => {
    const start = getNodeStartLine(node);
    return {node, start, end: Number(node.dataset.lineEnd) || start};
  }).filter((block) => block.start > 0);
  S.activePreviewBlock = null;
  renderMathNodes(page);
}

function applyTheme(themeName){
  const valid = ["light", "dark", "gray", "softblue"];
  const chosen = valid.includes(themeName) ? themeName : "light";
  document.documentElement.setAttribute("data-theme", chosen);
  S.theme = chosen;
  LS.set("theme", chosen);
  document.querySelectorAll(".theme-option").forEach((btn) => {
    btn.classList.toggle("active", btn.getAttribute("data-theme-val") === chosen);
  });
}

function toggleSettingsPanel(forceState){
  const card = $("settings-card");
  const btn = $("btn-collapse-settings");
  const collapsed = typeof forceState === "boolean" ? forceState : !card.classList.contains("collapsed");
  card.classList.toggle("collapsed", collapsed);
  S.settingsCollapsed = collapsed;
  LS.set("settingsCollapsed", collapsed);
  btn.textContent = collapsed ? "باز کردن پنل ▾" : "جمع کردن پنل ▴";
}

function el(tag, cls, text){
  const n = document.createElement(tag);
  if (cls) n.className = cls;
  if (text !== undefined && text !== null) n.textContent = String(text);
  return n;
}

function saveSettings(){
  const payload = {
    fname: $("fname").value,
    font: $("font_fa").value,
    folder: $("folder").value
  };
  LS.set("settings", payload);
  if (payload.folder) LS.set("folder", payload.folder);
}

function setStatus(mode, build){
  const st = $("status");
  st.className = mode;
  st.textContent = "";
  if (build) build(st);
}
function statusReady(){
  setStatus("info", (st) => {
    st.appendChild(el("div", "title", "آماده دریافت محتوا و تولید فایل Word هستید."));
    st.appendChild(el("div", "", "میان‌برها: Ctrl+S تولید سریع Word | Ctrl+K باز کردن منوی المان‌های آماده | Ctrl+M فرمول ریاضی."));
  });
}

function resetLastFile(){
  S.lastFile = "";
  const btnOpen = $("btn-open");
  if (btnOpen) btnOpen.style.display = "none";
}

function circuitBlock(tag, body) {
  return "\n" + FENCE + tag + "\n" + body + "\n" + FENCE + "\n";
}

const SPICE_TRANSIENT = "V1 in 0 1\nR1 in out 1k\nC1 out 0 1u IC=0\n.tran 10u 5m uic\n.save v(in) v(out)";
const LOGIC_EXAMPLE = "IN DATA[3:0], CLK\nY = AND(DATA[3], DATA[1])\nQ = DFF(Y, CLK)\nOUT Q";
const LADDER_EXAMPLE = "L1 -- NO(Start) -- TON(T1, 20) -- N\nL1 -- NO(T1) -- COIL(Q) -- N";

const SAMPLES = {
  math_inline: " \\( V_{dc} = \\frac{V_m}{\\pi} \\) ",
  math_display: "\n\\[ V_{dc} = \\frac{1}{2\\pi} \\int_{0}^{\\pi} (V_m \\sin\\theta - V_\\gamma) \\, d\\theta = \\frac{V_m - V_\\gamma}{\\pi} \\]\n",
  math_multi: "\n\\begin{align}\n  V_o &= V_m - V_\\gamma \\\\\n  P_o &= \\frac{V_o^2}{R_L}\n\\end{align}\n",
  matrix: "\n\\[ \\begin{pmatrix} v_o \\\\ i_o \\end{pmatrix} = \\begin{pmatrix} 1 & 0 \\\\ 0 & 1/R_L \\end{pmatrix} \\begin{pmatrix} v_i \\\\ i_i \\end{pmatrix} \\]\n",
  system: "\n\\[ v_o(t) = \\begin{cases} v_i(t) - V_\\gamma & v_i > V_\\gamma \\\\ 0 & \\text{otherwise} \\end{cases} \\]\n",
  circuit: "\n" + FENCE + "circuit\n\\begin{circuitikz}\n\\draw (0,0) to[sinsource, l=$v_i(t)$] (0,2.6) to[D, l=$D_1$] (3.6,2.6) to[R, l=$R_L=1\\text{k}\\Omega$, *-*] (3.6,0) -- (0,0);\n\\node[ground] at (0,0) {};\n\\end{circuitikz}\n" + FENCE + "\n",
  spice: "\n" + FENCE + "spice\nV1 1 0 SIN(0 10 1k)\nD1 1 2 1N4007\nRL 2 0 1k\n.tran 1m\n" + FENCE + "\n",
  spiceSim: circuitBlock("spice-sim", SPICE_TRANSIENT),
  logic: circuitBlock("logic", LOGIC_EXAMPLE),
  logicSim: circuitBlock("logic-sim", LOGIC_EXAMPLE + "\nAT 0 DATA=0b1010, CLK=0\nAT 10 CLK=1\nRUN 20\nWATCH DATA, CLK, Y, Q"),
  ladder: circuitBlock("ladder", LADDER_EXAMPLE),
  ladderSim: circuitBlock("ladder-sim", LADDER_EXAMPLE + "\nSCAN 10\nAT 5 Start=1\nAT 55 Start=0\nRUN 70\nWATCH Start,T1,Q"),
  pcb: circuitBlock("pcb", JSON.stringify({
    title: "برد آزمایشی دو لایه", board: {width: 20, height: 14, grid: 0.5},
    pads: [
      {id: "A", at: [2, 7], layer: "F.Cu"}, {id: "B", at: [18, 7], layer: "B.Cu"},
      {id: "C", at: [10, 2], layer: "F.Cu"}, {id: "D", at: [10, 12], layer: "F.Cu"}
    ], nets: {SIGNAL: ["A", "B"], GND: ["C", "D"]}
  }, null, 2)),
  pid: circuitBlock("pid", "title: خط انتقال آب\nequipment TK1 tank at (0,0) : خوراک\nequipment P1 pump at (1,0) : پمپ\nequipment FV1 control-valve at (2,0)\ninstrument FT1 FT-101 at (2,1.3)\npipe TK1.out -> P1.in : آب\npipe P1.out -> FV1.in\nsignal FT1.bottom -- FV1.top"),
  tikzLatex: circuitBlock("tikz-latex", "\\begin{tikzpicture}\n\\foreach \\i in {0,1,2} {\\fill (\\i,0) circle (0.08);}\n\\node at (1,1) {\\RL{مدار \\lr{RC}}};\n\\end{tikzpicture}"),
  plot2d: "\n" + FENCE + "plot2d\n\\begin{axis}[domain=0:6.28, xlabel={$t$}, ylabel={$v$}]\n\\addplot {5*sin(x)};\n\\addplot[red, dashed] {abs(5*sin(x)) - 0.7};\n\\end{axis}\n" + FENCE + "\n",
  plot3d: "\n" + FENCE + "plot3d\n{sin(sqrt(x^2 + y^2))}\n" + FENCE + "\n",
  mermaid: "\n" + FENCE + "mermaid\nAC_Source[منبع متناوب] --> Rectifier[یکسوساز پل دیودی] --> Filter[فیلتر خازنی] --> Load[بار خروجی]\n" + FENCE + "\n",
  table: "\n| پارامتر مداری | رابطه تئوری | دیود ایده‌آل | دیود واقعی |\n|---|---|---|---|\n| دامنه پیک خروجی (\\(V_{om}\\)) | \\(V_m - V_\\gamma\\) | \\(5.00\\text{ V}\\) | \\(4.30\\text{ V}\\) |\n",
  heading: "\n## عنوان بخش جدید\n",
  quote: "\n> نکته: ولتاژ آستانه دیود سیلیکونی معمولاً حدود \\(0.7\\text{ V}\\) در نظر گرفته می‌شود.\n"
};

const SAMPLE_FULL_DOC = [
  "پیش‌گزارش آزمایشگاه مدارهای الکترونیکی ۱",
  "آزمایش شماره ۳: بررسی مدار یکسوساز نیم‌موج (Half-Wave Rectifier)",
  "",
  "# ۱. اهداف آزمایش",
  "- بررسی اثر ولتاژ آستانه دیود (\\(V_\\gamma = 0.7\\text{ V}\\)) بر دامنه خروجی.",
  "- محاسبه ولتاژ متوسط خروجی:",
  "\\[V_{dc} = \\frac{1}{2\\pi} \\int_{0}^{\\pi} (V_m \\sin\\theta - V_\\gamma) d\\theta \\approx \\frac{V_{om}}{\\pi}\\]",
  "",
  "> نکته: فرمول‌ها در پیش‌نمایش با همان پارسر موتور Word شناسایی می‌شوند.",
  "",
  FENCE + "circuit",
  "\\begin{circuitikz}",
  "\\draw (0,0) to[sinsource, l=$v_i(t)$] (0,2.6) to[D, l=$D_1$] (3.6,2.6) to[R, l=$R_L$, *-*] (3.6,0) -- (0,0);",
  "\\node[ground] at (0,0) {};",
  "\\end{circuitikz}",
  FENCE,
  "",
  "## ۲. نمودار شکل‌موج ورودی و خروجی",
  FENCE + "plot2d",
  "\\begin{axis}[domain=0:6.28]",
  "\\addplot {5*sin(x)};",
  "\\addplot {abs(5*sin(x)) - 0.7};",
  "\\end{axis}",
  FENCE,
  "",
  "| پارامتر مداری | رابطه تئوری | مقدار ایده‌آل | مقدار واقعی |",
  "| --- | --- | --- | --- |",
  "| دامنه پیک خروجی (\\(V_{om}\\)) | \\(V_m - V_\\gamma\\) | \\(5.00\\text{ V}\\) | \\(4.30\\text{ V}\\) |"
].join("\n");

function insertAtCursor(text, toastLabel){
  const t = ed();
  t.focus();
  const start = t.selectionStart, endSel = t.selectionEnd;
  let done = false;
  try { done = document.execCommand && document.execCommand("insertText", false, text); } catch(e) { done = false; }
  if (!done) {
    t.setRangeText(text, start, endSel, "end");
    t.dispatchEvent(new Event("input", { bubbles: true }));
  }
  if (toastLabel) showToast("المان «" + toastLabel + "» در محل مکان‌نما درج شد.");
}

function wrapSelection(prefix, suffix){
  const t = ed();
  t.focus();
  const s = t.selectionStart, e = t.selectionEnd;
  const sel = t.value.slice(s, e) || "متن";
  insertAtCursor(prefix + sel + suffix);
}

const BAD_CHARS = /[<>:"\/\\|?*\x00-\x1f]/;
function clientValidateName(){
  const raw = $("fname").value.trim();
  const hint = $("fname-hint");
  hint.className = "hint-badge";
  if (!raw) {
    hint.textContent = "⚠ نام خالی است (output.docx استفاده می‌شود)";
    hint.classList.add("warn");
    return true;
  }
  if (BAD_CHARS.test(raw)) {
    hint.textContent = "✖ کاراکتر غیرمجاز در نام فایل!";
    hint.classList.add("err");
    return false;
  }
  if (Array.from(raw.replace(/\.docx$/i, "")).length > 120) {
    hint.textContent = "✖ نام فایل بیش از حد طولانی است";
    hint.classList.add("err");
    return false;
  }
  const cleanName = raw.toLowerCase().endsWith(".docx") ? raw : raw + ".docx";
  hint.textContent = "✓ " + cleanName;
  hint.classList.add("ok");
  return true;
}

/* Modal with guaranteed settlement of prior pending Promise (fixes BUG-06) */
let modalResolve = null;
let modalPreviousFocus = null;
function askModal(title, body, okLabel){
  if (modalResolve) return Promise.resolve(false);
  $("modal-title").textContent = title;
  $("modal-body").textContent = body;
  $("modal-ok").textContent = okLabel || "تأیید";
  modalPreviousFocus = document.activeElement;
  $("modal-bg").classList.add("show");
  $("modal-cancel").focus();
  return new Promise((res) => { modalResolve = res; });
}
function closeModal(v){
  $("modal-bg").classList.remove("show");
  if (modalPreviousFocus) modalPreviousFocus.focus();
  modalPreviousFocus = null;
  if (modalResolve) { const r = modalResolve; modalResolve = null; r(v); }
}

function renderChips(res){
  const box = $("chips");
  box.textContent = "";
  const c = (res && res.stats && res.stats.counts) || {};
  const map = {
    circuit: "مدار", spice: "SPICE", plot2d: "نمودار ۲ب", plot3d: "سطح ۳ب",
    mermaid: "دیاگرام", table: "جدول", math: "فرمول", display_math: "فرمول",
    paragraph: "پاراگراف", heading: "عنوان", list_item: "لیست", code: "کد",
    fence: "بلوک", bare_env: "بلوک", quote: "نقل", hr: "جداکننده"
  };
  const frag = document.createDocumentFragment();
  Object.keys(map).forEach((k) => {
    if (c[k]) {
      const ch = el("span", "chip");
      ch.appendChild(el("b", "", String(c[k])));
      ch.appendChild(document.createTextNode(" " + map[k]));
      frag.appendChild(ch);
    }
  });
  const iss = (res && res.issues) || [];
  if (iss.length) {
    const ch = el("span", "chip");
    ch.style.borderColor = "#fdba74";
    ch.style.color = "#9a3412";
    ch.textContent = iss.length + " نکتهٔ ساختاری";
    frag.appendChild(ch);
  }
  box.appendChild(frag);
}

function schedulePreview(){
  ++S.previewSeq;
  clearTimeout(S.previewTimer);
  $("preview-state").textContent = "در حال تایپ…";
  S.previewTimer = setTimeout(() => refreshPreview(false), 280);
}

async function refreshPreview(force){
  clearTimeout(S.previewTimer);
  S.previewTimer = null;
  const page = $("word-page");
  const st = $("preview-state");
  const content = ed().value;
  const font = sanitizeFontName($("font_fa").value);
  $("preview-font-badge").textContent = "فونت: " + font;
  page.style.fontFamily = '"' + font + '", Tahoma, serif';
  const seq = ++S.previewSeq;

  if (!content.trim()) {
    S.pendingPreview = null;
    mountPreviewHtml(page, "");
    page.appendChild(el("div", "doc-empty", "محیط پیش‌نمایش سند آماده است؛ با تایپ در ویرایشگر یا انتخاب از «المان‌های آماده»، خروجی هماهنگ با Word در این برگه نمایش داده می‌شود."));
    $("chips").textContent = "";
    st.textContent = "آماده و هماهنگ";
    return;
  }
  if (!hasApi() || typeof api().render_preview !== "function") {
    st.textContent = "پیش‌نمایش به اتصال با هسته نیاز دارد";
    return;
  }
  if (S.previewRunning) {
    S.pendingPreview = {seq, force: Boolean(force || (S.pendingPreview && S.pendingPreview.force))};
    return;
  }

  S.previewRunning = true;
  st.textContent = "در حال هماهنگی با موتور Word…";
  try {
    const res = await api().render_preview(content, font, Boolean(force));
    if (seq !== S.previewSeq) return;
    if (!res || typeof res.html !== "string") throw new Error("پاسخ پیش‌نمایش نامعتبر است.");
    mountPreviewHtml(page, res.html);
    renderChips(res);
    highlightActivePreviewBlock();
    st.textContent = res.success === false ? "خطا در پیش‌نمایش"
      : res.fallback ? "پیش‌نمایش ساده" : "آماده و هماهنگ";
  } catch(e) {
    if (seq !== S.previewSeq) return;
    st.textContent = "خطا در ارتباط پیش‌نمایش";
    mountPreviewHtml(page, "");
    $("chips").textContent = "";
  } finally {
    S.previewRunning = false;
    const pending = S.pendingPreview;
    S.pendingPreview = null;
    if (pending && pending.seq === S.previewSeq) refreshPreview(pending.force);
  }
}

function updateLineNumbers(){
  const t = ed();
  const text = t.value;
  const starts = [0];
  for (let i = text.indexOf("\n"); i !== -1; i = text.indexOf("\n", i + 1)) {
    starts.push(i + 1);
  }
  S.lineStarts = starts;
  const n = starts.length;
  const box = $("line-nums");
  if (n !== S.gutterLineCount) {
    S.gutterLineCount = n;
    box.textContent = Array.from({length: n}, (_, i) => i + 1).join("\n");
    box.style.width = Math.max(46, String(n).length * 9 + 12) + "px";
    box.style.flexBasis = box.style.width;
  }
  syncLineNumbers();
}

function syncLineNumbers(){
  const t = ed();
  const box = $("line-nums");
  const height = t.clientHeight + "px";
  if (box.style.height !== height) box.style.height = height;
  box.scrollTop = t.scrollTop;
}

function updateDocumentMeta(){
  const text = ed().value;
  const words = text.match(/\S+/g);
  $("word-count").textContent = (words ? words.length : 0) + " کلمه | " + text.length + " کاراکتر";
}

function lastIndexMatching(count, predicate){
  let low = -1, high = count;
  while (low + 1 < high) {
    const mid = Math.floor((low + high) / 2);
    if (predicate(mid)) low = mid;
    else high = mid;
  }
  return low;
}

function cursorLineIndex(){
  return lastIndexMatching(S.lineStarts.length, (i) => S.lineStarts[i] <= ed().selectionStart);
}

function updateCursorMeta(){
  const index = cursorLineIndex();
  const col = ed().selectionStart - S.lineStarts[index] + 1;
  $("cursor-pos").textContent = "Line " + (index + 1) + ", Column " + col;
  highlightActivePreviewBlock(index + 1);
}

function highlightActivePreviewBlock(currentLine){
  const line = currentLine || cursorLineIndex() + 1;
  const index = lastIndexMatching(S.previewBlocks.length, (i) => S.previewBlocks[i].start <= line);
  const block = S.previewBlocks[index];
  const matched = block && line <= block.end ? block.node : null;
  if (matched === S.activePreviewBlock) return;
  if (S.activePreviewBlock) S.activePreviewBlock.classList.remove("active-preview-block");
  if (matched) matched.classList.add("active-preview-block");
  S.activePreviewBlock = matched;
}

/* Whitelisted viewMode hydration (fixes BUG-12) */
function applyViewMode(mode){
  const validModes = ["split", "editor", "preview"];
  const chosen = validModes.includes(mode) ? mode : "split";
  S.viewMode = chosen;
  LS.set("viewMode", chosen);
  const ws = $("split-workspace");
  ws.classList.remove("mode-editor", "mode-preview");
  if (chosen === "editor") ws.classList.add("mode-editor");
  if (chosen === "preview") ws.classList.add("mode-preview");
  ["mode-split", "mode-editor", "mode-preview"].forEach((id) => {
    const b = $(id);
    if (b) b.classList.remove("active");
  });
  const activeBtn = $("mode-" + chosen);
  if (activeBtn) activeBtn.classList.add("active");
  applySplitPct(S.splitPct);
}

function applySplitPct(pct){
  S.splitPct = Math.max(20, Math.min(80, Number(pct) || 50));
  $("pane-editor").style.width = S.splitPct + "%";
}

/* Layout-aware preview zoom (fixes BUG-13 — no clipped negative scroll margins) */
function applyZoom(z){
  const validZooms = [0.75, 0.85, 1, 1.15, 1.25];
  const parsed = Number(z);
  const chosen = validZooms.includes(parsed) ? parsed : 1;
  S.previewZoom = chosen;
  LS.set("previewZoom", chosen);
  const page = $("word-page");
  if (window.CSS && CSS.supports && CSS.supports("zoom", "1")) {
    page.style.zoom = String(chosen);
    page.style.transform = "";
  } else {
    page.style.fontSize = (15 * chosen).toFixed(2) + "px";
    page.style.maxWidth = Math.round(760 * chosen) + "px";
  }
}

function lockSyncTemporarily(){
  S.syncing = true;
  if (S.syncLockTimer) clearTimeout(S.syncLockTimer);
  S.syncLockTimer = setTimeout(() => { S.syncing = false; }, 65);
}

function getNodeStartLine(node){
  if (!node) return 0;
  return parseInt(node.getAttribute("data-line-start") || node.getAttribute("data-line") || "0", 10) || 0;
}

function firstVisibleLine(){
  const t = ed();
  const cs = getComputedStyle(t);
  const lh = parseFloat(cs.lineHeight) || 24;
  const padTop = parseFloat(cs.paddingTop) || 12;
  return Math.max(1, Math.floor(Math.max(0, t.scrollTop - padTop) / lh) + 1);
}

function gotoEditorLine(line, focusEditor){
  if (focusEditor !== false && S.viewMode === "preview") {
    applyViewMode("split");
  }
  const t = ed();
  const starts = S.lineStarts;
  const idx = Math.max(0, Math.min(starts.length, line) - 1);
  const cs = getComputedStyle(t);
  const lh = parseFloat(cs.lineHeight) || 24;
  const padTop = parseFloat(cs.paddingTop) || 12;
  if (focusEditor !== false) {
    const start = starts[idx];
    const end = idx + 1 < starts.length ? starts[idx + 1] - 1 : t.value.length;
    t.focus();
    t.setSelectionRange(start, end);
    t.scrollTop = Math.max(0, padTop + idx * lh - t.clientHeight / 3);
    updateCursorMeta();
  } else {
    t.scrollTop = Math.max(0, padTop + idx * lh - 16);
  }
  $("line-nums").scrollTop = t.scrollTop;
}

function syncPreviewToEditor(){
  if (!S.syncScroll || S.syncing || S.viewMode !== "split") return;
  const line = firstVisibleLine();
  const vp = $("preview-viewport");
  const index = lastIndexMatching(S.previewBlocks.length, (i) => S.previewBlocks[i].start <= line);
  const block = S.previewBlocks[index];
  if (block) {
    lockSyncTemporarily();
    const vpRect = vp.getBoundingClientRect();
    const bRect = block.node.getBoundingClientRect();
    const targetTop = vp.scrollTop + (bRect.top - vpRect.top) - 20;
    vp.scrollTop = Math.max(0, targetTop);
  }
}

function syncEditorToPreview(){
  if (!S.syncScroll || S.syncing || S.viewMode !== "split" || !S.previewBlocks.length) return;
  lockSyncTemporarily();
  const vp = $("preview-viewport");
  const threshold = vp.getBoundingClientRect().top + 36;
  const index = lastIndexMatching(S.previewBlocks.length, (i) =>
    S.previewBlocks[i].node.getBoundingClientRect().top <= threshold
  );
  gotoEditorLine(S.previewBlocks[Math.max(0, index)].start, false);
}

function setBusy(on){
  S.busy = on;
  if (on) resetLastFile();
  const b = $("btn-gen");
  b.disabled = on;
  b.textContent = "";
  if (on) {
    b.appendChild(el("span", "spin"));
    b.appendChild(document.createTextNode("در حال پردازش و تولید سند…"));
  } else {
    b.appendChild(document.createTextNode("تولید و ذخیره فایل Word (.docx)"));
  }
  $("pbar").style.display = on ? "block" : "none";
  if (!on) $("pfill").style.width = "0%";
}

/* Re-entrancy safe, non-recursive generate() (fixes BUG-06) */
async function generate(){
  if (S.busy || S.genLock || modalResolve) return;
  if (!hasApi()) {
    setStatus("err", (st) => st.appendChild(el("div", "title", "ارتباط با هستهٔ پایتون هنوز برقرار نشده است.")));
    return;
  }
  if (!clientValidateName()) {
    setStatus("err", (st) => st.appendChild(el("div", "title", "نام فایل معتبر نیست؛ بخش نام فایل خروجی را بررسی کنید.")));
    return;
  }
  const content = ed().value;
  if (!content.trim()) {
    setStatus("err", (st) => st.appendChild(el("div", "title", "لطفاً ابتدا متن یا کد مورد نظر را در ویرایشگر وارد کنید.")));
    return;
  }

  S.genLock = true;
  let handedOffToPoll = false;
  const folder = $("folder").value || LS.get("folder", "");
  const fname = $("fname").value.trim() || "output";
  const font = $("font_fa").value;
  let doOverwrite = false;

  try {
    const chk = await api().check_target(folder, fname);
    if (!chk.valid) {
      setStatus("err", (st) => {
        st.appendChild(el("div", "title", "تنظیمات خروجی معتبر نیست:"));
        st.appendChild(el("div", "", chk.folder_error || (chk.problems || []).join(" — ")));
      });
      return;
    }
    if (chk.exists) {
      const yes = await askModal(
        "فایل همنام وجود دارد",
        "فایلی با نام «" + chk.sanitized + "» در پوشهٔ مقصد وجود دارد. جایگزین شود؟",
        "جایگزینی کن"
      );
      if (!yes) return;
      doOverwrite = true;
    }

    setBusy(true);
    setStatus("info", (st) => st.appendChild(el("div", "title", "در حال پردازش محتوا و تولید سند Word…")));
    const started = await api().start_generation({
      filename: fname, folder: folder, content: content,
      font_fa: font, overwrite: doOverwrite
    });
    if (!started || !started.started) {
      setBusy(false);
      setStatus("err", (st) => st.appendChild(el("div", "title", (started && started.error) || "شروع پردازش ناموفق بود.")));
      return;
    }
    S.task = started.task_id;
    handedOffToPoll = true;
    pollLoop(started.task_id, content);
  } catch (e) {
    setBusy(false);
    setStatus("err", (st) => st.appendChild(el("div", "title", "خطای ارتباط با هستهٔ پایتون: " + e)));
  } finally {
    if (!handedOffToPoll) S.genLock = false;
  }
}

/* Sequential setTimeout polling — zero overlapping IPC calls (fixes BUG-08) */
function pollLoop(taskId, savedContent){
  let failures = 0;
  let lastProgress = null;
  if (S.pollTimer) { clearTimeout(S.pollTimer); S.pollTimer = null; }

  async function pollStep(){
    if (S.task !== taskId) return;
    try {
      const snap = await api().poll_generation(taskId);
      if (S.task !== taskId) return;
      failures = 0;
      if (snap && snap.state === "running") {
        $("pfill").style.width = (snap.percent || 0) + "%";
        if (snap.message !== lastProgress) setStatus("info", (st) => {
          st.appendChild(el("div", "title", "در حال پردازش محتوا و تولید سند Word…"));
          st.appendChild(el("div", "", snap.message || ""));
        });
        lastProgress = snap.message;
        S.pollTimer = setTimeout(pollStep, 240);
        return;
      }
      S.task = null;
      S.pollTimer = null;
      S.genLock = false;
      setBusy(false);
      renderResult(snap && snap.state === "done" ? snap.result : {
        error: "نتیجهٔ این عملیات دیگر در دسترس نیست."
      }, savedContent);
    } catch (e) {
      if (S.task !== taskId) return;
      if (++failures <= 3) {
        S.pollTimer = setTimeout(pollStep, 500 * failures);
        return;
      }
      S.task = null;
      S.pollTimer = null;
      S.genLock = false;
      setBusy(false);
      setStatus("err", (st) => st.appendChild(el("div", "title", "قطع ارتباط هنگام دریافت نتیجه: " + e)));
    }
  }

  S.pollTimer = setTimeout(pollStep, 240);
}

function appendDiagList(container, heading, items){
  if (!Array.isArray(items) || !items.length) return;
  container.appendChild(el("div", "diag-head", heading + " (" + items.length + "):"));
  const ul = document.createElement("ul");
  items.forEach((item) => {
    const li = document.createElement("li");
    if (typeof item === "string") {
      li.textContent = item;
    } else if (item && typeof item === "object") {
      const parts = [];
      if (item.type) parts.push("[" + item.type + "]");
      if (item.line) parts.push("خط " + item.line);
      const detail = item.error || item.message || item.reason || item.source || "";
      if (detail) parts.push(String(detail));
      li.textContent = parts.join(" — ") || JSON.stringify(item);
      if (item.line && Number(item.line) > 0) {
        const ln = Number(item.line);
        li.className = "diag-jump";
        li.title = "کلیک برای پرش به خط " + ln;
        li.addEventListener("click", () => gotoEditorLine(ln, true));
      }
    } else {
      li.textContent = String(item);
    }
    ul.appendChild(li);
  });
  container.appendChild(ul);
}

/* Complete diagnostic list rendering + stale #btn-open reset (fixes BUG-02) */
function renderResult(res, savedContent){
  const btnOpen = $("btn-open");
  if (!res || !res.success) {
    resetLastFile();
    setStatus("err", (st) => {
      st.appendChild(el("div", "title", "خطا در ساخت فایل: " + ((res && res.error) || "خطای ناشناخته در بک‌اند")));
      if (res && res.needs_confirmation) {
        st.appendChild(el("div", "", "برای بررسی دوبارهٔ مقصد و تأیید جایگزینی، دکمهٔ تولید را بزنید."));
      } else if (res && res.error_hint) {
        st.appendChild(el("div", "", "راهکار: " + res.error_hint));
      }
      appendDiagList(st, "جزئیات خطاها", res && res.errors);
    });
    return;
  }
  S.lastFile = res.filepath || "";
  btnOpen.style.display = S.lastFile ? "block" : "none";
  const warns = res.warnings || [], errs = res.errors || [], unsup = res.unsupported_blocks || [];
  const missing = errs.length + unsup.length;
  showToast(missing ? "فایل Word ذخیره شد و بعضی بلوک‌ها رندر نشدند." : "فایل Word با موفقیت ذخیره شد.");
  const mode = (errs.length || warns.length || unsup.length) ? "warn" : "ok";
  setStatus(mode, (st) => {
    st.appendChild(el("div", "title", missing
      ? "فایل ساخته شد و " + missing + " مورد در رندر به بررسی نیاز دارد."
      : "فایل Word با موفقیت تولید شد."));
    if (res.filepath) st.appendChild(el("div", "mono", res.filepath));
    if (res.processing_summary) st.appendChild(el("div", "", res.processing_summary));
    appendDiagList(st, "خطاهای رندر بلوک‌ها", errs);
    appendDiagList(st, "هشدارها", warns);
    appendDiagList(st, "بلوک‌های پشتیبانی‌نشده", unsup);
  });
  if (ed().value === savedContent) markDirty(false);
}

async function openLast(){
  if (!S.lastFile || !hasApi()) return;
  try {
    const r = await api().open_file(S.lastFile);
    if (!r.success) {
      setStatus("err", (st) => st.appendChild(el("div", "title", r.error || "باز کردن فایل ناموفق بود.")));
    }
  } catch (e) {
    setStatus("err", (st) => st.appendChild(el("div", "title", "خطا در باز کردن فایل: " + e)));
  }
}

let dirtyReport = Promise.resolve();
function reportDirty(flag){
  dirtyReport = dirtyReport.then(() => api().set_dirty(flag)).catch(() => {});
}

function markDirty(v){
  const flag = Boolean(v);
  if (window.__mcwDirty !== flag) {
    window.__mcwDirty = flag;
    if (hasApi()) reportDirty(flag);
  }
  if (!flag) {
    clearTimeout(S.draftTimer);
    try { localStorage.removeItem("mcw.draft"); } catch(e) {}
  }
}
function saveDraft(){
  clearTimeout(S.draftTimer);
  if (window.__mcwDirty && ed().value.trim()) {
    LS.set("draft", { content: ed().value, ts: Date.now() });
  }
}
function scheduleDraft(){
  clearTimeout(S.draftTimer);
  S.draftTimer = setTimeout(saveDraft, 700);
}
window.addEventListener("pagehide", saveDraft);
document.addEventListener("visibilitychange", () => { if (document.hidden) saveDraft(); });
window.mcwConfirmClose = function(){
  if (!window.__mcwDirty) return true;
  return confirm("تغییرات ذخیره‌نشده دارید. برنامه بسته شود؟");
};

async function checkFont(){
  if (!hasApi()) return;
  const hint = $("font-hint");
  const seq = ++S.fontSeq;
  const font = $("font_fa").value;
  let installed = null;
  try {
    const res = await api().check_fonts([font]);
    if (res && res[0]) installed = res[0].installed;
  } catch(e) {}
  if (seq !== S.fontSeq) return;
  hint.className = "hint-badge";
  if (installed === false) {
    hint.classList.add("warn");
    hint.textContent = "⚠ این فونت روی سیستم یافت نشد (جایگزین خودکار)";
  } else if (installed === true) {
    hint.classList.add("ok");
    hint.textContent = "✓ فونت روی سیستم نصب است";
  } else {
    hint.textContent = "ℹ وضعیت نصب فونت بررسی نشد";
  }
}

function applyDir(mode){
  const valid = ["auto", "rtl", "ltr"];
  const chosen = valid.includes(mode) ? mode : "auto";
  S.dirMode = chosen;
  const t = ed();
  t.dir = chosen;
  t.style.unicodeBidi = chosen === "auto" ? "" : "normal";
  const lbl = { auto: "خودکار", rtl: "راست‌به‌چپ", ltr: "چپ‌به‌راست" }[chosen] || "خودکار";
  $("btn-dir").textContent = "جهت: " + lbl;
}

/* Pure client UI hydration — runs immediately on DOMContentLoaded (BUG-12) */
function hydrateLocalUi(){
  if (S.uiHydrated) return;
  S.uiHydrated = true;

  applyTheme(S.theme);
  toggleSettingsPanel(Boolean(S.settingsCollapsed));

  const st = LS.get("settings", {}) || {};
  const savedFolder = typeof st.folder === "string" ? st.folder : LS.get("folder", "");
  if (typeof st.fname === "string") $("fname").value = st.fname;
  if (Array.from($("font_fa").options).some((option) => option.value === st.font)) {
    $("font_fa").value = st.font;
  }
  if (typeof savedFolder === "string") $("folder").value = savedFolder;

  clientValidateName();
  applyDir(S.dirMode);
  applyViewMode(S.viewMode);
  applySplitPct(S.splitPct);
  applyZoom(S.previewZoom);
  $("preview-zoom").value = String(S.previewZoom);
  $("btn-sync-scroll").classList.toggle("active", Boolean(S.syncScroll));
  $("btn-sync-scroll").textContent = S.syncScroll ? "⇅ اسکرول هماهنگ: فعال" : "⇅ اسکرول هماهنگ: خاموش";
  $("ed-tab-name").textContent = (($("fname").value || "document").trim() || "document") + ".md";

  const draft = LS.get("draft", null);
  if (draft && typeof draft.content === "string" && draft.content.trim() && !ed().value) {
    ed().value = draft.content;
    markDirty(true);
    setStatus("info", (stEl) => {
      stEl.appendChild(el("div", "title", "پیش‌نویس قبلی بازیابی شد."));
      if (Number.isFinite(draft.ts)) {
        stEl.appendChild(el("div", "", "آخرین ویرایش: " + new Date(draft.ts).toLocaleString("fa-IR")));
      }
    });
  } else {
    statusReady();
  }

  updateLineNumbers();
  updateCursorMeta();
  updateDocumentMeta();
  if (!ed().value.trim()) refreshPreview(false);
}

/* Backend RPC initialization — runs when pywebviewready fires */
async function initBackend(){
  if (S.backendInitialized || !hasApi()) return;
  S.backendInitialized = true;
  hydrateLocalUi();

  if (window.__mcwDirty) {
    reportDirty(true);
  }

  try {
    S.caps = await api().get_capabilities();
    document.querySelectorAll(".btn-item-insert").forEach((b) => {
      const cap = b.getAttribute("data-cap");
      if (cap && S.caps && S.caps.renderers && S.caps.renderers[cap] && !S.caps.renderers[cap].supported) {
        b.disabled = true;
        b.classList.add("unsup");
        b.title = "بک‌اند این قالب را پشتیبانی نمی‌کند (بستهٔ لازم نصب نیست)";
      }
    });
  } catch(e) {}

  if (window.__MCW_PREVIEW || !$("folder").value) {
    try { $("folder").value = await api().get_default_folder(); } catch(e) { $("folder").value = ""; }
  }
  saveSettings();
  checkFont();
  refreshPreview(false);
}

window.addEventListener("pywebviewready", () => { initBackend(); });
window.addEventListener("load", () => { renderMathNodes($("word-page")); });

/* Ready-Elements Persian-normalized search (fixes BUG-10) */
function normalizeSearchText(s){
  return String(s || "")
    .toLowerCase()
    .replace(/ي/g, "ی")
    .replace(/ك/g, "ک")
    .replace(/\u200c/g, " ")
    .replace(/[۰-۹]/g, (d) => String("۰۱۲۳۴۵۶۷۸۹".indexOf(d)))
    .replace(/سه\s*بعدی/g, "3بعدی")
    .replace(/دو\s*بعدی/g, "2بعدی")
    .replace(/\s+/g, " ")
    .trim();
}

function filterReadyItems(q){
  const term = normalizeSearchText(q);
  const terms = term ? term.split(" ") : [];
  let totalVisible = 0;

  document.querySelectorAll("#ready-grid .ready-group").forEach((group) => {
    const titleEl = group.querySelector(".ready-group-title");
    const groupTitle = normalizeSearchText(titleEl ? titleEl.textContent : "");
    let groupVisible = 0;

    group.querySelectorAll(".btn-item-insert").forEach((btn) => {
      const corpus = normalizeSearchText(
        btn.textContent + " " + (btn.getAttribute("data-keywords") || "") + " " + groupTitle
      );
      const match = !terms.length || terms.every((t) => corpus.includes(t));
      btn.style.display = match ? "inline-flex" : "none";
      if (match) { groupVisible++; totalVisible++; }
    });

    group.style.display = groupVisible > 0 ? "" : "none";
  });

  const emptyMsg = $("ready-empty-msg");
  if (emptyMsg) emptyMsg.style.display = totalVisible === 0 ? "block" : "none";
}

/* 3-tier Clipboard Copy (fixes BUG-11) */
async function copyTextReliably(text){
  if (!text) return false;
  if (navigator.clipboard && typeof navigator.clipboard.writeText === "function") {
    try {
      await navigator.clipboard.writeText(text);
      return true;
    } catch(e) {}
  }
  const ta = document.createElement("textarea");
  const previous = document.activeElement;
  try {
    ta.value = text;
    ta.style.position = "fixed";
    ta.style.opacity = "0";
    ta.style.pointerEvents = "none";
    document.body.appendChild(ta);
    ta.focus();
    ta.select();
    const ok = document.execCommand && document.execCommand("copy");
    if (ok) return true;
  } catch(e) {} finally {
    ta.remove();
    if (previous) previous.focus();
  }
  if (hasApi() && typeof api().copy_to_clipboard === "function") {
    try {
      const r = await api().copy_to_clipboard(text);
      if (r && r.success) return true;
    } catch(e) {}
  }
  return false;
}

async function addSpiceModelFiles(files) {
  if (!files.length) return;
  if (files.length > 256 || Array.from(files).reduce((size, file) => size + file.size, 0) > 2000000) {
    showToast("حجم فایل‌های مدل SPICE بیش از حد مجاز است.", true);
    return;
  }
  const sources = Object.create(null);
  const includes = [];
  for (const file of files) {
    const name = file.name;
    if (name in sources || /["'\x00-\x1f]/.test(name)) {
      showToast("نام فایل مدل SPICE تکراری یا نامعتبر است.", true);
      return;
    }
    const contents = await file.text();
    sources[name] = contents;
    const section = /^\s*\.lib\s+(\w+)\s*$/im.exec(contents);
    includes.push(section ? '.lib "' + name + '" ' + section[1] : '.include "' + name + '"');
  }
  const t = ed();
  const selected = t.value.slice(t.selectionStart, t.selectionEnd).trim();
  const netlist = includes.join("\n") + "\n" + (selected || SPICE_TRANSIENT);
  insertAtCursor(circuitBlock("spice", JSON.stringify({netlist, files: sources}, null, 2)), "مدل SPICE");
}

async function showCircuitGraphic(button) {
  const card = button.closest(".doc-visual-card");
  const source = ed().value;
  const line = getNodeStartLine(card);
  button.disabled = true;
  try {
    const result = await api().render_circuit_preview(source, line);
    if (!card.isConnected || source !== ed().value) return;
    if (!result.success) throw new Error(result.error);
    card.querySelector(".vc-graphic")?.remove();
    const figure = el("div", "vc-graphic");
    const img = document.createElement("img");
    img.alt = "خروجی رندر شکل";
    img.src = "data:image/png;base64," + result.png;
    figure.appendChild(img);
    if (result.warnings.length) {
      const warnings = el("ul", "");
      result.warnings.forEach(warning => warnings.appendChild(el("li", "", warning)));
      figure.appendChild(warnings);
    }
    if (result.pcb) {
      const save = el("button", "btn vc-save-pcb", "ذخیرهٔ برد KiCad");
      save.type = "button";
      save.addEventListener("click", async (event) => {
        event.stopPropagation();
        try {
          if (!window.__MCW_PREVIEW && typeof api().save_pcb === "function") {
            const response = await api().save_pcb(result.pcb);
            if (response.success) showToast("فایل برد KiCad ذخیره شد.");
            else if (!response.cancelled) showToast(response.error, true);
          } else {
            const link = document.createElement("a");
            link.href = URL.createObjectURL(new Blob([result.pcb], {type: "text/plain;charset=utf-8"}));
            link.download = "circuit.kicad_pcb";
            link.click();
            setTimeout(() => URL.revokeObjectURL(link.href), 5000);
          }
        } catch (error) {
          showToast(error.message, true);
        }
      });
      figure.appendChild(save);
    }
    card.appendChild(figure);
  } catch (error) {
    showToast(error.message, true);
  } finally {
    button.disabled = false;
  }
}

document.addEventListener("DOMContentLoaded", () => {
  hydrateLocalUi();
  if (hasApi()) initBackend();
  if (window.ResizeObserver) new ResizeObserver(syncLineNumbers).observe(ed());

  const themeDropdown = $("theme-dropdown");
  $("theme-btn-toggle").addEventListener("click", (e) => {
    e.stopPropagation();
    themeDropdown.classList.toggle("show");
  });
  document.querySelectorAll(".theme-option").forEach((btn) => {
    btn.addEventListener("click", () => {
      applyTheme(btn.getAttribute("data-theme-val"));
      themeDropdown.classList.remove("show");
      showToast("نمایهٔ برنامه تغییر کرد.");
    });
  });

  $("settings-header-toggle").addEventListener("click", () => toggleSettingsPanel());

  const readyWrap = $("ready-elements-wrap");
  const readySearch = $("ready-search");
  $("btn-ready-toggle").addEventListener("click", (e) => {
    e.stopPropagation();
    readyWrap.classList.toggle("open");
    if (readyWrap.classList.contains("open")) {
      readySearch.value = "";
      filterReadyItems("");
      setTimeout(() => readySearch.focus(), 40);
    }
  });
  readySearch.addEventListener("click", (e) => e.stopPropagation());
  readySearch.addEventListener("input", () => filterReadyItems(readySearch.value));

  $("ready-grid").addEventListener("click", (ev) => {
    const b = ev.target.closest("button[data-s]");
    if (!b || b.disabled) return;
    const sample = b.getAttribute("data-s");
    if (sample === "spiceFiles") $("spice-model-files").click();
    else insertAtCursor(SAMPLES[sample] || "", b.textContent.trim());
    readyWrap.classList.remove("open");
  });

  document.addEventListener("click", (ev) => {
    if (!ev.target.closest("#theme-dropdown")) themeDropdown.classList.remove("show");
    if (!ev.target.closest("#ready-elements-wrap")) readyWrap.classList.remove("open");
  });

  $("qf-bold").addEventListener("click", () => wrapSelection("**", "**"));
  $("qf-italic").addEventListener("click", () => wrapSelection("*", "*"));
  $("qf-inline-math").addEventListener("click", () => wrapSelection("\\( ", " \\)"));
  $("qf-block-math").addEventListener("click", () => wrapSelection("\n\\[\n  ", "\n\\]\n"));

  $("btn-dir").addEventListener("click", () => {
    const order = ["auto", "rtl", "ltr"];
    S.dirMode = order[(order.indexOf(S.dirMode) + 1) % 3];
    applyDir(S.dirMode);
    LS.set("dir", S.dirMode);
  });

  $("btn-clear").addEventListener("click", async () => {
    if (ed().value.trim()) {
      const yes = await askModal("پاک کردن محتوا", "تمام متن ویرایشگر پاک شود؟", "پاک کن");
      if (!yes) return;
    }
    ed().value = "";
    ed().dispatchEvent(new Event("input", { bubbles: true }));
    resetLastFile();
    refreshPreview(false);
    statusReady();
    ed().focus();
  });

  $("btn-sample-doc").addEventListener("click", async () => {
    if (ed().value.trim()) {
      const yes = await askModal("درج سند نمونه", "متن فعلی ویرایشگر با سند نمونه کامل جایگزین شود؟", "جایگزین کن");
      if (!yes) return;
    }
    ed().value = SAMPLE_FULL_DOC;
    ed().dispatchEvent(new Event("input", { bubbles: true }));
    refreshPreview(false);
    showToast("سند نمونه کامل بارگذاری شد.");
    ed().focus();
  });

  $("mode-split").addEventListener("click", () => applyViewMode("split"));
  $("mode-editor").addEventListener("click", () => applyViewMode("editor"));
  $("mode-preview").addEventListener("click", () => applyViewMode("preview"));
  $("btn-refresh-preview").addEventListener("click", () => refreshPreview(true));
  $("preview-zoom").addEventListener("change", () => applyZoom($("preview-zoom").value));

  $("btn-sync-scroll").addEventListener("click", () => {
    S.syncScroll = !S.syncScroll;
    LS.set("syncScroll", S.syncScroll);
    $("btn-sync-scroll").classList.toggle("active", S.syncScroll);
    $("btn-sync-scroll").textContent = S.syncScroll ? "⇅ اسکرول هماهنگ: فعال" : "⇅ اسکرول هماهنگ: خاموش";
  });

  $("spice-model-files").addEventListener("change", async (ev) => {
    try {
      await addSpiceModelFiles(ev.target.files);
    } catch (error) {
      showToast(error.message, true);
    } finally {
      ev.target.value = "";
    }
  });

  $("word-page").addEventListener("click", (ev) => {
    const button = ev.target.closest(".vc-render");
    if (button && hasApi() && typeof api().render_circuit_preview === "function") {
      showCircuitGraphic(button);
      return;
    }
    const n = ev.target.closest("[data-line-start], [data-line]");
    if (!n) return;
    const line = getNodeStartLine(n);
    if (line > 0) gotoEditorLine(line, true);
  });

  $("preview-viewport").addEventListener("scroll", () => {
    if (S.syncScroll) syncEditorToPreview();
  });

  /* Splitter with mouseup + blur + visibilitychange cleanup (fixes BUG-13) */
  (function setupSplitter(){
    const gutter = $("split-gutter");
    const ws = $("split-workspace");
    let dragging = false;

    const stopDragging = () => {
      if (!dragging) return;
      dragging = false;
      LS.set("splitPct", S.splitPct);
      gutter.classList.remove("dragging");
      document.body.classList.remove("is-dragging");
    };

    const onMove = (clientX) => {
      if (!dragging) return;
      const rect = ws.getBoundingClientRect();
      const width = Math.max(rect.width, 1);
      const isRtl = getComputedStyle(ws).direction === "rtl";
      const offset = isRtl ? (rect.right - clientX) : (clientX - rect.left);
      applySplitPct((offset / width) * 100);
    };

    gutter.addEventListener("mousedown", (ev) => {
      dragging = true;
      gutter.classList.add("dragging");
      document.body.classList.add("is-dragging");
      ev.preventDefault();
    });
    window.addEventListener("mousemove", (ev) => onMove(ev.clientX));
    window.addEventListener("mouseup", stopDragging);
    window.addEventListener("blur", stopDragging);
    document.addEventListener("visibilitychange", () => {
      if (document.hidden) stopDragging();
    });
  })();

  $("btn-gen").addEventListener("click", generate);
  $("btn-open").addEventListener("click", openLast);

  $("btn-copy-folder").addEventListener("click", async () => {
    const val = $("folder").value;
    if (!val) return;
    const ok = await copyTextReliably(val);
    if (ok) showToast("آدرس پوشه در حافظه کپی شد.");
    else showToast("کپی آدرس در حافظه ناموفق بود.", true);
  });

  $("btn-folder").addEventListener("click", async () => {
    if (!hasApi()) return;
    try {
      const r = await api().select_output_folder();
      if (r && r.success) {
        $("folder").value = r.path;
        $("folder-hint").className = "hint-badge ok";
        $("folder-hint").textContent = "✓ پوشه انتخاب شد";
        saveSettings();
        showToast("پوشهٔ ذخیره‌سازی تغییر کرد.");
      } else if (r && r.error) {
        $("folder-hint").className = "hint-badge err";
        $("folder-hint").textContent = r.error;
      }
    } catch(e) {
      showToast("انتخاب پوشه ناموفق بود.", true);
    }
  });

  $("fname").addEventListener("input", () => {
    clientValidateName();
    $("ed-tab-name").textContent = (($("fname").value || "document").trim() || "document") + ".md";
    saveSettings();
  });

  $("font_fa").addEventListener("change", () => {
    checkFont();
    saveSettings();
    refreshPreview(false);
  });

  /* Clear dirty state automatically when editor becomes empty (fixes BUG-14) */
  ed().addEventListener("input", () => {
    const hasContent = Boolean(ed().value.trim());
    markDirty(hasContent);
    if (hasContent) scheduleDraft();
    schedulePreview();
    updateLineNumbers();
    updateCursorMeta();
    updateDocumentMeta();
  });

  ed().addEventListener("scroll", () => {
    syncLineNumbers();
    syncPreviewToEditor();
  });

  ed().addEventListener("keyup", updateCursorMeta);
  ed().addEventListener("click", updateCursorMeta);

  ed().addEventListener("keydown", (ev) => {
    if (ev.isComposing || modalResolve) return;
    if (ev.key === "Tab" && !ev.shiftKey && !ev.ctrlKey && !ev.metaKey && !ev.altKey) {
      ev.preventDefault();
      insertAtCursor("  ");
      return;
    }
    if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "b") {
      ev.preventDefault();
      wrapSelection("**", "**");
    } else if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "i") {
      ev.preventDefault();
      wrapSelection("*", "*");
    } else if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "m") {
      ev.preventDefault();
      if (ev.shiftKey) wrapSelection("\n\\[\n  ", "\n\\]\n");
      else wrapSelection("\\( ", " \\)");
    }
  });

  /* Gate global shortcuts while modal is open (fixes BUG-06) */
  window.addEventListener("keydown", (ev) => {
    const modalOpen = $("modal-bg").classList.contains("show");
    if (ev.key === "Escape") {
      if (modalOpen) {
        ev.preventDefault();
        closeModal(false);
        return;
      }
      readyWrap.classList.remove("open");
      themeDropdown.classList.remove("show");
      return;
    }
    if (modalOpen) {
      if (ev.key === "Tab") {
        ev.preventDefault();
        (document.activeElement === $("modal-ok") ? $("modal-cancel") : $("modal-ok")).focus();
      }
      return;
    }
    if (ev.isComposing) return;

    if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "k") {
      ev.preventDefault();
      $("btn-ready-toggle").click();
      return;
    }
    if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === "s") {
      ev.preventDefault();
      generate();
    }
  });

  $("modal-ok").addEventListener("click", () => closeModal(true));
  $("modal-cancel").addEventListener("click", () => closeModal(false));
  $("modal-bg").addEventListener("click", (ev) => { if (ev.target === $("modal-bg")) closeModal(false); });
});
</script>
</body>
</html>
"""


def main(*, browser: bool = False) -> None:
    headless_linux = sys.platform.startswith("linux") and not (
        os.environ.get("DISPLAY") or os.environ.get("WAYLAND_DISPLAY")
    )
    if browser or headless_linux:
        from preview_server import main as serve_browser

        serve_browser(api=ApiCore(), html=HTML_UI, host="127.0.0.1")
        return

    if not _HAS_WEBVIEW:
        raise SystemExit("برای اجرای دسکتاپ pywebview را نصب کنید. برای حالت مرورگر دستور python app.py --browser را اجرا کنید.")
    api = Api()
    window = webview.create_window(
        title=f"Sarv Studio — سرو (v{APP_VERSION})",
        html=HTML_UI,
        js_api=api,
        width=1380,
        height=900,
        min_size=(960, 660),
        resizable=True,
    )
    api.bind_window(window)

    def on_closing():
        return _confirm_close_if_dirty(api, window)

    window.events.closing += on_closing
    log.info("app started v%s (log=%s)", APP_VERSION, LOG_PATH)
    try:
        webview.start(debug=False)
    except webview.errors.WebViewException as exc:
        raise SystemExit(
            f"راه‌اندازی پنجرهٔ دسکتاپ ناموفق بود.\n{exc}\n"
            "برای حالت مرورگر دستور python app.py --browser را اجرا کنید."
        ) from None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="اجرای سرو در دسکتاپ یا مرورگر")
    parser.add_argument("--browser", action="store_true", help="اجرا در مرورگر")
    main(browser=parser.parse_args().browser)
