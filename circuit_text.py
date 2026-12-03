"""Shape bidirectional circuit labels and export their outlines as SVG paths."""

from __future__ import annotations

import itertools
import unicodedata
from functools import lru_cache
from pathlib import Path
from xml.etree import ElementTree as ET

import uharfbuzz as hb
from bidi import algorithm as bidi
from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen
from fontTools.ttLib import TTFont


@lru_cache(maxsize=4)
def _load_font(path: Path):
    data = path.read_bytes()
    face = hb.Face(data)
    font = hb.Font(face)
    font.scale = (face.upem, face.upem)
    ttfont = TTFont(path)
    return font, ttfont.getGlyphSet(), tuple(ttfont.getGlyphOrder()), face.upem


def _resolve_brackets(storage: dict) -> None:
    # Bidirectional bracket pairs follow the strong text they contain (Unicode N0).
    chars = storage["chars"]
    stack = []
    for i, char in enumerate(chars):
        glyph = char["ch"]
        category = unicodedata.category(glyph)
        if category == "Ps" and glyph in bidi.MIRRORED and len(stack) < 63:
            stack.append(i)
        elif category == "Pe" and glyph in bidi.MIRRORED:
            for j in reversed(range(len(stack))):
                opening = stack[j]
                if (bidi.MIRRORED[chars[opening]["ch"]] == glyph
                        and chars[opening]["level"] == char["level"]):
                    del stack[j:]
                    embedding = "R" if char["level"] % 2 else "L"
                    strong = [{"EN": "R", "AN": "R"}.get(c["type"], c["type"])
                              for c in chars[opening + 1:i] if c["type"] in {"L", "R", "EN", "AN"}]
                    if not strong:
                        break
                    prior = next((c["type"] if c["type"] in {"L", "R"} else "R"
                                  for c in reversed(chars[:opening]) if c["type"] in {"L", "R", "EN", "AN"}), embedding)
                    direction = embedding if embedding in strong else prior
                    char["type"] = chars[opening]["type"] = direction
                    break


def _visual_runs(text: str, styles: list[int], rtl: bool):
    storage = bidi.get_empty_storage()
    storage["base_level"] = int(rtl)
    storage["base_dir"] = "R" if rtl else "L"
    bidi.get_embedding_levels(text, storage)
    for index, character in enumerate(storage["chars"]):
        character["index"] = index
        character["style"] = styles[index]
    bidi.explicit_embed_and_overrides(storage)
    bidi.resolve_weak_types(storage)
    _resolve_brackets(storage)
    bidi.resolve_neutral_types(storage, False)
    bidi.resolve_implicit_levels(storage, False)
    bidi.reorder_resolved_levels(storage, False)
    for (level, style), run in itertools.groupby(storage["chars"], lambda c: (c["level"], c["style"])):
        chars = list(run)
        if level % 2:
            chars.reverse()
        logical = []
        previous = None
        for char in chars:
            index = char["index"]
            if previous is not None and index > previous + 1:
                logical.extend(ch for ch in text[previous + 1:index] if ch in "\u200c\u200d")
            logical.append(char["ch"])
            previous = index
        yield "".join(logical), style, "rtl" if level % 2 else "ltr"


def _outline_label(node: ET.Element, font_path: Path) -> ET.Element | None:
    ns = node.tag.partition("}")[0] + "}" if "}" in node.tag else ""
    if any(child.tag != ns + "tspan" or len(child) for child in node):
        return None
    if node.get("style") or any(key in node.attrib for key in ("dx", "dy", "rotate", "textLength", "baseline-shift")):
        return None

    text = ""
    styles: list[int] = []
    original = node.attrib
    y = float(node.get("y", "0"))
    face_size = float(node.get("font-size", "16").removesuffix("px").removesuffix("pt"))
    spans: list[tuple[float, float, str | None]] = []

    def add_piece(value: str | None, size: float, fill: str | None = None) -> None:
        nonlocal text
        if value:
            styles.extend([len(spans)] * len(value))
            spans.append((y, size, fill))
            text += value

    add_piece(node.text, face_size)
    for child in node:
        if set(child.attrib) - {"dx", "dy", "font-size", "fill"} or child.get("dx"):
            return None
        y += float(child.get("dy", "0"))
        size = float(child.get("font-size", str(face_size)))
        add_piece(child.text, size, child.get("fill"))
        add_piece(child.tail, face_size)
    if not text.strip():
        return None

    # Generated diagram anchors stay in the same position while the glyphs change direction.
    x = float(node.get("x", "0"))
    weight = node.get("font-weight", "")
    bold = font_path.with_name(font_path.stem.replace("-Regular", "") + "-Bold.ttf")
    font_file = bold if weight in {"bold", "700", "800", "900"} and bold.is_file() else font_path
    font, glyphs, names, units = _load_font(font_file)
    paths = []
    advance = 0.0
    rtl = bidi.get_base_level(text) == 1
    for run, style, direction in _visual_runs(text, styles, rtl):
        buffer = hb.Buffer()
        buffer.add_str(run)
        buffer.guess_segment_properties()
        buffer.direction = direction
        if direction == "rtl":
            buffer.language = "fa"
        hb.shape(font, buffer)
        baseline, size, fill = spans[style]
        factor = size / units
        if any(info.codepoint == 0 for info in buffer.glyph_infos):
            return None
        paths.append((baseline, factor, fill, tuple(zip(buffer.glyph_infos, buffer.glyph_positions))))
        advance += sum(pos.x_advance for pos in buffer.glyph_positions) * factor
    anchor = node.get("text-anchor", "start")
    x -= advance * {"middle": 0.5, "end": 1.0}.get(anchor, 0)
    removed = {"font-family", "font-size", "font-weight", "font-style", "text-anchor", "x", "y"}
    group = ET.Element(ns + "g", {key: value for key, value in original.items() if key not in removed})
    group.tail = node.tail
    for baseline, factor, fill, items in paths:
        pen = SVGPathPen(glyphs, ntos=lambda n: f"{n:.3f}".rstrip("0").rstrip(".") or "0")
        for info, pos in items:
            transform = (factor, 0, 0, -factor, x + pos.x_offset * factor, baseline - pos.y_offset * factor)
            glyphs[names[info.codepoint]].draw(TransformPen(pen, transform))
            x += pos.x_advance * factor
        if pen.getCommands():
            path = ET.SubElement(group, ns + "path", {"d": pen.getCommands()})
            if fill is not None:
                path.set("fill", fill)
    return group


def outline_persian_labels(svg: str, font_path: Path, has_rtl) -> str:
    """Replace supported RTL text elements with equivalent glyph paths."""
    root = ET.fromstring(svg)
    changed = False
    for parent in list(root.iter()):
        for index, child in enumerate(list(parent)):
            if child.tag.rsplit("}", 1)[-1] != "text" or not has_rtl("".join(child.itertext())):
                continue
            try:
                outline = _outline_label(child, font_path)
            except (ValueError, AssertionError, OSError, KeyError):
                continue
            if outline is not None:
                parent.remove(child)
                parent.insert(index, outline)
                changed = True
    if not changed:
        return svg
    # ET uses an explicit prefix on the root. Keep the unprefixed form for all rasterizers.
    ns = "http://www.w3.org/2000/svg"
    for node in root.iter():
        if isinstance(node.tag, str) and node.tag.startswith("{" + ns + "}"):
            node.tag = node.tag.partition("}")[2]
        href = node.attrib.pop("{http://www.w3.org/1999/xlink}href", None)
        if href:
            node.set("xlink:href", href)
            root.set("xmlns:xlink", "http://www.w3.org/1999/xlink")
        if node.tag == "style" and node.text and node.text.lstrip().startswith("@font-face"):
            node.clear()
    root.set("xmlns", ns)
    return ET.tostring(root, encoding="unicode")
