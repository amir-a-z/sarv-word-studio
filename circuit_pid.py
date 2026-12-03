"""Equipment, process lines and instrumentation for textual P&IDs."""

from __future__ import annotations

import re
from collections import defaultdict, deque
from dataclasses import dataclass

from circuit_errors import CircuitError


_SYMBOLS = {"tank", "vessel", "pump", "compressor", "exchanger", "valve", "control-valve",
            "check-valve", "filter", "reactor", "mixer", "source", "sink"}
_PORTS = {"in": "west", "out": "east", "top": "north", "bottom": "south",
          "west": "west", "east": "east", "north": "north", "south": "south"}
_ID = r"[A-Za-z][\w-]*"
_ENDPOINT = rf"{_ID}(?:\.[A-Za-z]+)?(?::-?(?:\d+(?:\.\d+)?|\.\d+))?"
_LINK = re.compile(rf"^(pipe|signal)\s+({_ENDPOINT})\s*(->|--)\s*({_ENDPOINT})(?:\s*:\s*(.+))?$", re.I)


@dataclass(frozen=True)
class _Equipment:
    id: str
    kind: str
    tag: str
    title: str
    position: tuple[float, float] | None


@dataclass(frozen=True)
class _Link:
    kind: str
    source: str
    target: str
    direction: bool
    label: str


def _draw_symbol(svg, kind: str, tag: str, x: float, y: float) -> None:
    stroke = "#24394d"
    line = dict(stroke=stroke, sw=2.1)
    shape = dict(**line, fill="#ffffff")
    if kind in {"tank", "vessel", "reactor"}:
        svg.rect(x - 31, y - 25, 62, 50, rx=10 if kind != "tank" else 3, **shape)
        if kind == "tank":
            svg.line(x - 30, y + 9, x + 30, y + 9, stroke="#167f9a", sw=1.5)
            svg.line(x - 30, y - 20, x + 30, y - 20, **line)
        elif kind == "reactor":
            svg.line(x, y - 24, x, y + 9, **line)
            svg.line(x - 12, y + 15, x + 12, y + 3, **line)
    elif kind in {"pump", "compressor"}:
        svg.circle(x, y, 22, **shape)
        svg.poly([(x - 11, y - 11), (x + 12, y), (x - 11, y + 11)], stroke=stroke, sw=1.3, fill="#24394d")
        if kind == "compressor":
            svg.line(x + 9, y - 9, x + 9, y + 9, **line)
        else:
            svg.poly([(x - 11, y + 20), (x - 20, y + 27), (x + 19, y + 27), (x + 11, y + 20)],
                     **shape)
    elif kind in {"valve", "control-valve", "check-valve"}:
        svg.poly([(x - 22, y - 12), (x + 22, y + 12), (x + 22, y - 12), (x - 22, y + 12)], **shape)
        if kind == "control-valve":
            svg.line(x, y, x, y - 17, **line)
            svg.path(f"M {x - 11} {y - 17} A 11 8 0 0 1 {x + 11} {y - 17} Z", **shape)
        elif kind == "check-valve":
            svg.line(x + 7, y - 11, x + 7, y + 11, **line)
    elif kind in {"exchanger", "mixer", "filter"}:
        svg.circle(x, y, 22, **shape)
        if kind == "exchanger":
            svg.poly([(x - 15, y + 12), (x - 4, y - 9), (x + 3, y + 8), (x + 16, y - 12)],
                     close=False, **line)
        elif kind == "mixer":
            svg.line(x, y - 21, x, y + 5, **line)
            svg.line(x - 12, y + 11, x + 12, y - 1, **line)
        else:
            svg.line(x - 14, y + 14, x + 14, y - 14, dash="3 3", **line)
    elif kind == "instrument":
        svg.circle(x, y, 23, **shape)
        svg.line(x - 22, y, x + 22, y, **line)
        code, number = re.match(r"^([A-Za-z-]+)(.*)$", tag).groups()
        svg.text(x, y - 6, code, size=9)
        svg.text(x, y + 13, number.lstrip("-") or tag, size=9)
    else:
        offset = 1 if kind == "source" else -1
        svg.poly([(x - 23 * offset, y - 10), (x + 13 * offset, y - 10),
                  (x + 23 * offset, y), (x + 13 * offset, y + 10), (x - 23 * offset, y + 10)], **shape)


def parse_pid(code: str):
    """Parse equipment and instrument declarations and route process and signal links."""
    from engine_circuit import BlockBox, Schematic, Svg, _crosses_block, _number, _route_block_connection

    sch = Schematic()
    equipment: dict[str, _Equipment] = {}
    links: list[_Link] = []
    declaration = re.compile(
        rf"^(equipment|instrument)\s+({_ID})\s+([A-Za-z][\w-]*)"
        r"(?:\s+at\s*\(\s*([^,]+),\s*([^\)]+)\))?(?:\s*:\s*(.+))?$", re.I,
    )
    for number, line in enumerate(code.splitlines(), 1):
        text = line.strip()
        if not text or text.startswith(("#", "//")):
            continue
        title = re.fullmatch(r"title\s*[:=]\s*(.+)", text, re.I)
        if title:
            sch.title = title[1].strip()
            continue
        match = declaration.fullmatch(text)
        if match:
            domain, name, kind, x, y, label = match.groups()
            symbol = "instrument" if domain.casefold() == "instrument" else kind.casefold()
            if name in equipment or symbol not in _SYMBOLS | {"instrument"}:
                raise CircuitError(f"خط {number} P&ID: شناسهٔ تکراری یا نماد ناشناخته «{name}»")
            at = (_number(x, "x"), _number(y, "y")) if x is not None else None
            if at and max(map(abs, at)) > 60:
                raise CircuitError(f"خط {number} P&ID: مختصات تجهیز بیش از حد بزرگ است")
            tag = kind.upper() if symbol == "instrument" else name
            equipment[name] = _Equipment(name, symbol, tag, label or "", at)
            continue
        match = _LINK.fullmatch(text)
        if not match:
            raise CircuitError(f"خط {number} P&ID: دستور «{text}» شناخته نشد")
        kind, src, mark, dst, label = match.groups()
        links.append(_Link(kind.lower(), src, dst, mark == "->", label or ""))
    if not equipment or len(equipment) > 160 or len(links) > 320:
        raise CircuitError("تعداد تجهیزات یا خطوط برای P&ID نامعتبر است")

    def endpoint(token: str, default: str) -> tuple[str, str, float]:
        port, _, offset = token.partition(":")
        name, _, side = port.partition(".")
        direction = _PORTS.get(side.lower(), default if not side else None)
        fraction = float(offset or 0)
        if name not in equipment or direction is None or abs(fraction) > 0.45:
            raise CircuitError(f"پورت «{token}» در P&ID نامعتبر است")
        return name, direction, fraction

    pipes = []
    neighbors: dict[str, set[str]] = defaultdict(set)
    indegree = {name: 0 for name in equipment}
    for link in links:
        source, target = endpoint(link.source, "east"), endpoint(link.target, "west")
        pipes.append((link, source, target))
        if link.kind == "pipe" and link.direction and source[0] != target[0] and target[0] not in neighbors[source[0]]:
            neighbors[source[0]].add(target[0])
            indegree[target[0]] += 1
    ready = deque(name for name, count in indegree.items() if count == 0)
    ranks = dict.fromkeys(equipment, 0)
    remaining = set(equipment)
    while remaining:
        name = ready.popleft() if ready else min(remaining)
        remaining.remove(name)
        for child in sorted(neighbors[name] & remaining):
            ranks[child] = max(ranks[child], ranks[name] + 1)
            indegree[child] -= 1
            if indegree[child] == 0:
                ready.append(child)

    svg = Svg(10, 10)
    bounds: dict[str, BlockBox] = {}
    positions: list[tuple[float, float]] = []
    rows: dict[int, int] = defaultdict(int)
    for name in sorted(equipment, key=lambda n: equipment[n].position is None):
        part = equipment[name]
        if part.position is not None:
            x, y = part.position
            at = x * 170, -y * 128
            if any(abs(at[0] - x) < 126 and abs(at[1] - y) < 90 for x, y in positions):
                raise CircuitError(f"تجهیز «{name}» با تجهیز دیگری هم‌پوشانی دارد")
        else:
            col = ranks[name]
            at = col * 170, rows[col] * 128
            while any(abs(at[0] - x) < 135 and abs(at[1] - y) < 96 for x, y in positions):
                rows[col] += 1
                at = col * 170, rows[col] * 128
            rows[col] += 1
        positions.append(at)
        x, y = at
        bounds[name] = BlockBox(name, x - 49, y - 38, 98, 76, "")
        sch.extra_bounds.append(bounds[name].bbox)
        _draw_symbol(svg, part.kind, part.tag, x, y)
        sch.add_label((x, y + 43), f"{name} · {part.title}" if part.title else name,
                      size=11, pinned=True)

    def port_at(port: tuple[str, str, float]):
        name, side, offset = port
        box = bounds[name]
        end = box.anchor(side, offset)
        cx, cy = box.anchor("center")
        elbow = (cx, end[1]) if side in {"east", "west"} else (end[0], cy)
        # Symbols are painted over the leads. Starting at the center guarantees
        # contact even when the offset puts the outer port beyond a round icon.
        return end, [(cx, cy), elbow]

    for link, a, b in pipes:
        start, lead_a = port_at(a)
        end, lead_b = port_at(b)
        if start == end:
            raise CircuitError(f"ابتدا و انتهای خط «{link.source}» یکی است")
        obstacles = list(bounds.values())
        routed, label_at, anchor = _route_block_connection(start, a[1], end, b[1], obstacles)
        if _crosses_block(routed, obstacles):
            sch.notes.append(f"مسیر آزاد بین «{link.source}» و «{link.target}» پیدا نشد")
        signal = link.kind == "signal"
        # Include the symbol leads so the printed lines touch the equipment.
        path = [*lead_a, *routed, *reversed(lead_b)]
        sch.add_wire(path, no_junction=True, dashed=signal, arrow_mid=link.direction,
                     sw=1.5 if signal else 2.4, color="#775689" if signal else "#24394d")
        if link.label:
            sch.add_label(label_at, link.label, size=10, anchor=anchor)
    sch.extra_svg.extend(svg.body)
    return sch
