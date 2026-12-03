"""Two-layer, grid-based PCB routing with a KiCad board export."""

from __future__ import annotations

import heapq
import itertools
import json
import math
import re
from collections import defaultdict
from dataclasses import dataclass

from circuit_errors import CircuitError


Cell = tuple[int, int, int]
_LAYERS = {"F.Cu": 0, "B.Cu": 1}
_NAME = re.compile(r"[\w-]+(?:\.[\w-]+)?")


@dataclass(frozen=True)
class Pad:
    ref: str
    x: int
    y: int
    diameter: float
    drill: float
    layers: tuple[int, ...]

    def cells(self) -> tuple[Cell, ...]:
        return tuple((self.x, self.y, layer) for layer in self.layers)


@dataclass(frozen=True)
class Keepout:
    lower: tuple[int, int]
    upper: tuple[int, int]
    layers: tuple[int, ...]


@dataclass(frozen=True)
class Board:
    width: int
    height: int
    grid: float
    track: float
    clearance: float
    via: float
    drill: float
    pads: dict[str, Pad]
    nets: dict[str, tuple[str, ...]]
    keepouts: tuple[Keepout, ...]
    title: str


@dataclass(frozen=True)
class PcbResult:
    board: Board
    paths: dict[str, tuple[tuple[Cell, ...], ...]]
    unrouted: tuple[tuple[str, str], ...]

    def kicad(self) -> str:
        return _kicad_board(self)

    def save_kicad(self, path: str) -> None:
        from pathlib import Path

        Path(path).write_text(self.kicad(), encoding="utf-8")


def _board(code: str) -> Board:
    from engine_circuit import _loads_tolerant_json, _number, _numeric_pair, _records

    spec = _loads_tolerant_json(code)
    rect = spec.get("board", {})
    if not isinstance(rect, dict):
        raise CircuitError("board در PCB باید یک شیء JSON باشد")
    grid = _number(rect.get("grid", 0.5), "grid", positive=True)
    trace = _number(rect.get("track_width", 0.3), "track_width", positive=True)
    clearance = _number(rect.get("clearance", 0.25), "clearance", positive=True)
    via = _number(rect.get("via_diameter", 0.8), "via_diameter", positive=True)
    drill = _number(rect.get("via_drill", 0.4), "via_drill", positive=True)
    if via < trace or via <= drill:
        raise CircuitError("قطر via باید دست‌کم به اندازهٔ مسیر و بزرگ‌تر از سوراخ باشد")

    def index(mm: float, key: str) -> int:
        measured = mm / grid
        ticks = round(measured)
        if abs(measured - ticks) > 1e-6:
            raise CircuitError(f"مختصات «{key}» باید روی شبکهٔ {grid:g} mm باشند")
        return ticks

    w = index(_number(rect.get("width"), "width", positive=True), "width")
    h = index(_number(rect.get("height"), "height", positive=True), "height")
    if w < 4 or h < 4 or (w + 1) * (h + 1) > 80_000 or max(w, h) > 500:
        raise CircuitError("ابعاد برد یا تعداد نقاط شبکه بیش از محدودهٔ مسیریاب است")

    def layers(row: dict, key: str) -> tuple[int, ...]:
        name = row.get("layer", "both")
        if name == "both":
            return (0, 1)
        if not isinstance(name, str) or name not in _LAYERS:
            raise CircuitError(f"لایهٔ «{key}» باید F.Cu، B.Cu یا both باشد")
        return (_LAYERS[name],)

    pads = {}

    def add_pad(row: dict, prefix: str = "", offset: tuple[float, float] = (0.0, 0.0)) -> None:
        name = str(row.get("id", ""))
        if _NAME.fullmatch(name) is None:
            raise CircuitError(f"نام پد PCB «{name}» نامعتبر است")
        key = f"{prefix}.{name}" if prefix else name
        at = _numeric_pair(row.get("at"), key)
        x, y = [index(a + b, key) for a, b in zip(at, offset)]
        diameter = _number(row.get("diameter", 1.5), key + " diameter", positive=True)
        layer = layers(row, key)
        hole = (_number(row.get("drill", diameter / 2), key + " drill", positive=True)
                if layer == (0, 1) else 0.0)
        if key in pads or hole >= diameter or diameter < trace:
            raise CircuitError(f"نام یا ابعاد «{key}» در PCB نامعتبر است")
        if min(x, w - x, y, h - y) * grid < diameter / 2 + clearance:
            raise CircuitError(f"پد «{key}» فاصلهٔ کافی از لبهٔ برد ندارد")
        pads[key] = Pad(key, x, y, diameter, hole, layer)

    for row in _records(spec, "pads"):
        add_pad(row)
    components = set()
    for row in _records(spec, "components"):
        name = str(row.get("id", ""))
        if _NAME.fullmatch(name) is None or "." in name or name in components:
            raise CircuitError(f"شناسهٔ قطعهٔ PCB «{name}» نامعتبر است")
        components.add(name)
        at = _numeric_pair(row.get("at"), name)
        rows = _records(row, "pads")
        if not rows:
            raise CircuitError(f"قطعهٔ «{name}» بدون پد است")
        for pad in rows:
            add_pad(pad, name, at)
    if not 2 <= len(pads) <= 144:
        raise CircuitError("برای مسیریابی PCB تعداد پدها باید بین ۲ و ۱۴۴ باشد")

    nets = spec.get("nets", {})
    if not isinstance(nets, dict) or not nets:
        raise CircuitError("nets در PCB باید نگاشت نام نت به پدها باشد")
    used = {}
    for net, terminals in nets.items():
        if not _NAME.fullmatch(net) or not isinstance(terminals, list) or len(terminals) < 2:
            raise CircuitError(f"نت «{net}» باید دست‌کم دو پد داشته باشد")
        for terminal in terminals:
            if not isinstance(terminal, str) or terminal not in pads or terminal in used:
                raise CircuitError(f"پد «{terminal}» در نت «{net}» تعریف‌نشده یا تکراری است")
            used[terminal] = net
    for a, b in itertools.combinations(pads.values(), 2):
        if set(a.layers).intersection(b.layers):
            same_net = a.ref in used and used[a.ref] == used.get(b.ref)
            required = (a.diameter + b.diameter) / 2 + (0 if same_net else clearance)
            if math.hypot(a.x - b.x, a.y - b.y) * grid < required - 1e-8:
                raise CircuitError(f"فاصلهٔ پدهای «{a.ref}» و «{b.ref}» کافی نیست")

    keepouts = []
    for row in _records(spec, "keepouts"):
        x0, y0 = (index(p, "keepout from") for p in _numeric_pair(row.get("from"), "keepout from"))
        x1, y1 = (index(p, "keepout to") for p in _numeric_pair(row.get("to"), "keepout to"))
        active = layers(row, "keepout")
        if not (0 <= x0 < x1 <= w and 0 <= y0 < y1 <= h):
            raise CircuitError("مستطیل keepout باید داخل PCB باشد")
        for pad in pads.values():
            if set(pad.layers).intersection(active):
                near_x, near_y = min(max(pad.x, x0), x1), min(max(pad.y, y0), y1)
                if math.hypot(pad.x - near_x, pad.y - near_y) * grid < pad.diameter / 2 + clearance:
                    raise CircuitError(f"پد «{pad.ref}» با keepout برد برخورد دارد")
        keepouts.append(Keepout((x0, y0), (x1, y1), active))
    return Board(w, h, grid, trace, clearance, via, drill, pads,
                 {n: tuple(p) for n, p in nets.items()}, tuple(keepouts), str(spec.get("title", "")))


class _Grid:
    def __init__(self, board: Board):
        self.board = board
        self.trace_keep: dict[Cell, set[str]] = defaultdict(set)
        self.via_keep: dict[Cell, set[str]] = defaultdict(set)
        self.trace_edge = (board.track / 2 + board.clearance) / board.grid
        self.via_edge = (board.via / 2 + board.clearance) / board.grid
        self.offsets: dict[float, tuple[tuple[int, int], ...]] = {}
        self.remaining = 1_000_000

        for keep in board.keepouts:
            for target, edge in ((self.trace_keep, self.trace_edge + 0.5), (self.via_keep, self.via_edge)):
                if edge >= max(board.width, board.height):
                    raise CircuitError("ابعاد مسیر یا via برای این برد بیش از حد بزرگ است")
                pad = math.ceil(edge)
                x0, y0 = keep.lower
                x1, y1 = keep.upper
                for x in range(max(0, x0 - pad), min(board.width, x1 + pad) + 1):
                    for y in range(max(0, y0 - pad), min(board.height, y1 + pad) + 1):
                        for layer in keep.layers:
                            target[x, y, layer].add("")
        lookup = {terminal: net for net, refs in board.nets.items() for terminal in refs}
        for pad in board.pads.values():
            for cell in pad.cells():
                self.reserve(cell, pad.diameter / 2, lookup.get(pad.ref, ""), pad=True)

    def reserve(self, cell: Cell, radius: float, net: str, *, pad: bool = False, via: bool = False) -> None:
        x, y, layer = cell
        for target, edge, owner in ((self.trace_keep, self.trace_edge + 0.5, net),
                                    (self.via_keep, self.via_edge, "" if pad or via else net)):
            limit = radius / self.board.grid + edge
            if limit not in self.offsets:
                extent = math.ceil(limit)
                self.offsets[limit] = tuple((dx, dy) for dx in range(-extent, extent + 1)
                                            for dy in range(-extent, extent + 1) if dx * dx + dy * dy < limit * limit)
            for dx, dy in self.offsets[limit]:
                nx, ny = x + dx, y + dy
                if 0 <= nx <= self.board.width and 0 <= ny <= self.board.height:
                    target[nx, ny, layer].add(owner)

    def _room(self, cell: Cell, edge: float, occupied: dict[Cell, set[str]], net: str) -> bool:
        x, y, _ = cell
        return (min(x, y, self.board.width - x, self.board.height - y) >= edge
                and all(owner == net for owner in occupied.get(cell, ())))

    def search(self, starts: tuple[Cell, ...], tree: set[Cell], net: str) -> list[Cell] | None:
        x0, y0 = min(p[0] for p in tree), min(p[1] for p in tree)
        x1, y1 = max(p[0] for p in tree), max(p[1] for p in tree)

        def h(p: Cell) -> int:
            return max(x0 - p[0], 0, p[0] - x1) + max(y0 - p[1], 0, p[1] - y1)

        costs = {(p, 0): 0.0 for p in starts}
        parents = {(p, 0): None for p in starts}
        queue = [(h(p), 0.0, p, 0) for p in starts]
        heapq.heapify(queue)
        while queue and self.remaining > 0:
            _, cost, cell, prior = heapq.heappop(queue)
            state = (cell, prior)
            if cost != costs.get(state):
                continue
            self.remaining -= 1
            if cell in tree:
                path = []
                while state is not None:
                    path.append(state[0])
                    state = parents[state]
                return path[::-1]
            x, y, layer = cell
            other = x, y, 1 - layer
            neighbors = [((x - 1, y, layer), 1), ((x + 1, y, layer), 1),
                         ((x, y - 1, layer), 2), ((x, y + 1, layer), 2)]
            if all(self._room(p, self.via_edge, self.via_keep, net) for p in (cell, other)):
                neighbors.append((other, 3))
            for nxt, axis in neighbors:
                if not self._room(nxt, self.trace_edge, self.trace_keep, net):
                    continue
                new = cost + (16 if axis == 3 else 1 + (0.3 if prior not in {0, 3, axis} else 0))
                step = nxt, axis
                if new < costs.get(step, float("inf")):
                    costs[step] = new
                    parents[step] = state
                    heapq.heappush(queue, (new + h(nxt), new, nxt, axis))
        return None


def _compact(path: list[Cell]) -> tuple[Cell, ...]:
    points = [path[0]]
    for a, b, c in zip(path, path[1:], path[2:]):
        if not (a[2] == b[2] == c[2] and (a[0] == b[0] == c[0] or a[1] == b[1] == c[1])):
            points.append(b)
    if len(path) > 1:
        points.append(path[-1])
    return tuple(points)


def route_pcb(code: str) -> PcbResult:
    """Route nets with obstacle clearance, automatic vias and partial-route reporting."""
    board = _board(code)
    if board.via / board.grid > 100 or board.clearance / board.grid > 50:
        raise CircuitError("ابعاد via یا فاصلهٔ مس در مقایسه با شبکهٔ PCB بیش از حد بزرگ است")

    def span(refs: tuple[str, ...]) -> int:
        positions = [board.pads[p] for p in refs]
        return max(p.x for p in positions) - min(p.x for p in positions) + max(p.y for p in positions) - min(p.y for p in positions)

    order = sorted(board.nets, key=lambda n: (-len(board.nets[n]), -span(board.nets[n]), n))
    best = None
    for net_order in (order, order[::-1]):
        grid = _Grid(board)
        paths = {net: [] for net in board.nets}
        unrouted = []
        for net in net_order:
            first, *refs = board.nets[net]
            tree = set(board.pads[first].cells())
            for ref in refs:
                pad = board.pads[ref]
                routed = grid.search(pad.cells(), tree, net)
                if routed is None:
                    unrouted.append((net, ref))
                    continue
                tree.update(routed)
                tree.update(pad.cells())
                paths[net].append(_compact(routed))
                for cell in routed:
                    grid.reserve(cell, board.track / 2, net)
                for a, b in zip(routed, routed[1:]):
                    if a[2] != b[2]:
                        for cell in (a, b):
                            grid.reserve(cell, board.via / 2, net, via=True)
        result = PcbResult(board, {key: tuple(value) for key, value in paths.items()}, tuple(unrouted))
        if best is None or len(result.unrouted) < len(best.unrouted):
            best = result
        if not result.unrouted:
            break
    return best


def _copper(result: PcbResult):
    """Yield unique straight track segments and vias per routed net."""
    for net, routes in result.paths.items():
        emitted = set()
        for path in routes:
            for a, b in zip(path, path[1:]):
                key = tuple(sorted((a, b)))
                if key not in emitted:
                    emitted.add(key)
                    yield net, a, b


def pcb_svg(result: PcbResult) -> str:
    from engine_circuit import Svg

    board = result.board
    factor = min(660 / board.width, 500 / board.height)
    width, height = board.width * factor, board.height * factor
    svg = Svg(width + 76, height + 106)
    svg.rect(0, 0, width + 76, height + 106, fill="white", stroke=None, sw=0)
    svg.text((width + 76) / 2, 24, board.title or "مسیرکشی PCB", size=15)
    svg.rect(38, 40, width, height, fill="#ecfdf5", stroke="#166534", sw=1.6, rx=4)
    colors = ("#a82c23", "#194ba2")

    def pos(x: int, y: int) -> tuple[float, float]:
        return 38 + x * factor, 40 + y * factor

    for keep in board.keepouts:
        x, y = pos(*keep.lower)
        w, h = pos(*keep.upper)
        ink = colors[keep.layers[0]] if len(keep.layers) == 1 else "#667786"
        sides = " / ".join(tuple(_LAYERS)[layer] for layer in keep.layers)
        svg.rect(x, y, w - x, h - y, fill="#dde2e4", stroke=ink, sw=1.6,
                 dash="5 3" if keep.layers == (1,) else None)
        svg.text((x + w) / 2, (y + h) / 2 + 3, sides, size=9, fill=ink, halo=2.2)
    for _, a, b in _copper(result):
        ax, ay = pos(*a[:2])
        bx, by = pos(*b[:2])
        if a[2] == b[2]:
            svg.line(ax, ay, bx, by, stroke=colors[a[2]], sw=max(1.3, board.track / board.grid * factor),
                     dash="5 3" if a[2] else None)
        else:
            svg.circle(ax, ay, board.via / board.grid * factor / 2, fill="#fde68a", stroke="#713f12", sw=1)
    failed = {ref for _, ref in result.unrouted}
    for net, ref in result.unrouted:
        first, pad = board.pads[board.nets[net][0]], board.pads[ref]
        svg.line(*pos(first.x, first.y), *pos(pad.x, pad.y), stroke="#dc2626", sw=1, dash="2 4")
    for pad in board.pads.values():
        x, y = pos(pad.x, pad.y)
        radius = pad.diameter / board.grid * factor / 2
        svg.circle(x, y, radius, fill="#fde68a", stroke="#dc2626" if pad.ref in failed else "#713f12", sw=1.5)
        if pad.drill:
            svg.circle(x, y, pad.drill / board.grid * factor / 2, fill="white", stroke="none", sw=0)
        svg.text(x, y - radius - 4, pad.ref, size=9, fill="#1e293b", halo=2.2)
    for i, layer in enumerate(_LAYERS):
        x, y = 44 + i * 75, height + 57
        svg.line(x, y, x + 17, y, stroke=colors[i], sw=2.4, dash="5 3" if i else None)
        svg.text(x + 24, y + 4, layer, anchor="start", size=10, fill=colors[i])
    svg.text((width + 76) / 2, height + 82, f"{board.width * board.grid:g} × {board.height * board.grid:g} mm", size=10)
    return svg.finish()


def _kicad_board(result: PcbResult) -> str:
    board = result.board
    ids = {net: i + 1 for i, net in enumerate(board.nets)}
    pad_net = {p: n for n, refs in board.nets.items() for p in refs}

    def q(value: str) -> str:
        return json.dumps(value, ensure_ascii=False)

    def mm(x: int, y: int) -> str:
        return f"{x * board.grid:.6f} {y * board.grid:.6f}"

    content = ["(kicad_pcb (version 20240108) (generator sarv_studio)",
               '  (general (thickness 1.6))', '  (paper "A4")',
               '  (layers (0 "F.Cu" signal) (31 "B.Cu" signal) (44 "Edge.Cuts" user))',
               '  (setup (pad_to_mask_clearance 0))', '  (net 0 "")']
    content += [f"  (net {i} {q(net)})" for net, i in ids.items()]
    content.append(f'  (gr_rect (start 0 0) (end {mm(board.width, board.height)}) '
                   '(stroke (width 0.05) (type default)) (fill none) (layer "Edge.Cuts"))')
    for keep in board.keepouts:
        x0, y0 = keep.lower
        x1, y1 = keep.upper
        layers = " ".join(q(tuple(_LAYERS)[i]) for i in keep.layers)
        corners = " ".join(f"(xy {mm(x, y)})" for x, y in ((x0, y0), (x1, y0), (x1, y1), (x0, y1)))
        content.append(f'  (zone (net 0) (net_name "") (layers {layers}) (hatch edge 0.5)'
                       ' (keepout (tracks not_allowed) (vias not_allowed) (pads not_allowed)'
                       f' (copperpour not_allowed) (footprints allowed)) (polygon (pts {corners})))')
    footprints: dict[str, list[Pad]] = defaultdict(list)
    for pad in board.pads.values():
        group, _, _ = pad.ref.rpartition(".")
        footprints[group or pad.ref].append(pad)
    for group, pads in footprints.items():
        origin = pads[0]
        layer = "B.Cu" if all(p.layers == (1,) for p in pads) else "F.Cu"
        content.append(f'  (footprint "Sarv_Pads" (layer "{layer}") (at {mm(origin.x, origin.y)})')
        content.append(f'    (property "Reference" {q(group)} (at 0 -2 0) (layer "{layer}")'
                       ' (hide yes) (effects (font (size 1 1) (thickness 0.15))))')
        for pad in pads:
            kind = "thru_hole" if pad.drill else "smd"
            layers = '"*.Cu" "*.Mask"' if pad.drill else f'"{tuple(_LAYERS)[pad.layers[0]]}"'
            drill = f"(drill {pad.drill:g}) " if pad.drill else ""
            net = pad_net.get(pad.ref, "")
            content.append(f'    (pad {q(pad.ref.split(".")[-1])} {kind} circle'
                           f' (at {mm(pad.x - origin.x, pad.y - origin.y)}) (size {pad.diameter:g} {pad.diameter:g})'
                           f' {drill}(layers {layers}) (net {ids.get(net, 0)} {q(net)}))')
        content.append("  )")
    for net, a, b in _copper(result):
        if a[2] == b[2]:
            content.append(f'  (segment (start {mm(*a[:2])}) (end {mm(*b[:2])}) (width {board.track:g})'
                           f' (layer "{tuple(_LAYERS)[a[2]]}") (net {ids[net]}))')
        else:
            content.append(f'  (via (at {mm(*a[:2])}) (size {board.via:g}) (drill {board.drill:g})'
                           f' (layers "F.Cu" "B.Cu") (net {ids[net]}))')
    return "\n".join((*content, ")", ""))
