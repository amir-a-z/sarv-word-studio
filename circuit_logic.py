"""Event-driven four-state logic simulation over the schematic's netlist."""

from __future__ import annotations

import heapq
import itertools
import re
from collections import defaultdict
from dataclasses import dataclass

from circuit_errors import CircuitError
from circuit_timing import read_scenario, time_ticks
from circuit_waveforms import Waveform


_BITWISE = {"AND", "NAND", "OR", "NOR", "XOR", "XNOR", "BUF", "NOT", "SCHMITT", "TRI"}
_CLOCKED = {"DFF", "SRFF", "JKFF", "TFF", "COUNTER", "SHIFTREG"}
_SUPPORTED = _BITWISE | _CLOCKED | {
    "BIT", "PACK", "LATCH", "MV_BI", "MUX2", "MUX4", "MUX8", "DEMUX4",
    "DEC24", "DEC38", "ENC83", "COMP", "HADD", "FADD", "ALU", "BUF8", "TRI8",
}
_CONSTANTS = {"LOW": "0", "GND": "0", "HIGH": "1", "VCC": "1", "VDD": "1"}


@dataclass(frozen=True)
class LogicResult:
    title: str
    signals: dict[str, tuple[tuple[float, str], ...]]

    def waveforms(self) -> list[Waveform]:
        return [Waveform(name, [t for t, _ in data], [v for _, v in data])
                for name, data in self.signals.items()]


def _stimulus_value(text: str, width: int) -> str:
    token = text.upper()
    if token in {"X", "Z"}:
        return token * width
    if token.startswith("0B"):
        bits = token[2:]
    elif re.fullmatch(r"(?:[01XZ]+)", token) and len(token) == width:
        bits = token
    elif re.fullmatch(r"(?:0X[0-9A-F]+|[0-9]+)", token) and len(token) <= 64:
        bits = format(int(token[2:], 16) if token.startswith("0X") else int(token), "b")
    else:
        raise CircuitError(f"مقدار منطقی «{text}» نامعتبر است")
    if not bits or re.fullmatch(r"[01XZ]+", bits) is None or len(bits) > width:
        raise CircuitError(f"مقدار «{text}» در عرض {width} بیت جا نمی‌گیرد")
    return bits.rjust(width, "0")


def _invert(bit: str) -> str:
    return {"0": "1", "1": "0"}.get(bit, "X")


def _bits(value: str) -> int | None:
    return int(value, 2) if all(bit in "01" for bit in value) else None


def _bitwise(fn: str, values: list[str]) -> str:
    if fn in {"BUF", "SCHMITT"}:
        return values[0]
    if fn == "NOT":
        return "".join(map(_invert, values[0]))
    result = []
    for vector in zip(*values):
        if fn in {"AND", "NAND"}:
            bit = "0" if "0" in vector else ("1" if all(v == "1" for v in vector) else "X")
        elif fn in {"OR", "NOR"}:
            bit = "1" if "1" in vector else ("0" if all(v == "0" for v in vector) else "X")
        else:
            bit = str(vector.count("1") % 2) if all(v in "01" for v in vector) else "X"
        result.append(_invert(bit) if fn in {"NAND", "NOR", "XNOR"} else bit)
    return "".join(result)


def _truth(fn: str, args: dict[str, str], input_pins: list[str], output_pins: list[str]) -> dict[str, str]:
    def get(pin: str, default: str = "X") -> str:
        return args.get(pin, default)

    if fn.startswith("MUX"):
        size = int(fn[3:])
        selected = _bits(get("S") if size == 2 else "".join(get(f"S{i}") for i in reversed(range(size.bit_length() - 1))))
        choices = [get(f"I{i}") for i in range(size)]
        return {"Y": choices[selected] if selected is not None else (choices[0] if len(set(choices)) == 1 else "X")}
    if fn == "DEMUX4":
        selected = _bits(get("S1") + get("S0"))
        return {p: "X" if selected is None else (get("D") if i == selected else "0")
                for i, p in enumerate(output_pins)}
    if fn.startswith("DEC"):
        enabled = get("EN", "1")
        selected = _bits("".join(get(p) for p in reversed(input_pins) if p != "EN"))
        return {p: "0" if enabled == "0" else ("X" if enabled != "1" or selected is None else str(int(i == selected)))
                for i, p in enumerate(output_pins)}
    if fn == "ENC83":
        inputs = [get(p) for p in input_pins]
        active = next((i for i in reversed(range(8)) if inputs[i] == "1"), None)
        if any(b not in "01" for b in inputs):
            return {p: "X" for p in output_pins}
        result = active if active is not None else 0
        return {**{f"A{i}": str((result >> i) & 1) for i in range(3)}, "V": str(int(active is not None))}
    if fn == "COMP":
        a, b = _bits(get("A1") + get("A0")), _bits(get("B1") + get("B0"))
        return ({"EQ": str(int(a == b)), "GT": str(int(a > b)), "LT": str(int(a < b))}
                if a is not None and b is not None else {p: "X" for p in output_pins})
    if fn in {"HADD", "FADD", "ALU"}:
        a, b, cin = _bits(get("A")), _bits(get("B")), _bits(get("Cin", "0"))
        select = _bits(get("S1") + get("S0")) if fn == "ALU" else 0
        if None in {a, b, cin, select}:
            return {p: "X" for p in output_pins}
        total = (a + b + cin, a & b, a | b, a ^ b)[select]
        bits = (str(total % 2), str(total // 2), str(int(total % 2 == 0)))
        return dict(zip(output_pins, bits))
    if fn in {"TRI8", "BUF8"}:
        enabled = get("EN") if fn == "TRI8" else get("OE", "1")
        data = (get("A"),) if fn == "TRI8" else (get("A1"), get("A2"))
        return {pin: val if enabled == "1" else ("Z" if enabled == "0" else "X")
                for pin, val in zip(output_pins, data)}
    raise CircuitError(f"مدل شبیه‌سازی «{fn}» تعریف نشده است")


def _sequential(fn: str, args: dict[str, str], state: dict[str, str], width: int) -> dict[str, str]:
    clk = args.get("CLK", "X")
    rising = state.get("clock", "X") == "0" and clk == "1"
    state["clock"] = clk
    q = state.get("q", "X" * width)
    rst = args.get("RST_N", "1")
    if rst == "0" and fn in {"DFF", "COUNTER"}:
        q = "0" * width
    elif fn == "LATCH":
        if args.get("EN") == "1":
            q = args.get("D", "X" * width)
    elif (fn == "SRFF" and rising) or fn == "MV_BI":
        pair = args.get("S", "X") + args.get("R", "X")
        q = {"10": "1", "01": "0", "00": q}.get(pair, "X")
    elif rising and fn == "DFF":
        q = args.get("D", "X" * width)
    elif rising and fn in {"JKFF", "TFF"}:
        pair = args.get("J", "X") + args.get("K", "X")
        q = ({"10": "1", "01": "0", "00": q, "11": _invert(q)}.get(pair, "X") if fn == "JKFF"
             else {"1": _invert(q), "0": q}.get(args.get("T"), "X"))
    elif rising and fn == "COUNTER":
        enable = args.get("EN", "1")
        count = _bits(q)
        if enable != "0":
            q = format((count + 1) % 16, "04b") if enable == "1" and count is not None else "XXXX"
    elif rising and fn == "SHIFTREG":
        q = q[1:] + args.get("SI", args.get("D", "X"))
    state["q"] = q
    if fn in {"COUNTER", "SHIFTREG"}:
        result = {f"Q{i}": bit for i, bit in enumerate(reversed(q))}
        if fn == "COUNTER":
            result["RCO"] = "X" if _bits(q) is None else str(int(q == "1111"))
        return result
    return {"Q": q, "Q'": "".join(map(_invert, q))}


def simulate_logic(code: str) -> LogicResult:
    """Apply simultaneous stimuli, positive-edge state changes and inertial delays."""
    from engine_circuit import _compile_logic, _split_bus_token

    scene = read_scenario(code, "ns", {"DELAY", "INIT"})
    program = _compile_logic(scene.circuit, scene.watch)
    if len(program.statements) > 2000:
        raise CircuitError("تعداد گیت‌های شبیه‌سازی بیش از حد مجاز است")
    names = list(dict.fromkeys(_split_bus_token(name)[0] for name in scene.watch)) or program.outputs or program.inputs
    if not names or len(names) > 24:
        raise CircuitError("برای نمودار منطقی ۱ تا ۲۴ سیگنال قابل مشاهده انتخاب کنید")
    watched = {name: program.source(name) for name in names}
    default_delay = time_ticks(scene.settings.get("DELAY", "1"), "ns")
    gate_names = {rec["id"] for rec in program.statements}
    for key in scene.settings:
        setting, _, name = key.partition(" ")
        if (setting == "INIT" and not name) or (name and name not in gate_names):
            raise CircuitError(f"تنظیم «{key}» به گیت تعریف‌نشده اشاره می‌کند")

    def get_constant(name: str) -> str:
        key = name.upper()
        return key[2:] if key.startswith("0B") else _CONSTANTS.get(key, key)

    def bus_width(token: str) -> int:
        canonical = token
        if "." in token:
            component, pin = token.split(".", 1)
            canonical = component + "." + pin.lower()
        return len(program.buses.get(token, program.buses.get(canonical, (0,))))

    values = {(None, name): "X" * bus_width(name) for name in program.inputs}
    widths = {key: len(bits) for key, bits in values.items()}
    declared = set(widths)
    offsets: list[int] = []
    inputs: list[dict[str, tuple[int | None, str]]] = []
    subscribers: dict[tuple[int | None, str], set[int]] = defaultdict(set)
    stores: list[dict[str, str]] = []

    for idx, rec in enumerate(program.statements):
        fn, ident = rec["fname"], rec["id"]
        if fn not in _SUPPORTED:
            raise CircuitError(f"مدل شبیه‌سازی «{fn}» برای گیت «{ident}» تعریف نشده است")
        setting = scene.settings.get(f"DELAY {ident}")
        offsets.append(time_ticks(setting, "ns") if setting is not None else (0 if "bit" in rec else default_delay))
        if offsets[-1] <= 0 and "bit" not in rec:
            raise CircuitError(f"تأخیر گیت «{ident}» باید مثبت باشد")
        bound = {pin: program.source(name) for pin, name in rec["pin_args"]}
        inputs.append(bound)
        for key in bound.values():
            subscribers[key].add(idx)
        stores.append({})
        for i, pin in enumerate(rec["output_pins"]):
            aliased = rec["outs"][i] if i < len(rec["outs"]) else f"{ident}.{pin}"
            width = max(bus_width(aliased), bus_width(f"{ident}.{pin}"))
            widths[idx, pin] = width
            if aliased in program.buses or f"{ident}.{pin.lower()}" in program.buses:
                declared.add((idx, pin))

    def width_of(key: tuple[int | None, str]) -> int:
        if key in widths:
            return widths[key]
        return len(get_constant(key[1]))

    # Vector gates infer a common width from declared outputs and upstream vectors.
    pending_widths = set(range(len(program.statements)))
    while pending_widths:
        idx = pending_widths.pop()
        rec = program.statements[idx]
        fn = rec["fname"]
        if fn not in _BITWISE | {"PACK", "DFF", "LATCH", "MUX2", "MUX4", "MUX8", "TRI8"}:
            continue
        members = [width_of(key) for pin, key in inputs[idx].items()
                   if pin not in {"CLK", "EN", "RST_N", "S", "S0", "S1", "S2"}]
        for pin in rec["output_pins"]:
            key = idx, pin
            inferred = sum(members) if fn == "PACK" else max([widths[key], *members])
            if inferred > 64:
                raise CircuitError("عرض باس منطقی بیش از ۶۴ بیت است")
            if inferred != widths[key]:
                if key in declared:
                    raise CircuitError(f"عرض سیگنال «{rec['id']}.{pin}» با عرض باس تعریف‌شده سازگار نیست")
                widths[key] = inferred
                pending_widths.update(subscribers[key])
    for key, width in widths.items():
        values[key] = "X" * width

    for idx, rec in enumerate(program.statements):
        initial = scene.settings.get("INIT " + rec["id"])
        if initial is None:
            continue
        fn = rec["fname"]
        if fn not in _CLOCKED | {"LATCH", "MV_BI"}:
            raise CircuitError(f"INIT فقط روی گیت‌های دارای حالت اعمال می‌شود: {rec['id']}")
        stores[idx]["q"] = _stimulus_value(initial, 4 if fn in {"COUNTER", "SHIFTREG"} else widths[idx, "Q"])

    def read(key: tuple[int | None, str]) -> str:
        return values[key] if key in values else get_constant(key[1])

    # The serial marks a cancelled pending transition without removing it from the heap.
    serials = itertools.count()
    events: list[tuple[int, int, tuple[int | None, str], str]] = []
    scheduled: dict[tuple[int | None, str], tuple[int, str]] = {}
    for tick, updates in scene.stimulus.items():
        for name, value in updates.items():
            key = None, name
            if key not in values:
                raise CircuitError(f"AT باید ورودی تعریف‌شده را مقداردهی کند: {name}")
            heapq.heappush(events, (tick, next(serials), key, _stimulus_value(value, widths[key])))

    histories: dict[str, list[tuple[float, str]]] = {name: [] for name in names}
    tick = cycles = 0
    dirty = set(range(len(program.statements)))
    while True:
        while events and events[0][0] == tick:
            _, serial, key, value = heapq.heappop(events)
            if key[0] is not None:
                if scheduled.get(key) != (serial, value):
                    continue
                del scheduled[key]
            if values[key] != value:
                values[key] = value
                dirty.update(subscribers[key])
        cycles += len(dirty) + 1
        if cycles > 500_000:
            raise CircuitError("مدار منطقی از حد رویدادها عبور کرد؛ بازخورد نوسانی یا RUN طولانی است")
        for idx in sorted(dirty):
            rec = program.statements[idx]
            fn = rec["fname"]
            args = {pin: read(key) for pin, key in inputs[idx].items()}
            pins = rec["output_pins"]
            for pin, value in args.items():
                if len(value) != 1 and (pin in {"CLK", "EN", "RST_N", "OE", "S", "S0", "S1", "S2"}
                                        or fn in {"JKFF", "SRFF", "TFF", "MV_BI", "COUNTER", "SHIFTREG",
                                                  "DEC24", "DEC38", "ENC83", "COMP", "FADD", "HADD", "ALU"}):
                    raise CircuitError(f"پین «{rec['id']}.{pin}» باید تک‌بیتی باشد")
            width = max(widths[idx, pin] for pin in pins)

            if fn == "BIT":
                vector = next(iter(args.values()))
                if rec["position"] >= len(vector):
                    raise CircuitError(f"بیت «{rec['id']}» از عرض سیگنال خارج است")
                out = {pins[0]: vector[-1 - rec["position"]]}
            elif fn == "PACK":
                out = {pins[0]: "".join(args.values())}
            elif fn in _BITWISE:
                data = [v for k, v in args.items() if k != "EN"]
                if any(len(v) not in {1, width} for v in data):
                    raise CircuitError(f"عرض ورودی گیت «{rec['id']}» ناسازگار است")
                data = [v * width if len(v) == 1 else v for v in data]
                if not data:
                    raise CircuitError(f"ورودی دادهٔ گیت «{rec['id']}» وصل نشده است")
                if fn == "TRI":
                    out = {"out": data[0] if args.get("EN") == "1" else ("Z" if args.get("EN") == "0" else "X") * width}
                else:
                    out = {"out": _bitwise(fn, data)}
            elif fn in _CLOCKED | {"LATCH", "MV_BI"}:
                out = _sequential(fn, args, stores[idx], 4 if fn in {"SHIFTREG", "COUNTER"} else width)
            else:
                out = _truth(fn, args, rec["input_pins"], pins)

            for pin, value in out.items():
                key = idx, pin
                expected = widths[key]
                if len(value) != expected:
                    if value in {"0", "1", "X", "Z"} and len(value) == 1:
                        value *= expected
                    else:
                        raise CircuitError(f"عرض خروجی «{rec['id']}.{pin}» ناسازگار است")
                if value == values[key]:
                    scheduled.pop(key, None)
                elif scheduled.get(key, (-1, ""))[1] != value:
                    serial = next(serials)
                    scheduled[key] = (serial, value)
                    heapq.heappush(events, (tick + offsets[idx], serial, key, value))
        dirty.clear()
        for name, key in watched.items():
            samples = histories[name]
            value = read(key)
            time = tick / 1000
            if samples and samples[-1][0] == time:
                samples[-1] = time, value
            elif not samples or samples[-1][1] != value or tick == scene.run:
                samples.append((time, value))
        if tick == scene.run and (not events or events[0][0] > tick):
            break
        tick = min(scene.run, events[0][0]) if events else scene.run
    return LogicResult(program.title or "زمان‌بندی مدار منطقی", {k: tuple(v) for k, v in histories.items()})
