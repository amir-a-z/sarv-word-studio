"""PLC scan simulation for Sarv's series and parallel ladder language."""

from __future__ import annotations

import re
from collections import defaultdict
from dataclasses import dataclass

from circuit_errors import CircuitError
from circuit_timing import read_scenario, time_ticks
from circuit_waveforms import Waveform


_NO = {"CONTACT_NO", "PB_NO", "TD_NO", "SWITCH", "PUSH"}
_NC = {"CONTACT_NC", "PB_NC", "TD_NC", "SWITCH_NC"}
_TIMER_TYPES = {"TON", "TOF", "TP"}
_COUNTER_TYPES = {"CTU", "CTD"}
_OUTPUTS = {"COIL", "LAMP", "SET", "RESET"} | _TIMER_TYPES | _COUNTER_TYPES


@dataclass(frozen=True)
class LadderResult:
    title: str
    scans: tuple[float, ...]
    signals: dict[str, tuple[bool, ...]]

    def waveforms(self) -> list[Waveform]:
        rows = []
        for name, bits in self.signals.items():
            samples = [(t, "1" if bit else "0") for i, (t, bit) in enumerate(zip(self.scans, bits))
                       if i == 0 or i == len(bits) - 1 or bit != bits[i - 1]]
            rows.append(Waveform(name, [t for t, _ in samples], [v for _, v in samples]))
        return rows


@dataclass
class _State:
    start: int | None = None
    previous: bool = False
    count: int = 0
    initial_count: int = 0


def _operand(kind: str, argument: str) -> tuple[str, int]:
    label, _, amount = argument.partition(",")
    name = label.strip()
    if not name or (kind in _TIMER_TYPES | _COUNTER_TYPES and not amount.strip()):
        raise CircuitError(f"عملوند «{kind}({argument})» نامعتبر است")
    if kind in _TIMER_TYPES:
        preset = time_ticks(amount, "ms")
        if preset == 0:
            raise CircuitError(f"زمان {kind} باید مثبت باشد")
    elif kind in _COUNTER_TYPES:
        if not re.fullmatch(r"[1-9]\d{0,6}", amount.strip()):
            raise CircuitError(f"{kind} به تعداد صحیح و مثبت نیاز دارد")
        preset = int(amount)
    else:
        if amount:
            raise CircuitError(f"عملوند «{kind}({argument})» نامعتبر است")
        preset = 0
    return name, preset


def simulate_ladder(code: str) -> LadderResult:
    """Sample inputs at scan start and evaluate rungs top down."""
    from engine_circuit import _compile_ladder

    scene = read_scenario(code, "ms", {"SCAN"})
    program = _compile_ladder(scene.circuit)
    if any(key != "SCAN" for key in scene.settings):
        raise CircuitError("SCAN باید یک فاصلهٔ زمانی داشته باشد")
    scan = time_ticks(scene.settings.get("SCAN", "10"), "ms")
    if scan <= 0 or scene.run // scan > 10_000:
        raise CircuitError("SCAN باید مثبت باشد و RUN به بیش از ۱۰٬۰۰۰ اسکن نیاز نداشته باشد")

    instructions = []
    output_names: list[str] = []
    contacts = set()
    instances: dict[str, _State] = {}
    operation_count = 0
    for slots, _ in program.rungs:
        rung = []
        for slot_index, slot in enumerate(slots):
            parallel = []
            for chain in slot:
                elements = []
                for i, (kind, label) in enumerate(chain):
                    if kind not in _NO | _NC | _OUTPUTS:
                        raise CircuitError(f"نماد «{kind}» دستور اجرایی PLC ندارد")
                    name, preset = _operand(kind, label)
                    operation_count += 1
                    if kind in _OUTPUTS:
                        if slot_index != len(slots) - 1 or i != len(chain) - 1:
                            raise CircuitError(f"دستور خروجی PLC «{kind}({name})» باید انتهای مسیر پله باشد")
                        if name not in output_names:
                            output_names.append(name)
                        if kind in _TIMER_TYPES | _COUNTER_TYPES:
                            if name in instances:
                                raise CircuitError(f"نمونهٔ تایمر یا شمارنده «{name}» تکراری است")
                            initial_count = preset if kind == "CTD" else 0
                            instances[name] = _State(count=initial_count, initial_count=initial_count)
                    else:
                        contacts.add(name)
                    elements.append((kind, name, preset))
                parallel.append(elements)
            rung.append(parallel)
        if not any(k in _OUTPUTS for chain in rung[-1] for k, _, _ in chain):
            raise CircuitError("پلهٔ PLC باید دست‌کم یک دستور خروجی داشته باشد")
        instructions.append(rung)
    if operation_count * (scene.run // scan + 1) > 2_000_000:
        raise CircuitError("تعداد عملیات PLC بیش از حد مجاز است")

    memory: dict[str, bool] = defaultdict(bool)
    stimulus = sorted(scene.stimulus.items())
    stimulus_index = 0
    for _, changes in stimulus:
        for name, value in changes.items():
            if name in output_names or name not in contacts or value not in {"0", "1"}:
                raise CircuitError(f"AT باید مقدار ۰ یا ۱ را به ورودی تعریف‌شدهٔ PLC بدهد: {name}")
    watched = scene.watch or output_names
    if len(watched) > 24 or any(name not in contacts and name not in output_names for name in watched):
        raise CircuitError("حداکثر ۲۴ ورودی یا خروجی تعریف‌شدهٔ PLC را در WATCH وارد کنید")
    samples: dict[str, list[bool]] = {name: [] for name in watched}

    def execute(kind: str, name: str, preset: int, power: bool, now: int) -> bool:
        if kind in _NO:
            return power and memory[name]
        if kind in _NC:
            return power and not memory[name]
        if kind in {"COIL", "LAMP"}:
            memory[name] = power
        elif kind == "SET":
            memory[name] = power or memory[name]
        elif kind == "RESET":
            if power:
                memory[name] = False
                if name in instances:
                    initial_count = instances[name].initial_count
                    instances[name] = _State(count=initial_count, initial_count=initial_count)
        else:
            state = instances[name]
            rising = power and not state.previous
            if kind == "CTU":
                state.count += int(rising)
                memory[name] = state.count >= preset
            elif kind == "CTD":
                state.count = max(0, state.count - int(rising))
                memory[name] = state.count == 0
            elif kind == "TON":
                if rising:
                    state.start = now
                if not power:
                    state.start = None
                memory[name] = state.start is not None and now - state.start >= preset
            elif kind == "TOF":
                if state.previous and not power:
                    state.start = now
                if power:
                    state.start = None
                memory[name] = power or (state.start is not None and now - state.start < preset)
            elif kind == "TP":
                if state.start is not None and now - state.start >= preset:
                    state.start = None
                if rising and state.start is None:
                    state.start = now
                memory[name] = state.start is not None
            state.previous = power
        return power

    ticks = list(range(0, scene.run + 1, scan))
    for now in ticks:
        while stimulus_index < len(stimulus) and stimulus[stimulus_index][0] <= now:
            for name, value in stimulus[stimulus_index][1].items():
                memory[name] = value == "1"
            stimulus_index += 1
        for rung in instructions:
            power = True
            for parallel in rung:
                branch_results = []
                for chain in parallel:
                    branch = power
                    for kind, name, preset in chain:
                        branch = execute(kind, name, preset, branch, now)
                    branch_results.append(branch)
                power = any(branch_results)
        for name in watched:
            samples[name].append(memory[name])
    if ticks[-1] < scene.run:
        # A partial final scan interval holds the last values without processing another scan.
        ticks.append(scene.run)
        for name in watched:
            samples[name].append(memory[name])
    return LadderResult(program.title or "اجرای منطق PLC", tuple(t / 1000 for t in ticks),
                        {k: tuple(v) for k, v in samples.items()})
