"""Time and stimulus syntax for the discrete simulators."""

from dataclasses import dataclass, field
from decimal import Decimal
import re

from circuit_errors import CircuitError


def time_ticks(text: str, unit: str) -> int:
    """Parse times in ns or ms, with 1 ps or 1 µs resolution respectively."""
    match = re.fullmatch(r"(\d+(?:\.\d+)?|\.\d+)\s*(ps|ns|us|ms|s)?", text.strip(), re.I)
    if not match or len(match[1]) > 20:
        raise CircuitError(f"زمان «{text}» نامعتبر است")
    default = {"ns": 1, "ms": 10**6}[unit]
    selected = {"ps": Decimal("0.001"), "ns": 1, "us": 10**3, "ms": 10**6, "s": 10**9}
    ticks = Decimal(match[1]) * selected[(match[2] or unit).lower()] * 1000 / default
    if not 0 <= ticks <= 10**12 or ticks != int(ticks):
        raise CircuitError(f"زمان «{text}» از دقت یا محدودهٔ شبیه‌سازی خارج است")
    return int(ticks)


@dataclass
class Scenario:
    circuit: str
    run: int
    stimulus: dict[int, dict[str, str]]
    watch: list[str]
    settings: dict[str, str] = field(default_factory=dict)


def read_scenario(code: str, unit: str, setting_names: set[str]) -> Scenario:
    circuit = []
    events: dict[int, dict[str, str]] = {}
    watch: list[str] = []
    settings = {}
    run = None
    for number, line in enumerate(code.splitlines(), 1):
        content = line.split("#", 1)[0].strip()
        match = re.match(r"^(RUN|AT|WATCH|[A-Z]+)\s+(.+)$", content, re.I)
        if not match:
            circuit.append(line)
            continue
        command, data = match[1].upper(), match[2].strip()
        if command == "RUN":
            if run is not None:
                raise CircuitError("زمان RUN دوبار تعیین شده است")
            run = time_ticks(data, unit)
        elif command == "AT":
            fields = re.fullmatch(r"(\S+)\s+(.+)", data)
            if not fields:
                raise CircuitError(f"خط {number}: پس از AT زمان و مقدار ورودی لازم است")
            time = time_ticks(fields[1], unit)
            assigned = events.setdefault(time, {})
            for assignment in re.split(r"\s*,\s*|\s+(?=[\w]+\s*=)", fields[2]):
                key_value = re.fullmatch(r"([A-Za-z_][\w\[\]]*)\s*=\s*(\w+)", assignment.strip())
                if not key_value or key_value[1] in assigned:
                    raise CircuitError(f"خط {number}: مقدار ورودی «{assignment}» نامعتبر یا تکراری است")
                assigned[key_value[1]] = key_value[2]
        elif command == "WATCH":
            watch.extend(s.strip() for s in data.split(",") if s.strip())
        elif command in setting_names:
            key, sep, value = data.partition("=")
            name = command + (" " + key.strip() if sep else "")
            if name in settings:
                raise CircuitError(f"خط {number}: مقدار «{name}» تکراری است")
            settings[name] = value.strip() if sep else data
        else:
            circuit.append(line)
    if run is None or run <= 0:
        raise CircuitError("زمان پایان شبیه‌سازی را با RUN تعیین کنید")
    if len(events) > 10_000 or any(time > run for time in events):
        raise CircuitError("تعداد رویدادها بیش از حد مجاز است یا AT بعد از RUN قرار دارد")
    return Scenario("\n".join(circuit), run, events, list(dict.fromkeys(watch)), settings)
