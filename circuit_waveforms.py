"""Waveform drawing shared by the analog, digital and PLC simulators."""

from dataclasses import dataclass
from typing import Sequence


@dataclass(frozen=True)
class Waveform:
    name: str
    time: Sequence[float]
    values: Sequence[float | str]
    unit: str = ""


def _envelope(values: Sequence[float], limit: int = 550) -> list[int]:
    """Keep local extrema so short analog pulses survive drawing at page width."""
    if len(values) <= limit * 2:
        return list(range(len(values)))
    step = (len(values) - 1 + limit - 1) // limit
    keep = [0]
    for start in range(1, len(values) - 1, step):
        bucket = range(start, min(start + step, len(values) - 1))
        lo, hi = min(bucket, key=values.__getitem__), max(bucket, key=values.__getitem__)
        keep.extend(sorted({lo, hi}))
    return keep + [len(values) - 1]


def waveform_svg(waves: Sequence[Waveform], title: str, time_unit: str, *, digital: bool = False) -> str:
    from engine_circuit import Svg

    left, right, row = 116, 720, (56 if digital else 86)
    top = 36
    height = top + row * len(waves) + 52
    svg = Svg(748, height)
    svg.rect(0, 0, 748, height, fill="white", stroke=None, sw=0)
    svg.text(374, 24, title, size=15, weight="bold")
    start = min(wave.time[0] for wave in waves)
    stop = max(wave.time[-1] for wave in waves)
    span = stop - start or 1.0

    def x_at(time: float) -> float:
        return left + (time - start) / span * (right - left)

    for i in range(7):
        x = left + (right - left) * i / 6
        svg.line(x, top, x, height - 46, stroke="#dbe4ed", sw=1)
        time = start + (stop - start) * i / 6
        svg.text(x, height - 29, f"{time:.4g}", size=10, fill="#475569")
    svg.text((left + right) / 2, height - 10, time_unit, size=11)

    palette = ("#0072b2", "#a23b00", "#007d65", "#7954a1")
    for i, wave in enumerate(waves):
        y = top + row * i
        color = palette[i % len(palette)]
        svg.line(10, y + row - 4, right, y + row - 4, stroke="#dbe4ed", sw=1)
        svg.text(left - 9, y + row / 2, wave.name, size=11, anchor="end", fill=color)
        if digital:
            locations = {"0": y + 40, "1": y + 11, "X": y + 25, "Z": y + 25}
            last_x = y_last = None
            for j, (time, value) in enumerate(zip(wave.time, wave.values)):
                x = x_at(time)
                end_x = x_at(wave.time[j + 1] if j + 1 < len(wave.time) else stop)
                level = str(value).upper()
                y_level = locations.get(level, y + 25)
                if last_x is not None and y_last != y_level:
                    svg.line(x, y_last, x, y_level, stroke=color, sw=1.5)
                svg.line(x, y_level, end_x, y_level, stroke=color, sw=2,
                         dash="4 3" if level in {"X", "Z"} else None)
                if len(level) > 1:
                    svg.line(x, y_level + 8, end_x, y_level + 8, stroke=color, sw=1.3)
                    if end_x - x > 6 * len(level) + 10:
                        svg.text((x + end_x) / 2, y_level - 4, level, size=9, fill=color)
                elif level in {"X", "Z"} and end_x - x > 14:
                    svg.text((x + end_x) / 2, y_level - 4, level, size=9, fill=color)
                last_x, y_last = x, y_level
        else:
            samples = [float(v) for v in wave.values]
            lo, hi = min(samples), max(samples)
            for value, label_y in ((hi, y + 15), (lo, y + row - 11)):
                svg.text(left + 3, label_y, f"{value:.4g} {wave.unit}".strip(),
                         size=9, anchor="start", fill="#475569", halo=2.5)
            if hi == lo:
                points = [(x_at(wave.time[0]), y + row / 2), (x_at(wave.time[-1]), y + row / 2)]
            else:
                points = [(x_at(wave.time[j]), y + row - 10 - (samples[j] - lo) / (hi - lo) * (row - 23))
                          for j in _envelope(samples)]
            if len(points) == 1:
                svg.circle(*points[0], 2, fill=color, stroke=color)
            else:
                svg.poly(points, close=False, stroke=color, sw=1.7)
    return svg.finish()
