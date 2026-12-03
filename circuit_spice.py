"""SPICE source resolution, schematic expansion and ngspice transient analysis."""

from __future__ import annotations

import json
import math
import os
import re
import shutil
import struct
import subprocess
import tempfile
from bisect import bisect_left, bisect_right
from itertools import combinations
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import Mapping

from circuit_errors import CircuitError, SecurityError


_MAX_LINES = 20_000
_MAX_SOURCE = 2_000_000
_MAX_RAW = 32_000_000
_DEVICE_PREFIXES = frozenset("RCLDVIQMJSWEGHFKBXOTUYZ")
_PATH_ARG = r'(?:"([^"]+)"|\'([^\']+)\'|([^\s]+))'
_INCLUDE = re.compile(r'^\.(?:include|inc|lib)\s+' + _PATH_ARG + r'(?:\s+(\S+))?$', re.I)
_ASSIGNMENT = re.compile(r'\b([\w]+)\s*=\s*(\{[^{}]+\}|[^\s]+)')
_REFERENCE = re.compile(r'\b([VI])\(\s*([^()\s,]+)(?:\s*,\s*([^()\s,]+))?\s*\)', re.I)
_TRACE = re.compile(r'([vi])\(\s*([\w.+:$#-]+)(?:\s*,\s*([\w.+:$#-]+))?\s*\)', re.I)
_MEASURE = re.compile(
    r"\.(?:meas|measure)\s+tran\s+(\w+)\s+(min|max|avg|rms|pp|integ|find)\s+([vi]\([^()]+\))(.*)", re.I,
)
_MODEL = re.compile(r'^\.model\s+(\S+)\s+(\w+)', re.I)
_FILE_ARGUMENT = re.compile(r'\b(?:file|filename|modelpath)\s*=|\bPWL\s*\(\s*["\']', re.I)
_SAFE_MODELS = frozenset(
    'R C L D NPN PNP NMOS PMOS NJF PJF NJFET PJFET NMF PMF SW CSW LTRA URC VDMOS'.lower().split()
)
_SAFE_OPTIONS = frozenset(
    'abstol reltol vntol chgtol gmin gminsteps srcsteps itl1 itl2 itl4 method maxord trtol temp tnom'.split()
)


@dataclass(frozen=True)
class SpiceLine:
    number: int
    text: str
    file: str = ""

    @property
    def where(self) -> str:
        return f"{self.file}:{self.number}" if self.file else str(self.number)

    @property
    def command(self) -> str:
        return self.text.split(None, 1)[0].casefold()


@dataclass(frozen=True)
class SpiceSource:
    lines: list[SpiceLine]
    traces: list[str]
    title: str = ""
    notes: tuple[str, ...] = ()


@dataclass(frozen=True)
class TransientResult:
    time: tuple[float, ...]
    signals: dict[str, tuple[float, ...]]
    units: dict[str, str]
    measurements: dict[str, float] = field(default_factory=dict)


@dataclass(frozen=True)
class FrequencyResult:
    frequency: tuple[float, ...]
    signals: dict[str, tuple[complex, ...]]
    units: dict[str, str]


@dataclass(frozen=True)
class _Measurement:
    name: str
    operation: str
    trace: str
    limits: dict[str, float]


def spice_tokens(line: str) -> list[str]:
    """Split at whitespace outside source expressions and quoted fields."""
    tokens = []
    stack = []
    quote = ""
    start = None
    brackets = {"(": ")", "{": "}"}
    for i, char in enumerate(line):
        if char.isspace() and not stack and not quote:
            if start is not None:
                tokens.append(line[start:i])
                start = None
            continue
        if start is None:
            start = i
        if quote:
            if char == quote:
                quote = ""
        elif char in "\"'":
            quote = char
        elif char in brackets:
            stack.append(brackets[char])
        elif stack and char == stack[-1]:
            stack.pop()
    if start is not None:
        tokens.append(line[start:])
    return tokens


def _spice_lines(text: str, file: str = "") -> list[SpiceLine]:
    lines: list[SpiceLine] = []
    for number, raw in enumerate(text.splitlines(), 1):
        content = raw.split(";", 1)[0].strip()
        if not content or content.startswith("*"):
            continue
        if content.startswith("+"):
            if not lines:
                raise CircuitError(f"خط {file + ':' if file else ''}{number} SPICE: خط ادامه دستور قبلی ندارد")
            previous = lines[-1]
            lines[-1] = SpiceLine(previous.number, previous.text + " " + content[1:].strip(), file)
        else:
            lines.append(SpiceLine(number, content, file))
    return lines


def _library_path(name: str) -> str:
    path = PurePosixPath(name.replace("\\", "/"))
    if path.is_absolute() or not path.parts or ".." in path.parts or re.search(r'[:\x00-\x1f]', name):
        raise SecurityError(f"نام فایل مدل SPICE باید نسبی به سند باشد: {name}")
    return path.as_posix()


def load_spice(code: str, model_files: Mapping[str, str] | None = None, *,
               allow_missing_files: bool = False) -> SpiceSource:
    """Resolve document-supplied .include and .lib sections before using either backend."""
    text = code.strip()
    traces = []
    title = ""
    supplied = {}
    if text.startswith("{"):
        try:
            spec = json.loads(text)
        except ValueError as exc:
            raise CircuitError(f"JSON نت‌لیست SPICE نامعتبر است: {exc}") from exc
        text = spec.get("netlist")
        supplied = spec.get("files", {})
        traces = spec.get("traces", [])
        title = spec.get("title", "")
        if not isinstance(text, str) or not isinstance(title, str):
            raise CircuitError("netlist و title در SPICE باید متن باشند")
    if not isinstance(supplied, dict) or not isinstance(traces, list) or not all(isinstance(t, str) for t in traces):
        raise CircuitError("files در SPICE باید نگاشت نام فایل به متن و traces باید فهرست سیگنال‌ها باشد")
    files = {}
    size = len(text)
    for name, body in [*supplied.items(), *(model_files or {}).items()]:
        if not isinstance(name, str) or not isinstance(body, str):
            raise CircuitError("نام و محتوای فایل مدل SPICE باید متن باشند")
        key = _library_path(name)
        if key in files:
            raise CircuitError(f"نام فایل مدل SPICE تکراری است: {name}")
        files[key] = body
        size += len(body)
    if size > _MAX_SOURCE or len(files) > 256:
        raise CircuitError("حجم نت‌لیست و کتابخانه‌های SPICE بیش از حد مجاز است")

    expanded: list[SpiceLine] = []
    notes: list[str] = []

    def visit(lines: list[SpiceLine], stack: tuple[tuple[str, str], ...]) -> None:
        if len(stack) > 32:
            raise CircuitError("عمق فایل‌های تو در توی SPICE بیش از حد مجاز است")
        control = False
        for line in lines:
            command = line.command
            if command == ".control":
                control = True
            if command in {".inc", ".include", ".lib"} and not control:
                match = _INCLUDE.fullmatch(line.text)
                if match is None or (command == ".lib") != bool(match[4]):
                    raise CircuitError(f"خط {line.where} SPICE: دستور {command} نامعتبر است")
                relative = _library_path(next(arg for arg in match.groups()[:3] if arg is not None))
                name = (PurePosixPath(line.file).parent / relative).as_posix()
                section = (match[4] or "").casefold()
                key = (name, section)
                if key in stack:
                    raise CircuitError(f"خط {line.where} SPICE: ارجاع حلقوی به {name}")
                if name not in files:
                    message = f"خط {line.where} SPICE: فایل {name} برای {command} را در files سند وارد کنید"
                    if allow_missing_files:
                        notes.append(message)
                        continue
                    raise CircuitError(message)
                contents = _spice_lines(files[name], name)
                if section:
                    start = next((i + 1 for i, row in enumerate(contents)
                                  if row.text.casefold().split() == [".lib", section]), None)
                    if start is None:
                        raise CircuitError(f"بخش {section} در {name} یافت نشد")
                    stop = next((i for i in range(start, len(contents)) if contents[i].command == ".endl"), None)
                    if stop is None or contents[stop].text.casefold().split()[1:] not in ([], [section]):
                        raise CircuitError(f"بخش {section} در {name} با .endl بسته نشده است")
                    contents = contents[start:stop]
                visit(contents, (*stack, key))
            elif command == ".end" and stack and not control:
                break
            else:
                expanded.append(line)
                if len(expanded) > _MAX_LINES:
                    raise CircuitError("تعداد خطوط واردشده در SPICE بیش از حد مجاز است")
            if command == ".endc":
                control = False
            if command == ".end" and not control:
                break

    lines = _spice_lines(text)
    if lines and not lines[0].command.startswith("."):
        tokens = spice_tokens(lines[0].text)
        if (len(tokens) < 3 and not re.search(r"\d", tokens[0])) or (
            len(tokens[0]) > 1 and not re.search(r"\d", tokens[0])
            and tokens[0][0].upper() not in _DEVICE_PREFIXES
        ):
            title = title or lines.pop(0).text
    visit(lines, ())
    return SpiceSource(expanded, traces, title, tuple(notes))


def node_key(name: str) -> str:
    return "0" if name.casefold() == "gnd" else name.casefold()


@dataclass
class _Subcircuit:
    ports: list[str]
    defaults: dict[str, str]
    body: _Scope


@dataclass
class _Scope:
    parent: _Scope | None
    lines: list[SpiceLine] = field(default_factory=list)
    children: dict[str, _Subcircuit] = field(default_factory=dict)
    models: set[str] = field(default_factory=set)
    parameters: dict[str, str] = field(default_factory=dict)

    def definition(self, name: str) -> tuple[_Scope, _Subcircuit] | None:
        if name in self.children:
            return self, self.children[name]
        return self.parent.definition(name) if self.parent else None


def _hierarchy(source: SpiceSource) -> tuple[_Scope, set[str]]:
    root = _Scope(None)
    scope = root
    names: list[str] = []
    globals_ = {"0"}
    in_control = False
    for line in source.lines:
        cmd, *args = spice_tokens(line.text)
        if line.command == ".control":
            in_control = True
        if in_control:
            if line.command == ".endc":
                in_control = False
            continue
        if line.command == ".subckt":
            if not args:
                raise CircuitError(f"خط {line.where} SPICE: نام زیرمدار لازم است")
            name, *pins = args
            key = name.casefold()
            if key in scope.children:
                raise CircuitError(f"خط {line.where} SPICE: تعریف زیرمدار {name} تکراری است")
            other = _Scope(scope)
            first_param = next((i for i, tok in enumerate(pins)
                                if tok.casefold() == "params:" or "=" in tok or tok == "="), len(pins))
            ports = [node_key(pin) for pin in pins[:first_param]]
            if len(ports) != len(set(ports)):
                raise CircuitError(f"خط {line.where} SPICE: پورت زیرمدار تکراری است")
            defaults = {k.casefold(): v for k, v in _ASSIGNMENT.findall(" ".join(pins[first_param:]))}
            scope.children[key] = _Subcircuit(ports, defaults, other)
            scope = other
            names.append(key)
        elif line.command == ".ends":
            if scope.parent is None or (args and args[0].casefold() != names[-1]):
                raise CircuitError(f"خط {line.where} SPICE: .ends با زیرمدار باز سازگار نیست")
            scope = scope.parent
            names.pop()
        elif line.command == ".param":
            scope.parameters.update((k.casefold(), v) for k, v in _ASSIGNMENT.findall(" ".join(args)))
        else:
            if line.command == ".global":
                globals_.update(node_key(n) for n in args)
            if line.command == ".model":
                match = _MODEL.match(line.text)
                if match is None:
                    raise CircuitError(f"خط {line.where} SPICE: تعریف .model ناقص است")
                scope.models.add(match[1].casefold())
            scope.lines.append(line)
    if names or in_control:
        raise CircuitError("بخش .subckt یا .control در نت‌لیست SPICE بسته نشده است")
    return root, globals_


def _substitute(expression: str, parameters: dict[str, str]) -> str:
    def replace(name: re.Match) -> str:
        key = name[0].casefold()
        if key not in parameters or name.string[name.end():].lstrip().startswith("("):
            return name[0]
        if re.search(r"[vi]\([^)]*$", name.string[:name.start()], re.I):
            return name[0]
        value = parameters[key]
        return f"({value[1:-1]})" if value.startswith("{") and value.endswith("}") else value

    def braces(match: re.Match) -> str:
        inner = match[1]
        if inner.casefold() in parameters:
            return parameters[inner.casefold()]
        return "{" + re.sub(r"(?<![\w.])[A-Za-z_]\w*", replace, inner) + "}"

    return re.sub(r"\{([^{}]+)\}", braces, expression)


@dataclass(frozen=True)
class ExpandedSpice:
    records: list[SpiceLine]
    model_types: dict[str, str]
    title: str


def expand_spice(source: SpiceSource) -> ExpandedSpice:
    """Map pins, local nets, models and device references into each drawing instance."""
    root, globals_ = _hierarchy(source)
    model_types: dict[str, str] = {}
    records: list[SpiceLine] = []
    title = source.title

    active_scopes: dict[int, tuple[dict[str, str], dict[str, str]]] = {}

    def visit(scope: _Scope, prefix: str, ports: dict[str, str], inherited: dict[str, str],
              model_names: dict[str, str], stack: tuple[int, ...]) -> None:
        nonlocal title
        if len(stack) > 32:
            raise CircuitError("عمق زیرمدارهای SPICE بیش از حد مجاز است")
        resolved_models = {**model_names, **{name: prefix + name for name in scope.models}}
        parameters = dict(inherited)
        for key, value in scope.parameters.items():
            parameters[key] = _substitute(value, parameters)

        active_scopes[id(scope)] = (parameters, resolved_models)

        def node(name: str) -> str:
            key = node_key(name)
            if key in globals_:
                return key
            return ports.get(key, prefix + key)

        def reference(match: re.Match) -> str:
            if match[1].lower() == "i":
                return f"I({prefix}{match[2]})"
            return "V(" + ",".join(node(n) for n in match.groups()[1:] if n is not None) + ")"

        for line in scope.lines:
            cmd, *args = spice_tokens(line.text)
            kind = cmd[0].upper()
            if cmd.startswith("."):
                if line.command == ".model":
                    match = _MODEL.match(line.text)
                    model_types[resolved_models[match[1].casefold()].casefold()] = match[2].upper()
                elif line.command == ".title" and not prefix:
                    title = line.text[len(".title"):].strip()
                continue
            if len(records) >= _MAX_LINES:
                raise CircuitError("تعداد قطعات پس از بازکردن زیرمدارهای SPICE بیش از حد مجاز است")
            if kind == "X":
                param_idx = next((i for i, tok in enumerate(args) if tok.casefold() == "params:" or "=" in tok), len(args))
                if param_idx and param_idx < len(args) and args[param_idx] == "=":
                    param_idx -= 1
                positional = args[:param_idx]
                if not positional:
                    raise CircuitError(f"خط {line.where} SPICE: نام زیرمدار {cmd} لازم است")
                found = scope.definition(positional[-1].casefold())
                if found is None:
                    raise CircuitError(f"خط {line.where} SPICE: زیرمدار {positional[-1]} تعریف نشده است")
                declaration_scope, sub = found
                if id(sub) in stack:
                    raise CircuitError(f"خط {line.where} SPICE: ارجاع حلقوی به زیرمدار {positional[-1]}")
                if len(positional) - 1 != len(sub.ports):
                    raise CircuitError(f"خط {line.where} SPICE: {cmd} به {len(sub.ports)} گره نیاز دارد")
                declared_parameters, declared_models = active_scopes[id(declaration_scope)]
                passed = dict(declared_parameters)
                for key, value in sub.defaults.items():
                    passed[key] = _substitute(value, passed)
                for key, value in _ASSIGNMENT.findall(" ".join(args[param_idx:])):
                    passed[key.casefold()] = _substitute(value, parameters)
                visit(sub.body, prefix + cmd + ".", dict(zip(sub.ports, map(node, positional[:-1]))),
                      passed, declared_models, (*stack, id(sub)))
                continue

            # Put the designator first so the existing symbol library can select it.
            ref = f"{cmd[0]}:{prefix}{cmd}" if prefix else cmd
            pins = 2
            model_at = None
            if kind in {"E", "G", "S"} and len(args) > 2 and not re.match(
                r"^(?:VALUE|POLY|TABLE|LAPLACE|FREQ)\b", args[2], re.I
            ):
                pins = 4
                model_at = 4 if kind == "S" else None
            elif kind in {"E", "G"} and len(args) > 2 and re.fullmatch(r"POLY\(\d+\)", args[2], re.I):
                count = 2 * int(args[2][5:-1])
                args[3:3 + count] = [node(arg) for arg in args[3:3 + count]]
            elif kind in {"M", "Q", "J", "U"}:
                pins = 3
                if kind == "M" and len(args) >= 5 and "=" not in args[4] and args[4].casefold() != "off":
                    pins = 4
                elif kind == "Q" and len(args) >= 5 and args[4].casefold() in resolved_models and args[3].casefold() not in resolved_models:
                    pins = 4
                model_at = None if kind == "U" else pins
            elif kind == "D":
                model_at = 2
            elif kind == "K":
                pins = 0
                args[:-1] = [f"L:{prefix}{name}" if prefix else name for name in args[:-1]]
            if kind in {"F", "H"} and len(args) > 3 and prefix:
                args[2] = f"V:{prefix}{args[2]}"
            if model_at is not None and len(args) > model_at:
                name = args[model_at].casefold()
                if prefix and name in resolved_models:
                    args[model_at] = resolved_models[name]
            args[:pins] = [node(arg) for arg in args[:pins]]
            tail = _substitute(" ".join(args[pins:]), parameters)
            if prefix:
                tail = _REFERENCE.sub(reference, tail)
            records.append(SpiceLine(line.number, " ".join((ref, *args[:pins], tail)).rstrip(), line.file))

    visit(root, "", {}, {}, {}, ())
    return ExpandedSpice(records, model_types, title)


_SUFFIXES = {"": 1.0, "t": 1e12, "g": 1e9, "meg": 1e6, "k": 1e3, "mil": 25.4e-6,
             "m": 1e-3, "u": 1e-6, "n": 1e-9, "p": 1e-12, "f": 1e-15, "s": 1.0}


def spice_number(token: str) -> float:
    match = re.fullmatch(r'([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?)([a-z]*)', token, re.I)
    if match is None:
        raise ValueError(token)
    suffix = match[2].casefold()
    factor = _SUFFIXES.get(suffix[:3] if suffix[:3] in {"meg", "mil"} else suffix[:1])
    if factor is None:
        raise ValueError(token)
    value = float(match[1]) * factor
    if not math.isfinite(value):
        raise ValueError(token)
    return value


def _trace_name(raw: str) -> str:
    match = _TRACE.fullmatch(raw.strip())
    if not match or (match[3] and match[1].casefold() != "v"):
        raise CircuitError(f"سیگنال «{raw}» باید به‌شکل v(out)، v(in,out) یا i(v1) باشد")
    return re.sub(r"\s+", "", raw.casefold())


def _trace_nodes(trace: str) -> tuple[str, ...]:
    match = _TRACE.fullmatch(trace)
    if match[1] == "i":
        return (trace,)
    return tuple(f"v({node_key(net)})" for net in match.groups()[1:] if net is not None)


def _measurement(line: SpiceLine) -> _Measurement:
    match = _MEASURE.fullmatch(line.text)
    if not match:
        raise CircuitError(f"خط {line.where} SPICE: قالب .meas tran پشتیبانی نمی‌شود")
    name, op, trace, rest = match.groups()
    op = op.lower()
    supported = {"at"} if op == "find" else {"from", "to"}
    try:
        fields = _ASSIGNMENT.findall(rest)
        limits = {key.lower(): spice_number(value) for key, value in fields}
        if (_ASSIGNMENT.sub("", rest).strip() or len(limits) != len(fields)
                or set(limits) - supported or (op == "find" and "at" not in limits)):
            raise ValueError
    except ValueError as exc:
        raise CircuitError(f"خط {line.where} SPICE: حدود .meas معتبر نیست") from exc
    return _Measurement(name, op, _trace_name(trace), limits)


def _simulation_input(source: SpiceSource) -> tuple[str, str, float, list[str], list[_Measurement]]:
    lines: list[str] = []
    analysis = ""
    stop = 0.0
    measurements = []
    traces = list(source.traces)
    for line in source.lines:
        cmd = line.command
        if _FILE_ARGUMENT.search(line.text):
            raise SecurityError(f"خط {line.where} SPICE: ورودی فایل باید با .include یا .lib از سند خوانده شود")
        if cmd == ".end":
            break
        if cmd == ".title":
            continue
        if cmd == ".save":
            if not source.traces:
                traces.extend(spice_tokens(line.text)[1:])
            continue
        if cmd in {".meas", ".measure"}:
            measurements.append(_measurement(line))
            continue
        if cmd == ".tran":
            if analysis:
                raise CircuitError("در هر بلوک SPICE یک دستور تحلیل .tran یا .ac وارد کنید")
            try:
                fields = line.text.split()[1:]
                if fields and fields[-1].casefold() == "uic":
                    fields.pop()
                step, stop, *other = map(spice_number, fields)
                if len(other) > 2 or not (0 < step <= stop and stop / step <= 100_000):
                    raise ValueError
                if other and not 0 <= other[0] < stop:
                    raise ValueError
                if len(other) == 2 and (other[1] <= 0 or stop / other[1] > 100_000):
                    raise ValueError
            except ValueError as exc:
                raise CircuitError(f"خط {line.where} SPICE: .tran به گام و پایان معتبر نیاز دارد (حداکثر ۱۰۰٬۰۰۰ گام)") from exc
            analysis = "tran"
        elif cmd == ".ac":
            if analysis:
                raise CircuitError("در هر بلوک SPICE یک دستور تحلیل .tran یا .ac وارد کنید")
            try:
                sweep, count, start_raw, stop_raw = line.text.lower().split()[1:]
                start, stop = map(spice_number, (start_raw, stop_raw))
                n = int(count)
                if sweep not in ("lin", "dec", "oct") or not 1 <= n <= 100_000 or not 0 < start <= stop:
                    raise ValueError
                span = 1 if sweep == "lin" else (math.log(stop) - math.log(start)) / math.log(10 if sweep == "dec" else 2)
                if n * span > 100_000:
                    raise ValueError
            except ValueError as exc:
                raise CircuitError(f"خط {line.where} SPICE: .ac به نوع، تعداد و بازهٔ فرکانس معتبر نیاز دارد") from exc
            analysis = "ac"
        elif cmd == ".model":
            model = _MODEL.match(line.text)
            if model is None or model[2].casefold() not in _SAFE_MODELS:
                raise CircuitError(f"خط {line.where} SPICE: مدل آنالوگ ngspice پشتیبانی نمی‌شود")
        elif cmd in {".options", ".option"}:
            values = _ASSIGNMENT.findall(line.text)
            remainder = _ASSIGNMENT.sub("", line.text[len(cmd):]).strip()
            if remainder or not values or any(option.casefold() not in _SAFE_OPTIONS for option, _ in values):
                raise CircuitError(f"خط {line.where} SPICE: گزینهٔ حل‌گر ngspice پشتیبانی نمی‌شود")
        elif cmd.startswith(".") and cmd not in {".param", ".func", ".ic", ".nodeset", ".global", ".subckt", ".ends", ".temp"}:
            raise SecurityError(f"خط {line.where} SPICE: دستور {cmd} در تحلیل پشتیبانی نمی‌شود")
        elif not cmd.startswith(".") and cmd[0].upper() not in _DEVICE_PREFIXES:
            raise CircuitError(f"خط {line.where} SPICE: قطعهٔ {cmd} در تحلیل آنالوگ پشتیبانی نمی‌شود")
        fields = spice_tokens(line.text)
        if cmd.startswith("k") and len(fields) > 4:
            name, *coils, coupling = fields
            if len({c.casefold() for c in coils}) != len(coils):
                raise CircuitError(f"خط {line.where} SPICE: نام سلف در {name} تکراری است")
            lines.extend(f"{name}_{i} {first} {second} {coupling}"
                         for i, (first, second) in enumerate(combinations(coils, 2), 1))
        else:
            lines.append(line.text)
        if len(lines) > _MAX_LINES:
            raise CircuitError("تعداد خطوط تحلیل SPICE بیش از حد مجاز است")
    if not analysis:
        raise CircuitError("برای شبیه‌سازی SPICE دستور .tran یا .ac لازم است")
    if measurements and (analysis != "tran" or len(measurements) > 32
                         or len({m.name.casefold() for m in measurements}) != len(measurements)):
        raise CircuitError("برای تحلیل گذرا حداکثر ۳۲ اندازه‌گیری با نام متمایز وارد کنید")
    traces = list(dict.fromkeys(t.casefold() for t in traces))
    if traces == ["all"]:
        traces = []
    traces = list(dict.fromkeys(_trace_name(t) for t in traces))
    if len(traces) > 32:
        raise CircuitError("traces یا .save باید شامل حداکثر ۳۲ سیگنال باشد")
    if traces:
        required = dict.fromkeys(node for name in (*traces, *(m.trace for m in measurements))
                                 for node in _trace_nodes(name) if node != "v(0)")
        if required:
            lines.append(".save " + " ".join(required))
    return "\n".join(("Sarv Studio SPICE", *lines, ".end", "")), analysis, stop, traces, measurements


def _measure_values(times: list[float], values: list[float], spec: _Measurement) -> float:
    def at(t):
        i = bisect_right(times, t)
        if i >= len(times) or times[i - 1] == t:
            return values[i - 1]
        fraction = (t - times[i - 1]) / (times[i] - times[i - 1])
        return values[i - 1] + fraction * (values[i] - values[i - 1])

    start = spec.limits.get("from", times[0])
    stop = spec.limits.get("to", times[-1])
    if spec.operation == "find":
        time = spec.limits["at"]
        if times[0] <= time <= times[-1]:
            return at(time)
    elif times[0] <= start < stop <= times[-1]:
        begin, end = bisect_right(times, start), bisect_left(times, stop)
        tx = [start, *times[begin:end], stop]
        vx = [at(start), *values[begin:end], at(stop)]
        if spec.operation == "min":
            return min(vx)
        if spec.operation == "max":
            return max(vx)
        if spec.operation == "pp":
            return max(vx) - min(vx)
        if spec.operation == "rms":
            area = sum((b - a) * (u*u + u*v + v*v) / 3 for a, b, u, v in zip(tx, tx[1:], vx, vx[1:]))
            return math.sqrt(area / (stop - start))
        area = sum((b - a) * (u + v) / 2 for a, b, u, v in zip(tx, tx[1:], vx, vx[1:]))
        return area if spec.operation == "integ" else area / (stop - start)
    raise CircuitError(f"اندازه‌گیری «{spec.name}» خارج از بازهٔ زمانی تحلیل است")


def _read_simulation(path: Path, analysis: str, stop: float, traces: list[str],
                     measurements: list[_Measurement]) -> TransientResult | FrequencyResult:
    if path.stat().st_size > _MAX_RAW:
        raise CircuitError("حجم دادهٔ تحلیل گذرا بیش از حد مجاز است؛ گام را بزرگ‌تر یا traces را محدود کنید")
    parts = re.split(rb"(?m)^Binary:\r?\n", path.read_bytes(), maxsplit=1)
    header, payload = parts if len(parts) == 2 else (b"", b"")
    try:
        info = header.decode("ascii")
        nvars = int(re.search(r"(?m)^No\. Variables:\s+(\d+)", info)[1])
        npoints = int(re.search(r"(?m)^No\. Points:\s+(\d+)", info)[1])
        variables = re.findall(r"(?m)^[ \t]*(\d+)[ \t]+(\S+)[ \t]+(\S+)[^\r\n]*$",
                               info.partition("Variables:")[2])
        ac = analysis == "ac"
        axis_name, label = ("frequency", "AC Analysis") if ac else ("time", "Transient Analysis")
        flags = "complex" if ac else "real"
        nfields = nvars * (2 if ac else 1)
        if (not payload or f"Flags: {flags}" not in info or f"Plotname: {label}" not in info
                or len(variables) != nvars or not 1 < nvars <= 512 or not 0 < npoints <= 150_000
                or len(payload) != npoints * nfields * 8 or variables[0][1] != axis_name):
            raise ValueError
        indices = {name.casefold(): int(i) for i, name, _ in variables[1:]}
        selected = traces or [name for name in indices if _TRACE.fullmatch(name)][:12] or list(indices)[:12]
        requested = dict.fromkeys((*selected, *(spec.trace for spec in measurements)))
        parts = {name: (name,) if name in indices else _trace_nodes(name) for name in requested}
        missing = {part for nodes in parts.values() for part in nodes if part != "v(0)" and part not in indices}
        if missing:
            raise CircuitError("سیگنال در نتایج ngspice یافت نشد: " + ", ".join(sorted(missing)))
        times = []
        values = {name: [] for name in requested}
        offsets = {name: tuple(indices.get(part) for part in nodes) for name, nodes in parts.items()}
        read = (lambda row, i: complex(row[2 * i], row[2 * i + 1])) if ac else (lambda row, i: row[i])
        for row in struct.iter_unpack(f"={nfields}d", payload):
            times.append(row[0])
            for name, idx in offsets.items():
                value = read(row, idx[0]) if idx[0] is not None else 0.0
                if len(idx) == 2 and idx[1] is not None:
                    value -= read(row, idx[1])
                values[name].append(value)
        if ((not ac and times[-1] < stop * (1 - 1e-8)) or (ac and times[0] <= 0)
                or any(t < s for s, t in zip(times, times[1:]))):
            raise CircuitError("بازهٔ محور تحلیل ngspice ناقص یا نامعتبر است")
        if any(not math.isfinite(abs(v)) for series in (times, *values.values()) for v in series):
            raise CircuitError("خروجی ngspice شامل مقدار نامتناهی یا نامعتبر است")
        units = {name: {"v": "V", "i": "A"}.get(name[0], "") for name in selected}
        signals = {name: tuple(values[name]) for name in selected}
        if ac:
            return FrequencyResult(tuple(times), signals, units)
        measured = {spec.name: _measure_values(times, values[spec.trace], spec) for spec in measurements}
        return TransientResult(tuple(times), signals, units, measured)
    except (TypeError, ValueError, UnicodeError, IndexError) as exc:
        raise CircuitError("دادهٔ تحلیل ngspice ناقص یا نامعتبر است") from exc


def simulate_spice(code: str, *, model_files: Mapping[str, str] | None = None) -> TransientResult | FrequencyResult:
    """Run one bounded transient or frequency analysis with ngspice."""
    netlist, analysis, stop, traces, measurements = _simulation_input(load_spice(code, model_files))
    solver = shutil.which("ngspice") or shutil.which("ngspice_con")
    if solver is None:
        raise CircuitError("برای تحلیل SPICE، ngspice باید در PATH نصب باشد")
    with tempfile.TemporaryDirectory(prefix="sarv_spice_") as folder:
        root = Path(folder)
        (root / "circuit.cir").write_text(netlist, encoding="utf-8")
        env = os.environ.copy()
        env.pop("SPICE_ASCIIRAWFILE", None)
        try:
            proc = subprocess.run([solver, "-b", "-n", "-r", "result.raw", "circuit.cir"],
                                  cwd=root, env=env, capture_output=True, timeout=20)
        except subprocess.TimeoutExpired as exc:
            raise CircuitError("مهلت تحلیل ngspice به پایان رسید") from exc
        except OSError as exc:
            raise CircuitError(f"اجرای ngspice ناموفق بود: {exc}") from exc
        result = root / "result.raw"
        output = (proc.stderr + b"\n" + proc.stdout).decode("utf-8", "replace")
        failure = next((s.strip() for s in output.splitlines()
                        if re.search(r"\b(error|fatal|aborted|timestep too small)\b", s, re.I)), "")
        if proc.returncode or failure or not result.is_file():
            raise CircuitError(f"تحلیل ngspice ناموفق بود: {failure[:240] or proc.returncode}")
        return _read_simulation(result, analysis, stop, traces, measurements)
