"""Lossless stdlib-only Python bridge for nlspec's data-only interop CLI.

``pack(value, lean_type)`` produces the wire accepted by TypedValue.from_python.
``Some(None)`` distinguishes ``some none`` from ``none``. Unpacking always
retains Some wrappers so nested options remain distinct.
Importing this module reads no configuration and starts no process.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
import math
import re
import struct
import subprocess
import tempfile
from typing import Any


class InteropError(ValueError):
    pass


@dataclass(frozen=True)
class Some:
    value: Any


def _type_desc(value: dict) -> dict:
    if type(value) is not dict or set(value) != {"kind", "arguments", "result"}:
        raise InteropError("TypeDesc requires exactly kind, arguments and result")
    if value["kind"] != "Function" or type(value["arguments"]) is not list:
        raise InteropError("TypeDesc must be a Function with an argument list")
    args = [_type(arg) for arg in value["arguments"]]
    if len(args) > 64:
        raise InteropError("too many function arguments")
    result = _type(value["result"])
    return {"kind": "Function", "arguments": args, "result": result}


def _type(text: str | dict):
    if isinstance(text, dict):
        kind = text.get("kind")
        expected = {
            "Function": {"kind", "arguments", "result"},
            "List": {"kind", "element"}, "Array": {"kind", "element"},
            "Option": {"kind", "value"},
            "Product": {"kind", "left", "right"},
            "HashMap": {"kind", "key", "value"},
            "Fin": {"kind", "bound"},
            **{name: {"kind"} for name in {"Unit", "Bool", "Nat", "Int", "UInt8", "Rat", "Float", "String", "Char"}},
        }.get(kind)
        if expected is None:
            raise InteropError("unsupported TypeDesc kind: " + repr(kind))
        if set(text) != expected:
            raise InteropError("unexpected or missing type fields for " + kind)
        if kind == "Function":
            if type(text["arguments"]) is not list or len(text["arguments"]) > 64:
                raise InteropError("Function arguments must be a bounded list")
            return ("Function", tuple(_type(x) for x in text["arguments"]), _type(text["result"]))
        if kind in {"List", "Array", "Option"}:
            key = "value" if kind == "Option" else "element"
            return (kind, _type(text[key]))
        if kind in {"Product", "HashMap"}:
            return (kind, _type(text["left"] if kind == "Product" else text["key"]), _type(text["right"] if kind == "Product" else text["value"]))
        if kind == "Fin":
            if type(text["bound"]) is not str or re.fullmatch(r"[0-9]+", text["bound"]) is None:
                raise InteropError("Fin bound requires decimal string")
            return ("Fin", _decimal(text["bound"]))
        return (kind,)
    tokens = re.findall(r"Std\.HashMap|[A-Za-z_][A-Za-z_0-9.]*|[0-9]+|[()×]|ℕ|ℤ|ℚ", text)
    if re.sub(r"\s+", "", "".join(tokens)) != re.sub(r"\s+", "", text):
        raise InteropError("unsupported Lean type syntax")
    pos = 0
    arity = {"List": 1, "Array": 1, "Option": 1, "Prod": 2, "HashMap": 2, "Std.HashMap": 2}
    def atom(depth=0):
        nonlocal pos
        if depth > 64 or pos >= len(tokens):
            raise InteropError("invalid or excessively nested Lean type")
        token = tokens[pos]
        pos += 1
        if token == "(":
            result = product(depth + 1)
            if pos >= len(tokens) or tokens[pos] != ")":
                raise InteropError("missing closing parenthesis")
            pos += 1
            return result
        token = {"ℕ": "Nat", "ℤ": "Int", "ℚ": "Rat", "Prod": "Product", "HashMap": "Std.HashMap"}.get(token, token)
        if token == "Fin":
            if pos >= len(tokens) or not tokens[pos].isascii() or not tokens[pos].isdigit():
                raise InteropError("Fin requires a literal natural bound")
            bound = _decimal(tokens[pos]); pos += 1
            return (token, bound)
        count = arity.get(token, 2 if token == "Product" else 0)
        if count:
            return (token, *(atom(depth + 1) for _ in range(count)))
        if token not in {"Nat", "Int", "Rat", "Float", "Bool", "Char", "String", "Unit", "UInt8"}:
            raise InteropError("unsupported value type: " + token)
        return (token,)
    def product(depth=0):
        nonlocal pos
        left = atom(depth)
        if pos < len(tokens) and tokens[pos] == "×":
            pos += 1
            return ("Product", left, product(depth + 1))
        return left
    result = product()
    if pos != len(tokens):
        raise InteropError("unexpected type arguments")
    return result


def _key_type(t):
    if t[0] in {"Float", "List", "Array", "Std.HashMap"}:
        return False
    return all(_key_type(c) for c in t[1:] if isinstance(c, tuple))


def _reliable_key(k):
    return (type(k) in (int, bool, str, Fraction, type(None))
            or type(k) is tuple and all(_reliable_key(x) for x in k)
            or isinstance(k, Some) and _reliable_key(k.value))


def _int_text(n):
    # Avoid Python's process-wide decimal-digit limit without mutating it.
    if n == 0:
        return "0"
    sign = "-" if n < 0 else ""
    n = abs(n)
    chunks = []
    while n:
        n, r = divmod(n, 1_000_000_000)
        chunks.append(r)
    return sign + str(chunks[-1]) + "".join(f"{x:09d}" for x in reversed(chunks[:-1]))


def _scalar_string(v):
    return type(v) is str and all(not 0xD800 <= ord(c) <= 0xDFFF for c in v)


def pack(value: Any, lean_type: str | dict | None = None, *, strict: bool = False) -> dict:
    """Pack real Python values without coercing bool to int or rounding numbers.

    Legacy callers may request decimal float -> Rat via Fraction(str(value)).
    Strict callers reject that conversion, which is required for canonical
    results in the typed task workflow. Integral floats never become ints.
    Option Some values may be explicit; non-None values are wrapped when typed.
    """
    t = _type(lean_type) if lean_type is not None else None
    pending = [t] if t else []
    while pending:
        current = pending.pop()
        if current[0] == "Std.HashMap" and not _key_type(current[1]):
            raise InteropError("unsupported HashMap key type (requires exact, hashable equality)")
        pending.extend(c for c in current[1:] if isinstance(c, tuple))
    return _pack(value, t, 0, strict)


def _pack(v, t, depth, strict=False):
    if depth > 64:
        raise InteropError("value nesting limit exceeded")
    kind = t[0] if t else None
    child = lambda v, t=None: _pack(v, t, depth + 1, strict)
    if kind == "Option":
        if v is None:
            return {"tag": "none"}
        if isinstance(v, Some):
            v = v.value
        return {"tag": "some", "value": child(v, t[1])}
    if kind == "Unit":
        if v is not None and not (type(v) is tuple and not v):
            raise InteropError("Unit requires None or ()")
        return {"tag": "unit"}
    if t is not None and (v is None or isinstance(v, Some)):
        raise InteropError(kind + " does not accept None/Some")
    if kind in {"Nat", "Int", "UInt8", "Fin"}:
        if type(v) is not int:
            raise InteropError(kind + " requires Python int (not bool)")
        if kind == "Nat" and v < 0 or kind == "UInt8" and not 0 <= v <= 255 or kind == "Fin" and not 0 <= v < t[1]:
            raise InteropError("integer outside " + kind + " range")
    elif kind == "Rat":
        if strict and type(v) is float:
            raise InteropError("Float cannot be losslessly returned as Rat")
        if type(v) not in (int, float, Fraction) or type(v) is float and not math.isfinite(v):
            raise InteropError("Rat requires exact Fraction, int or finite decimal float")
        v = Fraction(str(v)) if type(v) is float else Fraction(v)
    elif kind == "Float":
        if strict and type(v) is int:
            raise InteropError("Int cannot be losslessly returned as Float")
        if type(v) not in (int, float):
            raise InteropError("Float requires int or finite float")
        try:
            v = float(v)
        except OverflowError as exc:
            raise InteropError("Float overflow") from exc
    elif kind == "Bool" and type(v) is not bool:
        raise InteropError("Bool requires bool")
    elif kind in {"String", "Char"}:
        if not _scalar_string(v) or kind == "Char" and len(v) != 1:
            raise InteropError(kind + " requires Unicode scalar string")
    elif kind in {"List", "Array", "Product"}:
        if type(v) not in (list, tuple) or kind == "Product" and len(v) != 2:
            raise InteropError(kind + " requires collection/pair")
        children = [child(x, t[i + 1] if kind == "Product" else t[1]) for i, x in enumerate(v)]
        return {"tag": "tuple" if kind == "Product" else "list", "items": children}
    elif kind == "Std.HashMap":
        if not _key_type(t[1]):
            raise InteropError("unsupported HashMap key type (requires exact, hashable equality)")
        entries = v.items() if type(v) is dict else v
        if not isinstance(entries, (list, tuple)) and type(v) is not dict:
            raise InteropError("HashMap requires dict or entry pairs")
        result = []
        for p in entries:
            if not isinstance(p, (tuple, list)) or len(p) != 2:
                raise InteropError("HashMap entries require pairs")
            result.append([child(p[0], t[1]), child(p[1], t[2])])
        return {"tag": "dict", "entries": result}
    if v is None:
        return {"tag": "none"}
    if isinstance(v, Some):
        return {"tag": "some", "value": child(v.value)}
    if type(v) is bool:
        return {"tag": "bool", "value": v}
    if type(v) is int:
        return {"tag": "int", "value": _int_text(v)}
    if type(v) is Fraction:
        return {"tag": "rat", "numerator": _int_text(v.numerator), "denominator": _int_text(v.denominator)}
    if type(v) is float:
        if not math.isfinite(v):
            raise InteropError("Float must be finite")
        return {"tag": "float", "bits": struct.pack(">d", v).hex()}
    if _scalar_string(v):
        return {"tag": "char" if kind == "Char" else "string", "value": v}
    if type(v) in (tuple, list):
        return {"tag": "tuple" if type(v) is tuple else "list", "items": [child(x) for x in v]}
    if type(v) is dict:
        if not all(_reliable_key(k) for k in v):
            raise InteropError("unsupported dict key: requires exact, hashable equality")
        return {"tag": "dict", "entries": [[child(k), child(v)] for k, v in v.items()]}
    raise InteropError("unsupported Python value: " + type(v).__name__)


def _decimal(s):
    if type(s) is not str or re.fullmatch(r"-?[0-9]+", s) is None:
        raise InteropError("integer requires decimal string")
    digits = s.lstrip("-")
    n = 0
    for start in range(0, len(digits), 9):
        chunk = digits[start:start + 9]
        n = n * 10**len(chunk) + int(chunk)
    return -n if s.startswith("-") else n


def unpack(wire: dict) -> Any:
    """Decode wire to Python int/Fraction/tuple/list/dict/Some/None.

    Dict entries use Python's last-write-wins behavior. Non-finite floating
    point values and keys with unreliable equality are rejected.
    """
    return _unpack(wire, 0)


def unpack_for_callable(wire: dict, lean_type: str | dict) -> Any:
    """Map a typed wire to a conventional Python function argument.

    A nested Option has no injective None/plain-value representation, so it is
    rejected instead of collapsing `none` and `some none`.
    """
    def convert(value, typ):
        kind = typ[0]
        if kind == "Option":
            if typ[1][0] == "Option":
                raise InteropError("nested Option has no lossless native Python call mapping")
            if value is None:
                return None
            if not isinstance(value, Some):
                raise InteropError("Option wire did not decode to Some/None")
            return convert(value.value, typ[1])
        if kind in {"List", "Array"}:
            return [convert(item, typ[1]) for item in value]
        if kind == "Product":
            return (convert(value[0], typ[1]), convert(value[1], typ[2]))
        if kind == "Std.HashMap":
            return {convert(k, typ[1]): convert(v, typ[2]) for k, v in value.items()}
        return value
    return convert(unpack(wire), _type(lean_type))


def _unpack(w, depth):
    if depth > 64 or type(w) is not dict or type(w.get("tag")) is not str:
        raise InteropError("expected bounded tagged wire object")
    tag = w["tag"]
    fields = {"int": {"value"}, "nat": {"value"}, "uint8": {"value"}, "fin": {"value"},
              "rat": {"numerator", "denominator"}, "float": {"bits"}, "bool": {"value"},
              "string": {"value"}, "char": {"value"}, "unit": set(), "none": set(),
              "some": {"value"}, "tuple": {"items"}, "list": {"items"}, "array": {"items"}, "dict": {"entries"}}
    if tag not in fields or set(w) != {"tag"} | fields[tag]:
        raise InteropError("unexpected or missing wire fields")
    child = lambda x: _unpack(x, depth + 1)
    if tag in {"int", "nat", "uint8", "fin"}:
        n = _decimal(w["value"])
        if tag in {"nat", "fin"} and n < 0 or tag == "uint8" and not 0 <= n <= 255:
            raise InteropError("integer out of range")
        return n
    if tag == "rat":
        n, d = _decimal(w["numerator"]), _decimal(w["denominator"])
        if not d:
            raise InteropError("zero rational denominator")
        return Fraction(n, d)
    if tag == "float":
        if type(w["bits"]) is not str or re.fullmatch(r"[0-9a-fA-F]{16}", w["bits"]) is None:
            raise InteropError("Float requires sixteen hexadecimal digits")
        f = struct.unpack(">d", bytes.fromhex(w["bits"]))[0]
        if not math.isfinite(f):
            raise InteropError("Float must be finite")
        return f
    if tag == "bool":
        if type(w["value"]) is not bool:
            raise InteropError("Bool requires boolean")
        return w["value"]
    if tag in {"string", "char"}:
        s = w["value"]
        if not _scalar_string(s) or tag == "char" and len(s) != 1:
            raise InteropError("invalid Unicode scalar string")
        return s
    if tag == "none":
        return None
    if tag == "unit":
        return ()
    if tag == "some":
        return Some(child(w["value"]))
    if tag in {"tuple", "list", "array"}:
        if type(w["items"]) is not list:
            raise InteropError("items must be an array")
        result = [child(x) for x in w["items"]]
        return tuple(result) if tag == "tuple" else result
    if type(w["entries"]) is not list:
        raise InteropError("entries must be an array")
    result = {}
    for entry in w["entries"]:
        if type(entry) is not list or len(entry) != 2:
            raise InteropError("dict entry requires pair")
        key, value = map(child, entry)
        if not _reliable_key(key):
            raise InteropError("unsupported dict key: requires exact, hashable equality")
        result[key] = value
    return result


def _type_desc(value: dict) -> dict:
    if type(value) is not dict or set(value) != {"kind", "arguments", "result"}:
        raise InteropError("TypeDesc requires exactly kind, arguments and result")
    if value["kind"] != "Function" or type(value["arguments"]) is not list:
        raise InteropError("TypeDesc must be a Function with an argument list")
    if len(value["arguments"]) > 64:
        raise InteropError("too many function arguments")
    for argument in value["arguments"]:
        _type(argument)
    _type(value["result"])
    return value


def test_type_desc_dict_round_trip():
    type_desc = {"kind": "List", "element": {"kind": "Rat"}}
    wire = pack([Fraction(1, 2)], type_desc)
    assert unpack(wire) == [Fraction(1, 2)]


def test_type_desc_product_preserves_tuple_shape():
    type_desc = {"kind": "Product", "left": {"kind": "Int"}, "right": {"kind": "String"}}
    wire = pack((3, "x"), type_desc)
    assert wire["tag"] == "tuple"
    assert unpack(wire) == (3, "x")


class Client:
    """One-shot CLI client; executable and arguments are explicitly supplied."""

    def __init__(self, executable: str = "nlspec", args=("interop",), timeout: float = 30):
        self.command = [executable, *args]
        self.timeout = timeout

    def request(self, request: dict) -> dict:
        with tempfile.NamedTemporaryFile(mode="w", suffix=".json", encoding="utf-8") as source:
            json.dump(request, source, ensure_ascii=True, allow_nan=False)
            source.flush()
            completed = subprocess.run([*self.command, "--input", source.name],
                                       text=True, capture_output=True, timeout=self.timeout, check=False)
        if completed.returncode:
            raise InteropError(completed.stderr.strip() or "interop CLI failed")
        try:
            response = json.loads(completed.stdout)
        except (ValueError, TypeError) as exc:
            raise InteropError("interop CLI returned invalid JSON") from exc
        if type(response) is not dict:
            raise InteropError("interop CLI response must be object")
        if response.get("ok") is False or "error" in response:
            raise InteropError(str(response.get("error", response)))
        return response

    def from_python(self, value: Any, lean_type: str) -> dict:
        return self.request({"operation": "from_python", "lean_type": lean_type,
                             "value": pack(value, lean_type)})

    def from_lean(self, literal: str, lean_type: str) -> Any:
        response = self.request({"operation": "from_lean", "lean_type": lean_type,
                                 "literal": literal})
        return unpack(response["python_value"])

    def inspect_type(self, lean_type: str) -> dict:
        return self.request({"operation": "inspect_type", "lean_type": lean_type})

    def inspect_type_desc(self, type_desc: dict) -> dict:
        return self.request({"operation": "inspect_type_desc", "type_desc": _type_desc(type_desc)})

    def value_from_json(self, value: Any, type_expr: dict) -> dict:
        _type(type_expr)
        return self.request({"operation": "value_from_json", "type_expr": type_expr, "value": value})

    def value_to_json(self, value: dict) -> dict:
        return self.request({"operation": "value_to_json", "value": value})

    def value_to_lean(self, value: dict) -> dict:
        return self.request({"operation": "value_to_lean", "value": value})

    def call_validate(self, signature: dict, arguments: list) -> dict:
        descriptor = _type_desc(signature)
        if len(arguments) != len(descriptor["arguments"]):
            raise InteropError("argument arity mismatch")
        packed = [pack(v, ty) for v, ty in zip(arguments, descriptor["arguments"])]
        return self.request({"operation": "call_validate", "signature": descriptor,
                             "arguments": packed})

    def round_trip(self, value: Any, lean_type: str) -> Any:
        return unpack(self.from_python(value, lean_type)["python_value"])
