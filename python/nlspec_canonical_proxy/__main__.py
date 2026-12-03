"""Run one trusted CLEVER canonical Python function as a JSON proxy.

The Rust evaluator owns the request and records the response. This process only
executes canonical sources from the pinned CLEVER checkout.
"""
from __future__ import annotations

import ast
import json
import signal
import sys
from fractions import Fraction
from typing import Any
from nlspec_interop import pack as _interop_pack, unpack_for_callable as _interop_for_call

CANONICAL_TIMEOUT_SECONDS = 5

class _CanonicalTimeout(TimeoutError):
    pass

def _alarm_handler(signum, frame):
    raise _CanonicalTimeout(f"canonical function exceeded {CANONICAL_TIMEOUT_SECONDS}s timeout")


def _function_name(source: str) -> str:
    tree = ast.parse(source)
    functions = [
        node for node in tree.body
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
    ]
    if not functions:
        raise ValueError("expected at least one top-level function, found 0")
    # CLEVER's pinned Python references may define private helpers before the
    # public implementation (e.g. is_palindrome before make_palindrome).
    # The final top-level function is the public implementation by fixture
    # convention; execute() still compiles the complete source so helpers work.
    function = functions[-1]
    if isinstance(function, ast.AsyncFunctionDef):
        raise ValueError("async canonical functions are unsupported")
    return function.name


def _safe_checker_namespace() -> dict[str, Any]:
    return {
        "abs": abs, "all": all, "any": any, "bool": bool, "dict": dict,
        "enumerate": enumerate, "float": float, "int": int, "isinstance": isinstance,
        "len": len, "list": list, "map": map, "max": max, "min": min, "ord": ord,
        "pow": pow, "range": range, "repr": repr, "reversed": reversed, "round": round,
        "set": set, "sorted": sorted, "str": str, "sum": sum, "tuple": tuple,
        "type": type, "zip": zip, "Fraction": Fraction,
    }


def _compile_checker(source: str):
    tree = ast.parse(source)
    if any(isinstance(node, (ast.Import, ast.ImportFrom)) for node in ast.walk(tree)):
        raise ValueError("checker imports are unsupported")
    namespace = {"__builtins__": _safe_checker_namespace()}
    exec(compile(tree, "<generated-checker>", "exec"), namespace, namespace)
    checker = namespace.get("spec_to_python")
    if not callable(checker):
        raise ValueError("checker must define callable spec_to_python")
    return checker


def evaluate(source: str, arguments: list[Any]) -> Any:
    name = _function_name(source)
    namespace: dict[str, Any] = {}
    exec(compile(source, "<canonical-python>", "exec"), namespace, namespace)
    function = namespace[name]
    previous_handler = signal.signal(signal.SIGALRM, _alarm_handler)
    signal.setitimer(signal.ITIMER_REAL, CANONICAL_TIMEOUT_SECONDS)
    try:
        return function(*arguments)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous_handler)


def evaluate_checker(source: str, arguments: list[Any], output: Any) -> bool:
    checker = _compile_checker(source)
    return bool(checker(arguments, output))


def _standard_value(value: dict) -> Any:
    """Decode the pinned StandardProgramTests tagged Python value format."""
    kind = value["type"]
    if kind == "none":
        return None
    if kind in ("bool", "str"):
        return value["value"]
    if kind == "int":
        return int(value["value"])
    if kind == "float":
        return float.fromhex(value["value"])
    if kind == "fraction":
        return Fraction(int(value["numerator"]), int(value["denominator"]))
    if kind in ("list", "tuple"):
        items = [_standard_value(item) for item in value["items"]]
        return items if kind == "list" else tuple(items)
    if kind == "dict":
        return {_standard_value(k): _standard_value(v) for k, v in value["items"]}
    raise ValueError(f"unsupported StandardProgramTests value tag: {kind}")



def _one(request: dict) -> dict:
    if not isinstance(request, dict):
        raise ValueError("request must be an object")
    source = request.get("source")
    checker = request.get("checker")
    arguments = request.get("arguments")
    output = request.get("output")
    if checker is not None:
        if not isinstance(checker, str) or not checker.strip():
            raise ValueError("checker must be a nonempty string")
        if not isinstance(arguments, list):
            raise ValueError("arguments must be a JSON array")
        try:
            if request.get("standard_tagged") is True:
                arguments = [_standard_value(item) for item in arguments]
                output = _standard_value(output)
            elif request.get("interop_tagged") is True:
                types = request.get("argument_types")
                if not isinstance(types, list) or len(types) != len(arguments) or not isinstance(request.get("result_type"), str):
                    raise ValueError("typed checker requires exact argument and result types")
                arguments = [_interop_for_call(item, typ) for item, typ in zip(arguments, types)]
                output = _interop_for_call(output, request["result_type"])
            result = {"status": "ok", "accepted": evaluate_checker(checker, arguments, output)}
        except Exception as exc:
            result = {"status": "error", "error": f"{type(exc).__name__}: {exc}"}
        return result
    if not isinstance(source, str) or not source.strip():
        raise ValueError("source must be a nonempty string")
    if not isinstance(arguments, list):
        raise ValueError("arguments must be a JSON array")
    try:
        if request.get("typed_arguments") is not None:
            if not isinstance(request["typed_arguments"], list) or not isinstance(request.get("result_type"), str):
                raise ValueError("typed canonical call requires arguments and result type")
            types = request.get("argument_types")
            if not isinstance(types, list) or len(types) != len(request["typed_arguments"]):
                raise ValueError("typed canonical call requires exact argument types")
            typed_arguments = [_interop_for_call(item, typ) for item, typ in zip(request["typed_arguments"], types)]
            output = evaluate(source, typed_arguments)
            result = {"status": "ok", "output_typed": _interop_pack(output, request["result_type"], strict=True)}
        else:
            result = {"status": "ok", "output": evaluate(source, arguments)}
    except Exception as exc:
        result = {"status": "error", "error": f"{type(exc).__name__}: {exc}"}
    return result


def main() -> int:
    if "--jsonl" in sys.argv:
        for line in sys.stdin:
            if not line.strip():
                continue
            try:
                result = _one(json.loads(line))
            except Exception as exc:
                result = {"status": "error", "error": f"{type(exc).__name__}: {exc}"}
            json.dump(result, sys.stdout, ensure_ascii=False, separators=(",", ":")); sys.stdout.write("\n"); sys.stdout.flush()
        return 0
    request = json.load(sys.stdin)
    result = _one(request)
    json.dump(result, sys.stdout, ensure_ascii=False, separators=(",", ":")); sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
