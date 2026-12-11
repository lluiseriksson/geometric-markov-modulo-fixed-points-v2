#!/usr/bin/env python3
"""AST zero-float enforcer for src/ and tests/ of ARR-2026-1HR3DENYAZ9S8VCR v2.

Verifies that no file in src/ or tests/ contains float literals, float/complex casts,
numerical evaluation calls (.evalf, N(...), round(...)), or floating-point libraries
(math, numpy, scipy, cmath).
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_MODULES = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
FORBIDDEN_CALLS = {"float", "complex", "round", "evalf", "N"}


def audit_file(path: pathlib.Path) -> list[str]:
    errors: list[str] = []
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path}:{node.lineno}: forbidden float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    errors.append(f"{path}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_MODULES:
                    errors.append(f"{path}:{node.lineno}: forbidden import from {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden attribute call .{node.func.attr}()")
    return errors


def run_audit(repo_root: pathlib.Path | None = None) -> list[str]:
    root = repo_root or pathlib.Path(__file__).resolve().parent.parent
    all_errors: list[str] = []
    checked = 0
    for sub in ("src", "tests"):
        d = root / sub
        if not d.exists():
            continue
        for py in sorted(d.rglob("*.py")):
            checked += 1
            all_errors.extend(audit_file(py))
    if checked == 0:
        all_errors.append("No Python files found in src/ or tests/")
    return all_errors


def main() -> int:
    errors = run_audit()
    if errors:
        print("ZERO-FLOAT AST AUDIT FAILED:")
        for e in errors:
            print("  -", e)
        return 1
    print("ZERO-FLOAT AST AUDIT PASSED: 0 float literals, 0 float casts, 0 floating-point imports.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
