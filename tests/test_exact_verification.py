"""Pytest verification suite (zero-float) for ARR-2026-1HR3DENYAZ9S8VCR v2."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    errors = ast_zero_float_audit.run_audit(ROOT)
    assert errors == [], f"AST zero-float audit violations: {errors}"


def test_suite_1_fawzi_renner_and_markov() -> None:
    res = exact_verify.suite_1_fawzi_renner_and_markov()
    assert res["status"] == "pass"
    assert res["ising_n5_exact_markov_factorization_configs"] == 32


def test_suite_2_fixed_points_and_quotient_mlsi() -> None:
    res = exact_verify.suite_2_fixed_points_and_quotient_mlsi()
    assert res["status"] == "pass"
    assert res["pythagoras_exact_zero_residual"] is True


def test_suite_3_bulk_collar_and_2d_vacuity() -> None:
    res = exact_verify.suite_3_bulk_collar_and_2d_vacuity()
    assert res["status"] == "pass"
    assert res["n4_v1_excess"] == "8/85"
    assert res["ladder_2x3_D_B_PU_X"] == "0"
    assert res["ladder_2x3_var_PU_X"] == "137113065/26020201"


def test_suite_4_ising_semigroup_paradox() -> None:
    res = exact_verify.suite_4_ising_semigroup_paradox()
    assert res["status"] == "pass"
    assert res["full_16state_invariance_verified"] is True


def test_suite_5_two_projection_inheritance_and_dfs() -> None:
    res = exact_verify.suite_5_two_projection_inheritance_and_dfs()
    assert res["status"] == "pass"
    assert res["ising_5spin_exact_eta"] == "9/25"
    assert res["dfs_4d_kernel_dim"] == 4
