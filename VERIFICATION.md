# Formal and Exact Verification Summary (`ARR-2026-1HR3DENYAZ9S8VCR` v2)

- **Lean 4.36.0 (`leanprover/lean4:v4.36.0`, zero-Mathlib):**
  - 5 standalone modules (`OrderedFieldCore.lean`, `RecoverabilityAndFixedPoints.lean`, `BulkCollarComparison.lean`, `IsingSemigroupParadox.lean`, `TwoProjectionInheritance.lean`) plus `AuditAxioms.lean`.
  - 48 audited headline theorems built with `-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`.
  - 19/48 theorems axiom-free; all 48 verified strictly within `[propext, Classical.choice, Quot.sound]`.
- **Zero-Float Exact Python/SymPy Suite:**
  - `src/ast_zero_float_audit.py`: PASS (0 float literals, casts, or numeric libraries across `src/` and `tests/`).
  - `src/exact_verify.py`: PASS (5/5 exact rational & symbolic suites via `fractions.Fraction` and SymPy `Rational`).
  - `pytest -v -W error tests/`: PASS (6/6 tests).
- **Manuscript & Presentation Gate:**
  - `paper.pdf` (18 pages A4, 4 vector PDF figures, 0 LaTeX warnings, 0 overfull hboxes, canonical Page-1 bold vertical AIRR.SCIENCE stamp, SHA-256 `da7c169ba4769da99ea533315fccaea802d9e0d1a49c755c585a168f52c1a486`).
  - `check_pdf_presentation.py --pdf paper.pdf --arr-id ARR-2026-1HR3DENYAZ9S8VCR`: PASSED.
