# `no-big-claims/oeis-a245046`

Unconditional, kernel-checked Lean `v4.34.1` formalization (14 modules, 21,568 lines, 0 `sorry`, 0 warnings under `-DwarningAsError=true`, axioms strictly `[propext, Classical.choice, Quot.sound]`) proving:

1. **General All-`C` Theorem (`TwoBand.A245046.finite_non_fib_all`):** for every integer $C \ge 1$, there are only finitely many non-Fibonacci natural numbers $k$ satisfying $k^2 + C = F_i F_j$ ($1 \le i \le j$).
2. **Exact OEIS A245046 Conjecture (`OMA.solution_oeis_a245046`):** definitionally equal to unmodified `OMA.S_oeis_a245046.main` for all $n \ge 1$.
3. **Standalone Opposite-Parity Theorem (`Proofs/A245046OppositeOnly.lean`):** proves `finite_opposite_parity_all` and `OMA.R_oeis_a245046_R1.H1` with **zero dependency on `no-big-claims/twoband`** (depends solely on Mathlib + public `openai/math`).

## Architecture
- **Piece 1 — Equal parity (`i % 2 = j % 2`, 7 modules):** `EqualParityBoundedRatio`, `ProfileD`, `FieldSetup`, `HeightsAndLocal`, `RatioBound`, `Row4Siegel` (using `OAI.NumberTheory.ABC` + `@mdunn416`'s cubic reduction), `Unconditional`.
- **Piece 2 — Opposite parity (`i % 2 ≠ j % 2`, 7 modules):** `K3Algebra`, `K3Scheme`, `K3Laurent`, `K3Covers` (pure Mathlib), `K3Abhyankar` (pure Mathlib), `K3CurveExclusion`, `OppositeParity` (via `OAI.NumberTheory.Vojta.strong_bombieri_lang`).

## Reproduce
Full proof (requires `no-big-claims/twoband` + pinned `openai/math`):
```sh
OAI_MATH_DIR=/path/to/openai-math TWOBAND_DIR=/path/to/twoband ./scripts/setup.sh
./scripts/verify.sh
```
Opposite-parity only (requires only public `openai/math` + Mathlib):
```sh
OAI_MATH_DIR=/path/to/openai-math ./scripts/setup.sh --opposite-only
./scripts/verify.sh --opposite-only
```
