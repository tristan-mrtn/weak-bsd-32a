# weak-bsd-32a

Lean 4 formalization, in progress, of the weak Birch–Swinnerton-Dyer statement for an infinite
family of elliptic curves: for every prime `p ≡ 3 (mod 8)`, the curve `y² = x³ − p²x` (a twist
of LMFDB 32.a3) has `L(E_p, 1) ≠ 0` and finitely many rational points.

* `docs/roadmap.md`: the plan and the state of the art.
* `docs/twist-central-value.md`: the paper proof that `√p · L(E_p, 1) / ϖ` is an integer
  `≡ (p+1)/4 (mod 2)` (after Razar 1974 and Birch–Swinnerton-Dyer 1965).
* `scripts/`: numerical checks (`python3 scripts/check_twist_central_value.py`).
* `WeakBSD32a/`: Lean sources (Lean `v4.36.0`, Mathlib `fc4f59e`). Statements are written
  first with `sorry`, then proved. No new axioms.

**State**: `lake build` has no warning other than the 6 remaining `sorry`: 3 in
`LSeriesBridge.lean` (local factors) and 3 in `TwistCentralValue.lean` (identity (K), rationality,
integrality). Proved: `finite_point`, the continuation, Gauss and Hecke, the square lattice.

Build: `lake build`.
