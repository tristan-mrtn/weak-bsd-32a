# weak-bsd-32a

Lean 4 formalization of the weak Birch–Swinnerton-Dyer statement for an infinite
family of elliptic curves. For every prime `p ≡ 3 (mod 8)`, the curve `E_p : y² = x³ − p²x`
(a quadratic twist of LMFDB 32.a3) satisfies

* `L(E_p, 1) ≠ 0`, and
* `E_p(ℚ)` is finite,

and there are infinitely many such primes. The frozen main statement is written out in full in
`Verify.lean`; its proof is `InfiniteFamily.infinite_setOf_weakBSDRankZero`.

## Status

**Finished: no `sorry`.** The main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Piece | State | Lean | Notes |
|---|---|---|---|
| `E_p(ℚ)` finite | proved | `Descent.lean` | `docs/descent.md` |
| infinitely many `p ≡ 3 (mod 8)` | proved | `InfiniteFamily.lean` | Dirichlet's theorem from Mathlib |
| continuation of `L(E_p, s)` | proved | `TwistContinuation.lean` | `docs/continuation.md` |
| Hecke relations, Gauss point count | proved | `Hecke.lean`, `Gauss.lean` | `docs/hecke-gauss.md` |
| `℘` of the square lattice | proved | `SquareLattice.lean` | `docs/twist-central-value.md` §1 |
| Mathlib's `LFunction` is the twisted series | proved | `LSeriesBridge.lean` | `docs/lseries-bridge.md` |
| central value: 2-adic estimate of `A` | proved | `TwoIntegral`, `DivisionValues`, `DivisionPolyChange`, `DivisionRoot`, `EllipticLiouville`, `WeierstrassQ` | §5bis–5quater |
| central value: identity (K) | proved | `CotSeries.lean`, `DivisionValueSum.lean`, `TwistValue.lean`, `TwistCentralValue.lean` | `docs/twist-central-value.md` §3bis |

`lake build` reports no warning. The plan and the status of each lemma are in
`docs/roadmap.md`; the history is in `journal.md`.

## Layout

* `WeakBSD32a/`: the Lean sources.
* `Verify.lean`: finished theorems and the frozen main statement. CI fails if one of them uses
  `sorry` or an axiom other than `propext`, `Classical.choice`, `Quot.sound`.
* `InProgress.lean`: theorems not finished yet. Reported by CI, not checked.
* `docs/`: the paper proofs, one note per Lean file.
* `scripts/`: numerical checks of the formulas and the CI helpers.
* `.github/workflows/verification.yml`: CI (build, axioms, statement, kernel replay, numerics).

## Build

Lean `v4.36.0`, Mathlib pinned in `lake-manifest.json`.

```bash
lake exe cache get
lake build
bash scripts/check_axioms.sh
python3 scripts/check_kernels.py
```

## Rules

* No new axioms, and no `sorry` in a finished theorem.
* A statement is never weakened to remove a `sorry`.
* The main statement in `Verify.lean` must not change.
