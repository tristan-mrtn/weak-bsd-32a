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

## How it was made

The whole repository (paper proofs, numerical checks, Lean) was written by Claude agents in one day,
2026-12-10 (first commit 08:50 UTC, last 23:16 UTC, 61 commits, ~8 700 lines of Lean in `WeakBSD32a/`),
under the direction of the repository owner, who set the rules above and approved each stage.

### Organisation

* An **orchestrator** (top-tier model, medium effort) plans, writes the prompts, reviews every result,
  runs `lake build` and `check_axioms.sh` itself, and commits. It writes no long proof.
* **Sub-agents**, one Lean agent at a time, each with a self-contained prompt (file, exact statement,
  useful lemmas, build command, strict rules) and a report of at most 10 lines:

| Tier | Effort | Used for |
|---|---|---|
| small model | low | numerical scripts, documentation, cleanup |
| mid model | medium | statements, proof of a well-cut lemma |
| top-tier model | high | paper proofs, plans, lemmas still blocked after a mid-tier attempt |
| last-resort model | high | only with the owner's explicit agreement (never needed) |

* Every identity is checked numerically (mpmath, `℘` via theta functions) **before** any Lean proof.
* One draft PR per stage, stacked: #11 → #12 (2-adic estimate) → #13 (identity (K)).

### Cost of the last stage: identity (K), the final gap

Measured for the stage that closed the last `sorry` (`A_eq`, PR #13; `docs/twist-central-value.md`
§3bis, roadmap K1–K15). Token counts are the sub-agents' own totals; the orchestrator's tokens were not
measured. Earlier stages (descent, continuation, Hecke, the 2-adic estimate) ran in previous sessions
whose token use was not recorded.

| Task | Tier | Tokens | Agent time |
|---|---|---:|---:|
| numerical check of R 2.16, R 2.18 | small | 69 k | 0.5 min |
| plan §3bis (cotangent-series route), `check_A_eq_plan.py` | top-tier | 316 k | 27 min |
| statements K1–K15 with `sorry` | mid | 120 k | 4 min |
| K1 cotangent series `cotZ` | mid | 116 k | 4 min |
| K2 quasi-period, K3 Fourier expansion of `R` | mid | 114 k | 4 min |
| K4 simple poles, K9 distribution relation | mid | 109 k | 6 min |
| K5 sign of `℘'(z₁)`, K8 `A` purely imaginary | mid | 117 k | 5 min |
| K6 `1/(℘ − i)` through `cotZ` (Liouville), K7 constants | mid | 201 k | 12 min |
| K10 `L(1)` as a Mellin integral, K11 Bessel `K_{1/2}` | mid | 116 k | 6 min |
| K12 mixed integral of the theta kernels | mid | 139 k | 15 min |
| K13 `L(1)` through `R` | mid | 99 k | 3 min |
| K14 character bookkeeping | mid | 133 k | 6 min |
| K15 assembly: identity (K) | mid | 134 k | 5 min |
| cleanup (Verify.lean, docstrings, README) | small | 105 k | 2 min |
| **total (sub-agents)** | | **≈ 1.89 M** | **≈ 1 h 38** |

By tier: small ≈ 174 k, mid ≈ 1.40 M, top-tier ≈ 316 k, last-resort 0. All fifteen lemmas were proved
at the first mid-tier attempt: no escalation was needed. Wall clock for the stage: about 4 h
(19:15–23:16 UTC), including a ~1 h 50 pause on a usage limit; about 3 000 lines of Lean added.
The route chosen avoids Weierstrass `ζ`, Legendre's relation and Kronecker's limit formula (none of
which is in Mathlib): `1/(℘ − i)` is written with a cotangent series, and `L(1)` is read off the
functional equation of the theta kernels already used for the continuation.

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
