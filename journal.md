# Journal

Newest entry last. Each entry: what was done, what was learned, what is next.

## 2026-12-10

All of the work so far happened on this day, in eight pull requests.

* **Start.** Paper proof (`docs/twist-central-value.md`), numerical checks (`scripts/`) and the
  Lean statements with `sorry`. Main statement stated for the family `p ≡ 3 (mod 8)`.
* **#1 `InfiniteFamily`.** Piece C proved with Dirichlet's theorem.
* **#2 central value.** Integrality and parity of the central value deduced from (K).
* **#3 CI.** Build, axiom check, frozen main statement, kernel replay, numerical checks.
* **#4 square lattice.** `℘` facts: `g₂ = 4`, `g₃ = 0`, `℘(iz) = −℘(z)`, `℘(ϖ/2) = 1`,
  `℘(ϖ/(2+2i)) = i`. Mathlib has no addition formula, so the last one splits `ϖℤ[i]` into the
  cosets of `(1+i)ϖℤ[i]`.
* **#5 descent.** `finite_point` proved by an explicit 2-isogeny descent on `den x`, with no group
  law and no Mordell–Weil. A 2-Selmer computation alone was not enough.
* **#6 L-series bridge.** `LSeries_curve_eq` reduced to three local-factor lemmas, Gauss and Hecke.
* **#7 continuation.** `exists_continuation` proved: the twisted theta kernel is a sum over
  residue classes mod `p` of products of Mathlib's Hurwitz kernels, hence a strong FE-pair.
* **#8 Hecke and Gauss.** Multiplicativity, prime-power recursion, `coeff (2ᵏ) = 0`, and
  `trace_eq_coeff` (Gauss's count of points on `y² = x³ − x`).
* **#9 cleanup.** Removed `FEPair`, `Positivity`, `Dirichlet` and `LOne` (10 `sorry`, not imported
  by the main chain, replaced by `TwistContinuation`). Fixed every Lean linter warning
  (unused section variable, `haveI`, unused variable, module-system import of Mathlib). Local
  build now shows only the 6 remaining `sorry`. README and roadmap rewritten.

**Lessons.** Proving the continuation through Mathlib's Hurwitz kernels made the hand-written
positivity route unnecessary. `lake` warns when a file imports `Mathlib` without `module`.

**State.** 6 `sorry`: 3 in `LSeriesBridge.lean`, 3 in `TwistCentralValue.lean`.
**Next.** The three local-factor lemmas (`LFunction_curve_isMultiplicative`, `_prime_pow_good`,
`_prime_pow_bad`), then the central-value lemmas (`A_eq`, `centralValue_rat`,
`isIntegral_A_sq_div_two`).

## 2026-12-10 (continued)

* **Critical reading of `docs/twist-central-value.md`.** The argument of §4 (rationality, integrality
  at odd primes) and the case `p ≡ 7 (mod 8)` are not needed for non-vanishing: `A` algebraic and
  `v(A) > 0` at one prime above `2` are enough (§5bis). The estimates of §5.3 come from Razar and
  are not independently checked; they are the main risk.
* **`LFunction_isMultiplicative` proved** (`LSeriesBridge.lean`). The residue field of the
  completion at `v` has `ℓ` elements (`card_residue`, from `Rat.HeightOneSpectrum.primesEquiv` and
  `PadicInt.residueField`), so each local factor `ofPowerSeries ℓ f`, with `f(0) = 1`, is
  multiplicative.

**State.** 5 `sorry`: 2 in `LSeriesBridge.lean`, 3 in `TwistCentralValue.lean`.
**Next.** `LFunction_curve_prime_pow_bad` (the Euler product at `ℓᵏ` is the factor at `ℓ`; the
minimal model at `2` and `p` has additive reduction since `v(Δ) = 6` and `v(c₄) ∈ {4, 2}`).
