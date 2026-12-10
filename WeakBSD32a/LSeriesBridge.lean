/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import WeakBSD32a.TwistCentralValue
import WeakBSD32a.Gauss

/-!
# Mathlib's `L`-function of `E_p` is the twisted Hecke series

`LSeries_curve_eq`: for `E_p : y² = x³ - p²x`, Mathlib's `WeierstrassCurve.LSeries` is the
Dirichlet series `∑ (p/n) aₙ n⁻ˢ` of `WeakBSD32a.TwistCentralValue.twistCoeff`. The paper proof
is `docs/lseries-bridge.md`.

Both sides are Dirichlet series, so it is enough that the coefficients agree
(`LFunction_curve_apply`). Both coefficient functions are multiplicative, so it is enough to
compare them on prime powers `ℓᵏ`:

* `ℓ ∤ 2p` (good reduction): `LFunction (ℓᵏ) = heckeSeq aₗ ℓ k`, with `aₗ` the trace of
  Frobenius of `E_p` mod `ℓ`; by the twist `aₗ(E_p) = (p/ℓ) aₗ(E)` (`trace_twist`), Gauss
  `aₗ(E) = coeff ℓ` (`trace_eq_coeff`), and Hecke `coeff (ℓᵏ) = heckeSeq (coeff ℓ) ℓ k`;
* `ℓ = 2` or `ℓ = p` (additive reduction): both sides vanish for `k ≠ 0`.

## Remaining inputs (`sorry`)

* `LFunction_curve_isMultiplicative`, `LFunction_curve_prime_pow_good`,
  `LFunction_curve_prime_pow_bad`: the local factors (minimal models and reduction types at
  `ℓ`, the residue field of `ℚ_ℓ` is `𝔽_ℓ`).

Gauss (`trace_eq_coeff`) and Hecke (`coeff_mul`, `coeff_prime_pow`, `coeff_two_pow`) are proved
in `WeakBSD32a/Gauss.lean` and `WeakBSD32a/Hecke.lean` (`docs/hecke-gauss.md`).
-/

open WeakBSD32a.TwistCentralValue ArithmeticFunction

namespace WeakBSD32a.InfiniteFamily

/-- `E_p : y² = x³ - p²x`. -/
def curve (p : ℕ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -(p : ℚ) ^ 2, a₆ := 0 }

/-! ### The local power series `1/(1 - aT + qT²)` -/

/-- `1, a, a² - q, …`: the coefficients of `1/(1 - aT + qT²)`. -/
def heckeSeq (a q : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | k + 2 => a * heckeSeq a q (k + 1) - q * heckeSeq a q k

/-- Twisting `a` by a sign `u` twists the `k`-th coefficient by `uᵏ`. -/
theorem heckeSeq_mul {u : ℤ} (hu : u ^ 2 = 1) (a q : ℤ) (k : ℕ) :
    heckeSeq (u * a) q k = u ^ k * heckeSeq a q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [heckeSeq]
    | 1 => simp [heckeSeq]
    | k + 2 =>
      simp only [heckeSeq]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      linear_combination (q * u ^ k * heckeSeq a q k) * hu

/-! ### Point counts -/

/-- The trace of Frobenius of `y² = x³ - c x` over `𝔽_ℓ`: `ℓ` minus the number of affine
points (the projective count is that plus `1`, so this is `ℓ + 1 - #E(𝔽_ℓ)`). -/
def trace (ℓ : ℕ) [NeZero ℓ] (c : ZMod ℓ) : ℤ :=
  ℓ - (Finset.univ.filter fun q : ZMod ℓ × ZMod ℓ => q.2 ^ 2 = q.1 ^ 3 - c * q.1).card

/-- The number of `y` with `y² = a` is `1 + χ(a)`. -/
theorem card_sq_eq {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (a : ZMod ℓ) :
    ((Finset.univ.filter fun y : ZMod ℓ => y ^ 2 = a).card : ℤ) = 1 + quadraticChar (ZMod ℓ) a := by
  have := quadraticChar_card_sqrts (F := ZMod ℓ) (by rwa [ZMod.ringChar_zmod_n]) a
  simp only [Set.toFinset_ofPred] at this
  rw [this]
  ring

theorem trace_eq_neg_sum {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (c : ZMod ℓ) :
    trace ℓ c = -∑ x : ZMod ℓ, quadraticChar (ZMod ℓ) (x ^ 3 - c * x) := by
  have hcard : ((Finset.univ.filter fun q : ZMod ℓ × ZMod ℓ => q.2 ^ 2 = q.1 ^ 3 - c * q.1).card
      : ℤ) = ∑ x : ZMod ℓ, (1 + quadraticChar (ZMod ℓ) (x ^ 3 - c * x)) := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← card_sq_eq h2, Finset.card_filter]
    push_cast
    rfl
  rw [trace, hcard, Finset.sum_add_distrib]
  simp [ZMod.card]

/-- §4 Quadratic twist: `a_ℓ(y² = x³ - c²x) = χ(c) a_ℓ(y² = x³ - x)`, by `x ↦ c x`. -/
theorem trace_twist {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) {c : ZMod ℓ} (hc : c ≠ 0) :
    trace ℓ (c ^ 2) = quadraticChar (ZMod ℓ) c * trace ℓ 1 := by
  rw [trace_eq_neg_sum h2, trace_eq_neg_sum h2, mul_neg, Finset.mul_sum, neg_inj,
    ← Equiv.sum_comp (Equiv.mulLeft₀ c hc)]
  change ∑ x, quadraticChar (ZMod ℓ) ((c * x) ^ 3 - c ^ 2 * (c * x)) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (c * x) ^ 3 - c ^ 2 * (c * x) = c ^ 2 * c * (x ^ 3 - 1 * x) by ring, map_mul, map_mul,
    quadraticChar_sq_one' hc, one_mul]

/-! ### §3: local factors (`sorry`) -/

section Local

open WeierstrassCurve IsDedekindDomain NumberField

/-- The residue field of the completion of `ℤ` at `v` has `ℓ` elements. -/
theorem card_residue (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  open Rat.HeightOneSpectrum in
  have : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  have e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      IsLocalRing.ResidueField ℤ_[(primesEquiv v).1] :=
    IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [Nat.card_congr e.toEquiv, Nat.card_congr (PadicInt.residueField).toEquiv]
  simp

theorem localPolynomial_coeff_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localPolynomial R).coeff 0 = 1 := by
  unfold localPolynomial
  split_ifs <;> simp

theorem localEulerFactor_isMultiplicative {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : IsPrimePow (Nat.card (IsLocalRing.ResidueField R))) :
    (W.localEulerFactor R).IsMultiplicative := by
  apply isMultiplicative_ofPowerSeries_of_isPrimePow _ hq
  unfold localPowerSeries
  rw [PowerSeries.constantCoeff_invOfUnit]
  simp

theorem LFunction_isMultiplicative (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  refine isMultiplicative_eulerProduct _ fun v => localEulerFactor_isMultiplicative _ ?_
  rw [card_residue]
  exact (Nat.prime_iff.mp (Rat.HeightOneSpectrum.primesEquiv v).2).isPrimePow

end Local

theorem LFunction_curve_isMultiplicative (p : ℕ) : (curve p).LFunction.IsMultiplicative :=
  LFunction_isMultiplicative _

/-- Good reduction at `ℓ ∤ 2p`. -/
theorem LFunction_curve_prime_pow_good (p : ℕ) [Fact p.Prime] {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    (hp : ℓ ≠ p) (k : ℕ) :
    (curve p).LFunction (ℓ ^ k) = heckeSeq (trace ℓ ((p : ZMod ℓ) ^ 2)) ℓ k := by
  sorry

/-- Additive reduction at `2` and `p`. -/
theorem LFunction_curve_prime_pow_bad (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (hℓ : ℓ = 2 ∨ ℓ = p) {k : ℕ}
    (hk : k ≠ 0) : (curve p).LFunction (ℓ ^ k) = 0 := by
  sorry

/-! ### §5: Gauss and Hecke -/

theorem coeff_zero : coeff 0 = 0 := by decide

theorem coeff_one : coeff 1 = 1 := by decide +kernel

/-- Gauss: `a_ℓ(y² = x³ - x) = coeff ℓ`. -/
theorem trace_eq_coeff {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) : trace ℓ 1 = coeff ℓ := by
  simpa only [trace_eq_neg_sum h2, one_mul] using Gauss.neg_sum_eq_coeff h2

theorem coeff_mul {m n : ℕ} (h : m.Coprime n) : coeff (m * n) = coeff m * coeff n :=
  Hecke.coeff_mul h

theorem coeff_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (k : ℕ) :
    coeff (ℓ ^ k) = heckeSeq (coeff ℓ) ℓ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [heckeSeq, coeff_one]
    | 1 => simp [heckeSeq]
    | k + 2 =>
      rw [Hecke.coeff_prime_pow_add_two hℓ h2, heckeSeq, ih (k + 1) (by omega), ih k (by omega)]

theorem coeff_two_pow {k : ℕ} (hk : k ≠ 0) : coeff (2 ^ k) = 0 :=
  Hecke.coeff_two_pow hk

/-! ### Assembly -/

/-- `n ↦ (p/n) aₙ` as an arithmetic function. -/
def twistFn (p : ℕ) : ArithmeticFunction ℤ :=
  ⟨twistCoeff p, by simp [twistCoeff, coeff_zero]⟩

theorem twistFn_isMultiplicative (p : ℕ) : (twistFn p).IsMultiplicative := by
  refine ⟨by simp [twistFn, twistCoeff, coeff_one], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [twistFn, twistCoeff, coeff_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [twistFn, twistCoeff, coeff_zero]
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  simp only [twistFn, ArithmeticFunction.coe_mk, twistCoeff, jacobiSym.mul_right, coeff_mul hmn]
  ring

theorem LFunction_curve_eq (p : ℕ) [Fact p.Prime] : (curve p).LFunction = twistFn p := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ (LFunction_curve_isMultiplicative p) _
    (twistFn_isMultiplicative p)).2 fun ℓ k hℓ => ?_
  have := Fact.mk hℓ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(LFunction_curve_isMultiplicative p).map_one, (twistFn_isMultiplicative p).map_one]
  simp only [twistFn, ArithmeticFunction.coe_mk, twistCoeff, jacobiSym.pow_right]
  by_cases h2 : ℓ = 2
  · rw [LFunction_curve_prime_pow_bad p (Or.inl h2) hk.ne', h2, coeff_two_pow hk.ne', mul_zero]
  by_cases hpℓ : ℓ = p
  · subst hpℓ
    have : jacobiSym (ℓ : ℤ) ℓ = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_self]
      simpa using hℓ.one_lt.ne'
    rw [LFunction_curve_prime_pow_bad ℓ (Or.inr rfl) hk.ne', this, zero_pow hk.ne', zero_mul]
  -- good reduction
  have hpz : ((p : ℕ) : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hℓ Fact.out).1 hd)
  have hχ : jacobiSym (p : ℤ) ℓ = quadraticChar (ZMod ℓ) (p : ZMod ℓ) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    simp [legendreSym]
  rw [LFunction_curve_prime_pow_good p h2 hpℓ, trace_twist h2 hpz, trace_eq_coeff h2,
    ← hχ, heckeSeq_mul _ _ _ k, coeff_prime_pow hℓ h2]
  rw [hχ, quadraticChar_sq_one hpz]

/-- The coefficients of Mathlib's `L`-function of `E_p` are `(p/n) aₙ`. -/
theorem LFunction_curve_apply (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (curve p).LFunction n = twistCoeff p n := by
  rw [LFunction_curve_eq]
  rfl

theorem LSeries_curve_eq (p : ℕ) [Fact p.Prime] (s : ℂ) :
    (curve p).LSeries s = LSeries (fun n => (twistCoeff p n : ℂ)) s :=
  LSeries_congr (fun {n} _ => by simp [LFunction_curve_apply]) s

end WeakBSD32a.InfiniteFamily
