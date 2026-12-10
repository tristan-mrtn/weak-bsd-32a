/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import WeakBSD32a.Basic
import WeakBSD32a.SquareLattice
import WeakBSD32a.DivisionValues
import WeakBSD32a.TwoIntegral
import WeakBSD32a.DivisionPolyChange
import WeakBSD32a.DivisionRoot
import WeakBSD32a.TwistContinuation
import WeakBSD32a.CotSeries
import WeakBSD32a.DivisionValueSum
import WeakBSD32a.TwistValue

/-!
# Non-vanishing of the central value of the twists `E_p`

For a prime `p ≡ 3 (mod 4)`, let `E_p : y² = x³ - p²x`, the twist of `y² = x³ - x` by `ℚ(√p)`.
Then the central value `S = √p · L(E_p, 1) / ϖ` (`centralValue`) is non-zero when `p ≡ 3 (mod 8)`.
The paper proof is in `docs/twist-central-value.md` (§ numbers below refer to it).

## Modelling choices

* `L(E_p, s)` is the Dirichlet series with coefficients `(p/n) aₙ` (§2), and `L(E_p, 1)` is the
  value at `1` of *any* entire function that agrees with it on `3/2 < re s` (it is unique).
  `exists_continuation` says there is one.
* `℘` is the Weierstrass function of the lattice `ϖ ℤ[i]`, where `ϖ > 0` is normalised by
  `g₂ = 4` (§1, `WeakBSD32a.SquareLattice`); classically `ϖ = Γ(1/4)² / (2√(2π))`.

## Strategy

`A p = ∑_{(β/p)₂ = 1} 1 / (℘(βϖ/p) - i)`, over the squares `β` of `(ℤ[i]/p)ˣ`. Then
* (K) `A = i (p(p+1)/4 + ε √p S)`, with `ε = (-1)^((p+1)/4)` (§3);
* `A` is algebraic and `A² / 2` is integral at `2` (§5ter: `v(A) = 1/2`).

For `p ≡ 3 (mod 8)`, `S = 0` would give `A = i m` with `m = p(p+1)/4` odd, so `A²/2 = -m²/2` is a
rational number whose odd multiple `d m²/2` would be an algebraic integer, hence an integer: but
`d m²` is odd. So `S ≠ 0` (`centralValue_ne_zero`).
-/

open Complex
open scoped PeriodPair

namespace WeakBSD32a.TwistCentralValue

/-! ### The objects -/

/-- The `n`-th coefficient of `L(E_p, s)`: `(p/n) aₙ`. -/
def twistCoeff (p n : ℕ) : ℤ := jacobiSym p n * coeff n

/-- `L` is the `L`-function of `E_p`: entire, and equal to its Dirichlet series on `3/2 < re s`. -/
def IsLFunction (p : ℕ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (twistCoeff p n : ℂ)) s

/-- The central value `√p · L(E_p, 1) / ϖ`. -/
noncomputable def centralValue (p : ℕ) (L : ℂ → ℂ) : ℂ := Real.sqrt p * L 1 / varpi

/-! ### §1: the square lattice -/

/-! ### §2–3: the `L`-function -/

/-- `WeakBSD32a.TwistContinuation`: `2p (2π)ˢ Λ(s) / Γ(s)`, with `Λ` the Mellin transform of a
strong FE-pair of theta kernels. -/
theorem exists_continuation (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ L, IsLFunction p L :=
  TwistContinuation.exists_continuation p Fact.out hp

/-- Roadmap K15 (assembly, `docs/twist-central-value.md` §3bis.3): `A = i (p(p+1)/4 + ε √p S)`,
from K1–K14 (`exists_inv_weierstrassP_sub_I_eq`, `re_const_div_eq`, `conj_A`, `sum_R_ne_zero`,
`L_one_eq_sum_R`, `sum_weight_R_eq`, `psi_eq_one_iff`, `card_squares`, `sum_psi`). -/
theorem A_eq_assembly (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ}
    (hL : IsLFunction p L) :
    A p = I * (p * (p + 1) / 4 + (-1) ^ ((p + 1) / 4) * Real.sqrt p * centralValue p L) := by
  sorry

/-- The identity (K): `A = i (p(p+1)/4 + ε √p S)`. -/
theorem A_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ} (hL : IsLFunction p L) :
    A p = I * (p * (p + 1) / 4 + (-1) ^ ((p + 1) / 4) * Real.sqrt p * centralValue p L) :=
  A_eq_assembly p hp hL

/-! ### §4–5: integrality -/

/-- Roadmap T4: `x_β` is the `x`-coordinate of a point of order `p` of `y² = x³ - x`, so a root of
the `p`-division polynomial. Needs the addition formula for `℘`. -/
theorem isRoot_preΨ'_x (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {β : ZMod p × ZMod p}
    (hβ : β ∈ squares p) : ((W₁.map (Int.castRingHom ℂ)).preΨ' p).eval (x p β) = 0 :=
  isRoot_preΨ'_x_aux p hp hβ

/-- Roadmap T4 + T5 (§5ter): with `r = 1/s`, `v(x_β − r) ≥ 1` at every prime above `2`. Needs `x_β`
to be a root of the `p`-division polynomial and the change of variable `x = μX + r`. -/
theorem twoIntegral_x_sub_div_two (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {s : ℂ}
    (hs : s ^ 2 = 1 - 2 * I) {β : ZMod p × ZMod p} (hβ : β ∈ squares p) :
    TwoIntegral ((x p β - s⁻¹) / 2) :=
  twoIntegral_sub_div_two_of_isRoot p (by omega) hs (isRoot_preΨ'_x p hp hβ)

private lemma sq_add_one_eq {s : ℂ} (hs : s ^ 2 = 1 - 2 * I) (z : ℂ) :
    z ^ 2 + 1 = (s⁻¹ ^ 2 + 1) *
      (1 + (1 + I) * ((1 - 2 * I) * ((z - s⁻¹) / 2) * ((z - s⁻¹) / 2 + s⁻¹))) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have := congrArg Complex.re hs
    simp at this
  have hr : s⁻¹ ^ 2 * (1 - 2 * I) = 1 := by
    rw [inv_pow, hs]
    have : (1 - 2 * I) ≠ 0 := by
      rw [← hs]; exact pow_ne_zero 2 hs0
    field_simp
  have hI : I ^ 2 = -1 := I_sq
  generalize s⁻¹ = r at hr
  have hz : z = 2 * ((z - r) / 2) + r := by ring
  generalize (z - r) / 2 = Y at hz
  subst hz
  linear_combination (-Y * (Y + r) * (1 + I)) * hr + (2 * Y * (Y + r)) * hI

private lemma one_add_mul_ne_zero {T : ℂ} (hT : TwoIntegral T) : 1 + (1 + I) * T ≠ 0 := by
  intro h
  have h1I : (1 + I) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have : T = -(1 + I)⁻¹ := by
    field_simp
    linear_combination h
  apply not_twoIntegral_inv_one_add_I
  have h2 : (1 + I)⁻¹ = -T := by rw [this]; ring
  rw [h2]; exact hT.neg

private lemma A_eq_sum_inv_sq_add_one (p : ℕ) [Fact p.Prime]
    (hne : ∀ β ∈ squares p, x p β ^ 2 + 1 ≠ 0) :
    A p = ∑ β ∈ squares p, I / (x p β ^ 2 + 1) := by
  have h1 : ∑ β ∈ squares p, 1 / (x p β - I) = ∑ β ∈ squares p, 1 / (-x p β - I) := by
    refine Finset.sum_nbij' rot (fun β => rot (rot (rot β))) ?_ ?_ ?_ ?_ ?_
    · intro a ha; exact rot_mem_squares ha
    · intro a ha; exact rot_mem_squares (rot_mem_squares (rot_mem_squares ha))
    · intro a _; exact rot_four a
    · intro a _; exact rot_four a
    · intro a _; rw [x_rot]; simp
  have h2 : 2 * A p = ∑ β ∈ squares p, 2 * (I / (x p β ^ 2 + 1)) := by
    rw [A_eq_sum, two_mul]
    nth_rewrite 2 [h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have h0 := hne β hβ
    have ha : x p β - I ≠ 0 := by
      intro h; apply h0
      have : x p β = I := by linear_combination h
      rw [this]; simp
    have hb : -x p β - I ≠ 0 := by
      intro h; apply h0
      have : x p β = -I := by linear_combination -h
      rw [this]; simp
    field_simp
    ring_nf
    linear_combination (-2 * I) * I_sq
  rw [← Finset.mul_sum] at h2
  exact mul_left_cancel₀ two_ne_zero h2

private lemma I_div_mul_eq {κ w : ℂ} (hκ : κ ≠ 0) (hw : w ≠ 0) (h : κ * (1 + 3 * I) = 4 * I) :
    I / (κ * w) = (1 + 3 * I) / 4 * w⁻¹ := by
  rw [div_eq_iff (mul_ne_zero hκ hw)]
  field_simp
  linear_combination -h

/-- `A` is algebraic and `v(A²/2) ≥ 0` at every prime above `2` (§5ter: `v(A) = 1/2`), encoded
without valuations: an odd multiple of `A²/2` is an algebraic integer. -/
theorem exists_odd_mul_isIntegral_A_sq_div_two (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) :
    ∃ d : ℤ, Odd d ∧ IsIntegral ℤ ((d : ℂ) * (A p ^ 2 / 2)) := by
  have hp4 : p % 4 = 3 := by omega
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 2 * I) (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    rintro rfl
    have := congrArg Complex.re hs
    simp at this
  have hr : s⁻¹ ^ 2 * (1 - 2 * I) = 1 := by
    rw [inv_pow, hs]
    have : (1 - 2 * I) ≠ 0 := by
      rw [← hs]; exact pow_ne_zero 2 hs0
    field_simp
  have hI : I ^ 2 = -1 := I_sq
  have h12 : (1 - 2 * I) ≠ 0 := by
    intro h; rw [h, mul_zero] at hr; exact zero_ne_one hr
  have hκ : (s⁻¹ ^ 2 + 1) ≠ 0 := by
    intro h
    have : s⁻¹ ^ 2 = -1 := by linear_combination h
    rw [this] at hr
    have h2 : (2 : ℂ) = 0 := by linear_combination hI - ((I + 1) / 2) * hr
    norm_num at h2
  have hκI : (s⁻¹ ^ 2 + 1) * (1 + 3 * I) = 4 * I := by
    apply mul_right_cancel₀ h12
    linear_combination (1 + 3 * I) * hr + 2 * hI
  have h12T : TwoIntegral (1 - 2 * I) :=
    twoIntegral_one.sub ((twoIntegral_natCast 2).mul twoIntegral_I)
  have hrT : TwoIntegral s⁻¹ := twoIntegral_inv_of_sq_eq hs
  -- the quantities `T β` and `w β`
  set T : ZMod p × ZMod p → ℂ := fun β =>
    (1 - 2 * I) * ((x p β - s⁻¹) / 2) * ((x p β - s⁻¹) / 2 + s⁻¹) with hTdef
  have hT : ∀ β ∈ squares p, TwoIntegral (T β) := fun β hβ => by
    have hY := twoIntegral_x_sub_div_two p hp4 hs hβ
    exact (h12T.mul hY).mul (hY.add hrT)
  have hw : ∀ β ∈ squares p, 1 + (1 + I) * T β ≠ 0 := fun β hβ =>
    one_add_mul_ne_zero (hT β hβ)
  have hsq : ∀ β, x p β ^ 2 + 1 = (s⁻¹ ^ 2 + 1) * (1 + (1 + I) * T β) :=
    fun β => sq_add_one_eq hs (x p β)
  have hne : ∀ β ∈ squares p, x p β ^ 2 + 1 ≠ 0 := fun β hβ => by
    rw [hsq]; exact mul_ne_zero hκ (hw β hβ)
  have hAg := A_eq_sum_inv_sq_add_one p hne
  obtain ⟨D, hDS, hD⟩ := exists_sum_eq_four_mul p hp4 (squares p)
    (fun β hβ => rot_mem_squares hβ) (zero_notMem_squares p hp4)
    (fun β => I / (x p β ^ 2 + 1)) (fun β => by simp only [x_rot, neg_sq])
  have hgu : ∀ β ∈ squares p, I / (x p β ^ 2 + 1) =
      (1 + 3 * I) / 4 * (1 + (1 + I) * T β)⁻¹ := fun β hβ => by
    have := hw β hβ
    rw [hsq]
    exact I_div_mul_eq hκ this hκI
  have hsum : A p = (1 + 3 * I) *
      ∑ β ∈ D, (1 + (1 + I) * T β)⁻¹ := by
    rw [hAg, hD, Finset.sum_congr rfl fun β hβ => hgu β (hDS hβ), ← Finset.mul_sum]
    ring
  have hW : TwoIntegral (∑ β ∈ D, (1 + (1 + I) * T β)⁻¹) :=
    TwoIntegral.sum _ _ fun β hβ =>
      ((hT β (hDS hβ)).inv_one_add_one_add_I_mul (hw β (hDS hβ)))
  have key : A p ^ 2 / 2 = (-4 + 3 * I) * (∑ β ∈ D, (1 + (1 + I) * T β)⁻¹) ^ 2 := by
    rw [hsum]
    linear_combination (9 / 2 * (∑ β ∈ D, (1 + (1 + I) * T β)⁻¹) ^ 2) * hI
  have hfin : TwoIntegral (A p ^ 2 / 2) := by
    rw [key]
    have h3 : TwoIntegral (-4 + 3 * I) := by
      have := (twoIntegral_intCast (-4)).add ((twoIntegral_natCast 3).mul twoIntegral_I)
      simpa using this
    exact h3.mul (hW.pow 2)
  exact hfin

/-! ### Non-vanishing -/


/-- A rational `q` with `p q² ∈ ℤ`, `p` prime, is an integer (its denominator `d` has `d² ∣ p`). -/
theorem exists_int_of_mul_sq {p : ℕ} (hp : p.Prime) {q : ℚ} {z : ℤ} (h : (p : ℚ) * q ^ 2 = z) :
    ∃ n : ℤ, q = n := by
  refine ⟨q.num, ((Rat.den_eq_one_iff q).1 ?_).symm⟩
  have hd : (q.den : ℚ) ≠ 0 := by positivity
  have h1 : (p : ℤ) * q.num ^ 2 = z * q.den ^ 2 := by
    have : (p : ℚ) * q.num ^ 2 = z * q.den ^ 2 := by
      rw [← Rat.mul_den_eq_num, mul_pow, ← mul_assoc, h]
    exact_mod_cast this
  have h2 : q.den ^ 2 ∣ p * q.num.natAbs ^ 2 :=
    ⟨z.natAbs, by simpa [Int.natAbs_mul, Int.natAbs_pow, mul_comm] using congrArg Int.natAbs h1⟩
  have h3 : q.den ^ 2 ∣ p := (Nat.Coprime.pow 2 2 q.reduced.symm).dvd_of_dvd_mul_right h2
  rcases hp.eq_one_or_self_of_dvd _ ((dvd_pow_self _ two_ne_zero).trans h3) with h4 | h4
  · exact h4
  · rw [h4] at h3
    have := Nat.le_of_dvd hp.pos h3
    nlinarith [hp.two_le]


/-- The central value does not vanish for `p ≡ 3 (mod 8)`. -/
theorem centralValue_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) {L : ℂ → ℂ}
    (hL : IsLFunction p L) : centralValue p L ≠ 0 := by
  intro h0
  have hK := A_eq p (by omega) hL
  rw [h0, mul_zero, add_zero] at hK
  obtain ⟨d, hd, hdint⟩ := exists_odd_mul_isIntegral_A_sq_div_two p hp
  set k := (p + 1) / 4 with hk
  have hk4 : p + 1 = 4 * k := by omega
  have hkodd : k % 2 = 1 := by omega
  have hm : (p : ℂ) * (p + 1) / 4 = ((p * k : ℕ) : ℂ) := by
    have : (p : ℂ) + 1 = ((4 * k : ℕ) : ℂ) := by rw [← hk4]; push_cast; ring
    rw [this]; push_cast; ring
  rw [hm] at hK
  have hq : (d : ℂ) * (A p ^ 2 / 2) = ((-((d : ℚ) * ((p * k : ℕ) : ℚ) ^ 2) / 2 : ℚ) : ℂ) := by
    rw [hK]; push_cast; ring_nf; simp only [I_sq]; ring
  rw [hq] at hdint
  have hint' := (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 hdint
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  simp only [algebraMap_int_eq, eq_intCast] at hN
  have hZ : (d : ℤ) * ((p : ℤ) * k) ^ 2 = -2 * N := by
    have : (((d : ℤ) * ((p : ℤ) * k) ^ 2 : ℤ) : ℚ) = ((-2 * N : ℤ) : ℚ) := by
      push_cast at hN ⊢; linarith
    exact_mod_cast this
  have hpodd : Odd (p : ℤ) := by rw [Int.odd_iff]; omega
  have hkodd' : Odd (k : ℤ) := by rw [Int.odd_iff]; omega
  have hodd : Odd ((d : ℤ) * ((p : ℤ) * k) ^ 2) := hd.mul ((hpodd.mul hkodd').pow)
  rw [hZ] at hodd
  exact (Int.not_even_iff_odd.2 hodd) ⟨-N, by ring⟩

end WeakBSD32a.TwistCentralValue
