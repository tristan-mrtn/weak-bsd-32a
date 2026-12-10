/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import WeakBSD32a.Basic

/-!
# Integrality and parity of the central value of the twists `E_p`

For a prime `p ≡ 3 (mod 4)`, let `E_p : y² = x³ - p²x`, the twist of `y² = x³ - x` by `ℚ(√p)`.
Then the central value `S = √p · L(E_p, 1) / ϖ` (`centralValue`) is an integer, and
`S ≡ (p+1)/4 (mod 2)`.
The paper proof is in `docs/twist-central-value.md` (§ numbers below refer to it).

## Modelling choices

* `L(E_p, s)` is the Dirichlet series with coefficients `(p/n) aₙ` (§2), and `L(E_p, 1)` is the
  value at `1` of *any* entire function that agrees with it on `3/2 < re s` (it is unique).
  `exists_continuation` says there is one.
* `ϖ = Γ(1/4)² / (2√(2π))`, and `℘` is the Weierstrass function of the lattice `ϖ ℤ[i]` (§1).

## Strategy

`A p = ∑_{(β/p)₂ = 1} 1 / (℘(βϖ/p) - i)`, over the squares `β` of `(ℤ[i]/p)ˣ`. Then
* (K) `A = i (p(p+1)/4 + ε √p S)`, with `ε = (-1)^((p+1)/4)` (§3);
* `S ∈ ℚ` (§4.1–4.3);
* `A² / 2` is an algebraic integer (§4.4, §5).

The rest is algebra: with `m = p(p+1)/4`, (K) gives `A² - 2imA = m² - pS²`, so `(m² - pS²)/2`
is a rational algebraic integer, hence an integer. Thus `pS² ∈ ℤ`, so `S ∈ ℤ` (`p` squarefree,
`S ∈ ℚ`), and `pS² ≡ m² (mod 2)`, i.e. `S ≡ m ≡ (p+1)/4 (mod 2)`.
-/

open Complex
open scoped PeriodPair

namespace WeakBSD32a.TwistCentralValue

/-! ### The objects -/

/-- The lemniscate constant `ϖ = Γ(1/4)² / (2√(2π)) = 2.622…`. -/
noncomputable def varpi : ℝ := Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * Real.pi))

theorem varpi_pos : 0 < varpi := by
  unfold varpi
  have := Real.Gamma_pos_of_pos (s := 1 / 4) (by norm_num)
  have := Real.pi_pos
  positivity

/-- The square lattice `ϖ ℤ + ϖ i ℤ`. -/
noncomputable def squareLattice : PeriodPair where
  ω₁ := varpi
  ω₂ := varpi * I
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h0 := varpi_pos.ne'
    have hre := congrArg re h
    have him := congrArg im h
    simp at hre him
    exact ⟨hre.resolve_right h0, him.resolve_right h0⟩

/-- The `n`-th coefficient of `L(E_p, s)`: `(p/n) aₙ`. -/
def twistCoeff (p n : ℕ) : ℤ := jacobiSym p n * coeff n

/-- `L` is the `L`-function of `E_p`: entire, and equal to its Dirichlet series on `3/2 < re s`. -/
def IsLFunction (p : ℕ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (twistCoeff p n : ℂ)) s

/-- The central value `√p · L(E_p, 1) / ϖ`. -/
noncomputable def centralValue (p : ℕ) (L : ℂ → ℂ) : ℂ := Real.sqrt p * L 1 / varpi

/-- The squares of `(ℤ[i]/p)ˣ`, as pairs `(a, b)` for `a + bi`: `(a² + b²)^((p-1)/2) = 1`. -/
def squares (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun β => (β.1 ^ 2 + β.2 ^ 2) ^ ((p - 1) / 2) = 1

/-- `A p = ∑_{(β/p)₂ = 1} 1 / (℘(βϖ/p) - i)`. -/
noncomputable def A (p : ℕ) [NeZero p] : ℂ :=
  ∑ β ∈ squares p,
    1 / (℘[squareLattice] ((β.1.val + β.2.val * I) * varpi / p) - I)

/-! ### §1: the square lattice -/

theorem g₂_squareLattice : squareLattice.g₂ = 4 := by
  sorry

theorem g₃_squareLattice : squareLattice.g₃ = 0 := by
  sorry

theorem weierstrassP_half : ℘[squareLattice] (varpi / 2) = 1 := by
  sorry

theorem weierstrassP_div_two_add_two_I : ℘[squareLattice] (varpi / (2 + 2 * I)) = I := by
  sorry

/-! ### §2–3: the `L`-function -/

theorem exists_continuation (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ L, IsLFunction p L := by
  sorry

/-- The identity (K): `A = i (p(p+1)/4 + ε √p S)`. -/
theorem A_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ} (hL : IsLFunction p L) :
    A p = I * (p * (p + 1) / 4 + (-1) ^ ((p + 1) / 4) * Real.sqrt p * centralValue p L) := by
  sorry

/-! ### §4–5: rationality and integrality -/

theorem centralValue_rat (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ}
    (hL : IsLFunction p L) :
    ∃ q : ℚ, centralValue p L = q := by
  sorry

theorem isIntegral_A_sq_div_two (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    IsIntegral ℤ (A p ^ 2 / 2) := by
  sorry

/-! ### Integrality and parity -/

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

theorem exists_int_eq_centralValue_and_modEq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    {L : ℂ → ℂ} (hL : IsLFunction p L) :
    ∃ n : ℤ, centralValue p L = n ∧ n ≡ ((p + 1) / 4 : ℕ) [ZMOD 2] := by
  have hpp : p.Prime := Fact.out
  obtain ⟨q, hq⟩ := centralValue_rat p hp hL
  have hK := A_eq p hp hL
  set k := (p + 1) / 4 with hk
  have hk4 : p + 1 = 4 * k := by omega
  -- `m = p(p+1)/4 = pk`
  have hm : (p : ℂ) * (p + 1) / 4 = ((p * k : ℕ) : ℂ) := by
    have : (p : ℂ) + 1 = ((4 * k : ℕ) : ℂ) := by rw [← hk4]; push_cast; ring
    rw [this]; push_cast; ring
  rw [hm, hq] at hK
  have hε : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hsq : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = p := by
    rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  -- (K) gives `A²/2 - i m A = (m² - p q²)/2`
  have key : A p ^ 2 / 2 - I * ((p * k : ℕ) : ℂ) * A p =
      (((((p * k : ℕ) : ℚ) ^ 2 - p * q ^ 2) / 2 : ℚ) : ℂ) := by
    rw [hK]
    push_cast
    linear_combination
      (((p * k : ℂ) + (-1) ^ k * (Real.sqrt p : ℂ) * q) ^ 2 / 2 -
          (p * k : ℂ) * ((p * k : ℂ) + (-1) ^ k * (Real.sqrt p : ℂ) * q)) * I_sq -
        ((q : ℂ) ^ 2 / 2 * ((-1) ^ k) ^ 2) * hsq - ((q : ℂ) ^ 2 / 2 * p) * hε
  -- the left side is an algebraic integer
  have hA2 := isIntegral_A_sq_div_two p hp
  have two_int : IsIntegral ℤ (2 : ℂ) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 2)
  have m_int : IsIntegral ℤ ((p * k : ℕ) : ℂ) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := ((p * k : ℕ) : ℤ))
  have hA : IsIntegral ℤ (A p) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have : A p ^ 2 = 2 * (A p ^ 2 / 2) := by ring
    rw [this]
    exact two_int.mul hA2
  have hint : IsIntegral ℤ ((((((p * k : ℕ) : ℚ) ^ 2 - p * q ^ 2) / 2 : ℚ) : ℂ)) := by
    rw [← key]
    exact hA2.sub (((isIntegral_I ℤ).mul m_int).mul hA)
  -- so `(m² - p q²)/2` is an integer `N`
  have hint' : IsIntegral ℤ ((((p * k : ℕ) : ℚ) ^ 2 - p * q ^ 2) / 2) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 hint
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  simp only [algebraMap_int_eq, eq_intCast] at hN
  -- `p q² ∈ ℤ`, so `q ∈ ℤ`
  obtain ⟨n, rfl⟩ := exists_int_of_mul_sq hpp (q := q) (z := ((p * k : ℕ) : ℤ) ^ 2 - 2 * N) (by
    push_cast at hN ⊢; linarith)
  refine ⟨n, hq, ?_⟩
  -- parity: `m² - p n² = 2N` with `m = pk`, `p` odd
  have hZ : ((p : ℤ) * k) ^ 2 - p * n ^ 2 = 2 * N := by
    have : ((((p : ℤ) * k) ^ 2 - p * n ^ 2 : ℤ) : ℚ) = ((2 * N : ℤ) : ℚ) := by
      push_cast; push_cast at hN; linarith
    exact_mod_cast this
  have hev : Even (((p : ℤ) * k) ^ 2 - p * n ^ 2) := ⟨N, by omega⟩
  have hpodd : ¬ Even (p : ℤ) := by
    rw [Int.not_even_iff_odd, Int.odd_iff]; omega
  simp only [Int.even_sub, Int.even_pow, Int.even_mul, hpodd, false_or, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, and_true] at hev
  rw [Int.even_iff, Int.even_iff] at hev
  unfold Int.ModEq
  omega

end WeakBSD32a.TwistCentralValue
