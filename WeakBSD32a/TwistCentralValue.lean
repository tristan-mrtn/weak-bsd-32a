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

theorem exists_int_eq_centralValue_and_modEq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    {L : ℂ → ℂ} (hL : IsLFunction p L) :
    ∃ n : ℤ, centralValue p L = n ∧ n ≡ ((p + 1) / 4 : ℕ) [ZMOD 2] := by
  sorry

end WeakBSD32a.TwistCentralValue
