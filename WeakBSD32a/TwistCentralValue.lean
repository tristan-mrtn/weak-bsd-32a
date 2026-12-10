/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import WeakBSD32a.Basic
import WeakBSD32a.SquareLattice
import WeakBSD32a.TwistContinuation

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

/-- The squares of `(ℤ[i]/p)ˣ`, as pairs `(a, b)` for `a + bi`: `(a² + b²)^((p-1)/2) = 1`. -/
def squares (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun β => (β.1 ^ 2 + β.2 ^ 2) ^ ((p - 1) / 2) = 1

/-- `A p = ∑_{(β/p)₂ = 1} 1 / (℘(βϖ/p) - i)`. -/
noncomputable def A (p : ℕ) [NeZero p] : ℂ :=
  ∑ β ∈ squares p,
    1 / (℘[squareLattice] ((β.1.val + β.2.val * I) * varpi / p) - I)

/-! ### §1: the square lattice -/

/-! ### §2–3: the `L`-function -/

/-- `WeakBSD32a.TwistContinuation`: `2p (2π)ˢ Λ(s) / Γ(s)`, with `Λ` the Mellin transform of a
strong FE-pair of theta kernels. -/
theorem exists_continuation (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ L, IsLFunction p L :=
  TwistContinuation.exists_continuation p Fact.out hp

/-- The identity (K): `A = i (p(p+1)/4 + ε √p S)`. -/
theorem A_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ} (hL : IsLFunction p L) :
    A p = I * (p * (p + 1) / 4 + (-1) ^ ((p + 1) / 4) * Real.sqrt p * centralValue p L) := by
  sorry

/-! ### §4–5: integrality -/

/-- `A` is algebraic and `v(A²/2) ≥ 0` at every prime above `2` (§5ter: `v(A) = 1/2`), encoded
without valuations: an odd multiple of `A²/2` is an algebraic integer. -/
theorem exists_odd_mul_isIntegral_A_sq_div_two (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) :
    ∃ d : ℤ, Odd d ∧ IsIntegral ℤ ((d : ℂ) * (A p ^ 2 / 2)) := by
  sorry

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
