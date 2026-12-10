/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib

public section

/-!
# Numbers of `ℂ` that are integral at the primes above `2`

Numbers of `ℂ` that are integral at the primes above `2` (docs/twist-central-value.md §5ter,
roadmap T1–T3).
-/

open Complex

namespace WeakBSD32a

/-- `z` is integral at every prime above `2`: an odd multiple of `z` is an algebraic integer. -/
def TwoIntegral (z : ℂ) : Prop := ∃ d : ℤ, Odd d ∧ IsIntegral ℤ ((d : ℂ) * z)

theorem TwoIntegral.of_isIntegral {z : ℂ} (h : IsIntegral ℤ z) : TwoIntegral z :=
  ⟨1, odd_one, by simpa using h⟩

theorem TwoIntegral.add {z w : ℂ} (hz : TwoIntegral z) (hw : TwoIntegral w) :
    TwoIntegral (z + w) := by
  obtain ⟨d₁, h₁, i₁⟩ := hz
  obtain ⟨d₂, h₂, i₂⟩ := hw
  refine ⟨d₁ * d₂, h₁.mul h₂, ?_⟩
  have : ((d₁ * d₂ : ℤ) : ℂ) * (z + w) = (d₂ : ℂ) * ((d₁ : ℂ) * z) + (d₁ : ℂ) * ((d₂ : ℂ) * w) := by
    push_cast; ring
  rw [this]
  exact (isIntegral_algebraMap.mul i₁).add (isIntegral_algebraMap.mul i₂)

theorem TwoIntegral.mul {z w : ℂ} (hz : TwoIntegral z) (hw : TwoIntegral w) :
    TwoIntegral (z * w) := by
  obtain ⟨d₁, h₁, i₁⟩ := hz
  obtain ⟨d₂, h₂, i₂⟩ := hw
  refine ⟨d₁ * d₂, h₁.mul h₂, ?_⟩
  have : ((d₁ * d₂ : ℤ) : ℂ) * (z * w) = ((d₁ : ℂ) * z) * ((d₂ : ℂ) * w) := by
    push_cast; ring
  rw [this]
  exact i₁.mul i₂

theorem TwoIntegral.neg {z : ℂ} (hz : TwoIntegral z) : TwoIntegral (-z) := by
  obtain ⟨d, h, i⟩ := hz
  exact ⟨d, h, by simpa [mul_neg] using i.neg⟩

theorem TwoIntegral.sub {z w : ℂ} (hz : TwoIntegral z) (hw : TwoIntegral w) :
    TwoIntegral (z - w) := by
  rw [sub_eq_add_neg]; exact hz.add hw.neg

theorem twoIntegral_intCast (n : ℤ) : TwoIntegral (n : ℂ) :=
  TwoIntegral.of_isIntegral isIntegral_algebraMap

theorem twoIntegral_natCast (n : ℕ) : TwoIntegral (n : ℂ) := by
  simpa using twoIntegral_intCast (n : ℤ)

theorem twoIntegral_one : TwoIntegral (1 : ℂ) := by simpa using twoIntegral_intCast 1

theorem twoIntegral_zero : TwoIntegral (0 : ℂ) := by simpa using twoIntegral_intCast 0

theorem twoIntegral_I : TwoIntegral I := TwoIntegral.of_isIntegral (isIntegral_I ℤ)

theorem TwoIntegral.pow {z : ℂ} (h : TwoIntegral z) (n : ℕ) : TwoIntegral (z ^ n) := by
  induction n with
  | zero => simpa using twoIntegral_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem TwoIntegral.sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, TwoIntegral (f i)) : TwoIntegral (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using twoIntegral_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem twoIntegral_inv_odd {d : ℤ} (hd : Odd d) : TwoIntegral ((d : ℂ)⁻¹) := by
  refine ⟨d, hd, ?_⟩
  have h0 : (d : ℂ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by rintro rfl; simp at hd)
  rw [mul_inv_cancel₀ h0]; exact isIntegral_one

theorem TwoIntegral.div_odd {z : ℂ} {d : ℤ} (h : TwoIntegral z) (hd : Odd d) :
    TwoIntegral (z / d) := by
  rw [div_eq_mul_inv]; exact h.mul (twoIntegral_inv_odd hd)

theorem TwoIntegral.not_of_mul_two {z : ℂ} {n : ℤ} (hn : Odd n) (h : TwoIntegral z) :
    z * 2 ≠ n := by
  intro hz
  obtain ⟨d, hd, hdint⟩ := h
  have hq : (d : ℂ) * z = (((d * n : ℤ) : ℚ) / 2 : ℚ) := by
    have : z = (n : ℂ) / 2 := by rw [← hz]; ring
    rw [this]; push_cast; ring
  rw [hq] at hdint
  have hint' := (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 hdint
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  simp only [algebraMap_int_eq, eq_intCast] at hN
  have hZ : d * n = 2 * N := by
    have : (((d * n : ℤ)) : ℚ) = ((2 * N : ℤ) : ℚ) := by
      push_cast at hN ⊢; linarith
    exact_mod_cast this
  have hodd : Odd (d * n) := hd.mul hn
  rw [hZ] at hodd
  exact (Int.not_even_iff_odd.2 hodd) ⟨N, by ring⟩

theorem not_twoIntegral_inv_two : ¬ TwoIntegral ((2 : ℂ)⁻¹) := by
  intro h
  refine h.not_of_mul_two (n := 1) odd_one ?_
  norm_num

section T3

variable {s : ℂ}

theorem isIntegral_one_sub_two_I : IsIntegral ℤ (1 - 2 * I) := by
  have h2 : IsIntegral ℤ ((2 : ℤ) : ℂ) := isIntegral_algebraMap
  exact isIntegral_one.sub (by simpa using h2.mul (isIntegral_I ℤ))

theorem isIntegral_of_sq_eq (hs : s ^ 2 = 1 - 2 * I) : IsIntegral ℤ s := by
  refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
  rw [hs]
  exact isIntegral_one_sub_two_I

theorem twoIntegral_of_sq_eq (hs : s ^ 2 = 1 - 2 * I) : TwoIntegral s :=
  TwoIntegral.of_isIntegral (isIntegral_of_sq_eq hs)

theorem twoIntegral_inv_of_sq_eq (hs : s ^ 2 = 1 - 2 * I) : TwoIntegral s⁻¹ := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have := congrArg Complex.re hs
    simp at this
  refine ⟨5, by decide, ?_⟩
  have h5 : ((5 : ℤ) : ℂ) * s⁻¹ = s * (1 + 2 * I) := by
    have : ((5 : ℤ) : ℂ) = s ^ 2 * (1 + 2 * I) := by
      rw [hs]; push_cast; ring_nf; simp only [I_sq]; ring
    rw [this]; field_simp
  rw [h5]
  have h1 : IsIntegral ℤ (1 + 2 * I) := by
    have h2 : IsIntegral ℤ ((2 : ℤ) : ℂ) := isIntegral_algebraMap
    exact isIntegral_one.add (by simpa using h2.mul (isIntegral_I ℤ))
  exact (isIntegral_of_sq_eq hs).mul h1

end T3

theorem not_twoIntegral_inv_one_add_I : ¬ TwoIntegral (1 + I)⁻¹ := by
  intro h
  have h1 : (1 + I) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have heq : (2 : ℂ)⁻¹ = I * ((1 + I)⁻¹) ^ 2 := by
    have : (1 + I) ^ 2 = 2 * I := by ring_nf; simp only [I_sq]; ring
    rw [inv_pow, this]
    have : I ≠ 0 := I_ne_zero
    field_simp
  exact not_twoIntegral_inv_two (heq ▸ twoIntegral_I.mul (h.pow 2))

end WeakBSD32a
