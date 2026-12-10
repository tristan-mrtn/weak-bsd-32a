/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib
public import WeakBSD32a.CotSeries
public import WeakBSD32a.SquareLattice
public import WeakBSD32a.DivisionValues
public import WeakBSD32a.DivisionRoot
public import WeakBSD32a.EllipticLiouville

public section

/-!
# `1 / (℘ - i)` through the cotangent series

`℘'(ϖ/(2+2i)) = 2(1-i)`, `1/(℘ - i) = c₁ (cotZ(z/ϖ - u₁) - cotZ(z/ϖ + u₁)) + C`, the constants, and
`conj A = -A` (docs/twist-central-value.md §3bis.3, roadmap K5–K8, K9 corollary). All statements
are still to be proved.
-/

open Complex
open scoped PeriodPair Real

namespace WeakBSD32a.TwistCentralValue

theorem diag_notMem {s : ℝ} (hs : ∀ m : ℤ, (m : ℝ) ≠ s) :
    ((s : ℂ) * ((1 - I) * varpi)) ∉ squareLattice.lattice := by
  intro h
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 h
  rw [squareLattice_ω₁, squareLattice_ω₂] at e
  have hre := congrArg Complex.re e
  simp at hre
  have hv := varpi_pos.ne'
  exact hs m (hre.resolve_right hv)

/-- Roadmap K5: the sign of `℘'(z₁)`, `z₁ = ϖ/(2+2i)`: `℘'(z₁) = 2(1 − i)`. -/
theorem derivWeierstrassP_varpi_div_two_add_two_I :
    ℘'[squareLattice] (varpi / (2 + 2 * I)) = 2 * (1 - I) := by
  set c : ℂ := (1 - I) * varpi with hc
  have hz1 : (varpi : ℂ) / (2 + 2 * I) = c * ((1 / 4 : ℝ) : ℂ) := by
    have : (2 + 2 * I : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    rw [div_eq_iff this, hc]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  have hzn : ∀ t : ℝ, 0 < t → t < 1 → (c * (t : ℂ)) ∉ squareLattice.lattice := by
    intro t h0 h1
    rw [mul_comm]
    refine diag_notMem fun m hm => ?_
    have h2 : (0 : ℝ) < m := by linarith
    have h3 : (m : ℝ) < 1 := by linarith
    have : (0 : ℤ) < m := by exact_mod_cast h2
    have : m < (1 : ℤ) := by exact_mod_cast h3
    omega
  have hz1n : (varpi : ℂ) / (2 + 2 * I) ∉ squareLattice.lattice := by
    rw [hz1]; exact hzn _ (by norm_num) (by norm_num)
  have hP1 := weierstrassP_div_two_add_two_I
  have hsq := derivWeierstrassP_sq_squareLattice hz1n
  rw [hP1] at hsq
  have hsq' : (℘'[squareLattice] (varpi / (2 + 2 * I))) ^ 2 = (2 * (1 - I)) ^ 2 := by
    rw [hsq]; ring_nf; simp only [I_sq, I_pow_three]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq' with h | h
  · exact h
  exfalso
  -- the real function `e s = -I ℘(c s)`
  have hconj : ∀ s : ℝ, starRingEnd ℂ (c * (s : ℂ)) = I * (c * (s : ℂ)) := by
    intro s
    simp only [hc, map_mul, map_sub, conj_ofReal, conj_I, map_one, conj_ofReal]
    ring_nf; simp only [I_sq]; ring
  have hereal : ∀ s : ℝ, (((-I * ℘[squareLattice] (c * (s : ℂ))).re : ℝ) : ℂ)
      = -I * ℘[squareLattice] (c * (s : ℂ)) := by
    intro s
    apply Complex.conj_eq_iff_re.1
    rw [map_mul, map_neg, conj_I, ← weierstrassP_conj, hconj, weierstrassP_I_mul]
    ring
  set hh : ℝ → ℝ := fun s => (-I * ℘[squareLattice] (c * (s : ℂ))).re with hhdef
  have hderiv : ∀ s : ℝ, (c * (s : ℂ)) ∉ squareLattice.lattice →
      HasDerivAt hh (-I * (℘'[squareLattice] (c * (s : ℂ)) * (c * 1))).re s := by
    intro s hs
    have hP : HasDerivAt ℘[squareLattice] (℘'[squareLattice] (c * (s : ℂ))) (c * (s : ℂ)) := by
      have := ((squareLattice.analyticOnNhd_weierstrassP _ hs).differentiableAt).hasDerivAt
      rwa [PeriodPair.deriv_weierstrassP] at this
    have h1 : HasDerivAt (fun w : ℂ => c * w) (c * 1) (s : ℂ) := (hasDerivAt_id _).const_mul c
    have h2 := (hP.comp (s : ℂ) (h1) :
      HasDerivAt (fun w : ℂ => ℘[squareLattice] (c * w)) _ (s : ℂ))
    exact (h2.const_mul (-I)).real_of_complex
  have h14 : hh (1 / 4) = 1 := by
    simp only [hhdef]; rw [← hz1, hP1]; simp
  have hc2 : c * ((1 / 2 : ℝ) : ℂ) = varpi / (1 + I) := by
    rw [eq_div_iff one_add_I_ne_zero, hc]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  have h12 : hh (1 / 2) = 0 := by
    simp only [hhdef]; rw [hc2, weierstrassP_varpi_div_one_add_I]; simp
  have hd : HasDerivAt hh (4 * varpi) (1 / 4) := by
    have := hderiv (1 / 4) (by rw [← hz1]; exact hz1n)
    have hv : (-I * (℘'[squareLattice] (c * ((1 / 4 : ℝ) : ℂ)) * (c * 1))).re = 4 * varpi := by
      rw [← hz1, h]
      have : (-I * (-(2 * (1 - I)) * (c * 1))) = ((4 * varpi : ℝ) : ℂ) := by
        rw [hc]; push_cast; ring_nf; simp only [I_sq, I_pow_three]; ring
      rw [this, Complex.ofReal_re]
    rwa [hv] at this
  have hpos : 0 < 4 * varpi := by have := varpi_pos; linarith
  have hev := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
  have hev2 : ∀ᶠ s in nhdsWithin (1 / 4 : ℝ) (Set.Ioi (1 / 4)), 0 < slope hh (1 / 4) s :=
    (nhdsWithin_mono _ (fun x hx => ne_of_gt hx) |> fun hm => hm hev)
  obtain ⟨s0, hs0, hs0'⟩ := (hev2.and (Ioo_mem_nhdsGT (by norm_num : (1 / 4 : ℝ) < 1 / 2))).exists
  have hs0a : (1 / 4 : ℝ) < s0 := hs0'.1
  have hs0b : s0 < 1 / 2 := hs0'.2
  have hhs0 : 1 < hh s0 := by
    rw [slope_def_field] at hs0
    have : 0 < hh s0 - hh (1 / 4) := by
      have := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < s0 - 1 / 4)).1 hs0
      exact this
    linarith
  have hcont : ContinuousOn hh (Set.Icc s0 (1 / 2)) := by
    intro s hs
    refine (hderiv s (hzn s (by linarith [hs.1]) (by linarith [hs.2]))).continuousAt.continuousWithinAt
  obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' (by linarith) hcont ⟨by rw [h12]; norm_num, hhs0.le⟩
  have ht1 : (1 / 4 : ℝ) < t := by linarith [ht.1]
  have ht2 : t < 1 / 2 := by
    rcases ht.2.lt_or_eq with h' | h'
    · exact h'
    · rw [h'] at htv; rw [h12] at htv; norm_num at htv
  have hPt : ℘[squareLattice] (c * (t : ℂ)) = I := by
    have h1 := hereal t
    have h2 : (-I * ℘[squareLattice] (c * (t : ℂ))) = 1 := by
      rw [← h1]; have : (-I * ℘[squareLattice] (c * (t : ℂ))).re = 1 := htv
      rw [this]; simp
    have : ℘[squareLattice] (c * (t : ℂ)) = I * (-I * ℘[squareLattice] (c * (t : ℂ))) := by
      rw [← mul_assoc, show I * -I = 1 by rw [mul_neg, I_mul_I]; simp, one_mul]
    rw [this, h2, mul_one]
  have hu := hzn t (by linarith) (by linarith)
  have huv1 : c * (t : ℂ) + c * ((1 / 4 : ℝ) : ℂ) ∉ squareLattice.lattice := by
    have := hzn (t + 1 / 4) (by linarith) (by linarith)
    convert this using 2; push_cast; ring
  have huv2 : c * (t : ℂ) - c * ((1 / 4 : ℝ) : ℂ) ∉ squareLattice.lattice := by
    have := hzn (t - 1 / 4) (by linarith) (by linarith)
    convert this using 2; push_cast; ring
  have h0 := derivWeierstrassP_eq_zero_of_eq hu (by rw [← hz1]; exact hz1n) huv1 huv2
    (by rw [hPt, ← hz1, hP1])
  rw [← hz1, h] at h0
  have : (2 * (1 - I) : ℂ) ≠ 0 := by
    intro h3
    have := congrArg Complex.re h3
    simp at this
  exact this (neg_eq_zero.1 h0)

/-- Roadmap K6: `1/(℘ z − i) = c₁ (cotZ(z/ϖ − u₁) − cotZ(z/ϖ + u₁)) + C` off `Λ ∪ (±z₁ + Λ)`,
with `c₁ = (1+i)/(4ϖ)`, `u₁ = 1/(2+2i)`, `z₁ = ϖ u₁`. -/
theorem exists_inv_weierstrassP_sub_I_eq :
    ∃ C : ℂ, ∀ z : ℂ, z ∉ squareLattice.lattice → z - varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      z + varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      1 / (℘[squareLattice] z - I) =
        (1 + I) / (4 * varpi) *
          (cotZ (z / varpi - 1 / (2 + 2 * I)) - cotZ (z / varpi + 1 / (2 + 2 * I))) + C := by
  sorry

/-- Roadmap K7: for any constant `C` as in K6, `Re (C / c₁) = ϖ` (`c₁ = (1+i)/(4ϖ)`). -/
theorem re_const_div_eq {C : ℂ}
    (hC : ∀ z : ℂ, z ∉ squareLattice.lattice → z - varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      z + varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      1 / (℘[squareLattice] z - I) =
        (1 + I) / (4 * varpi) *
          (cotZ (z / varpi - 1 / (2 + 2 * I)) - cotZ (z / varpi + 1 / (2 + 2 * I))) + C) :
    (C / ((1 + I) / (4 * varpi))).re = varpi := by
  sorry

/-- Roadmap K7: `R(1/4, −1/4) = ϖ/2`. -/
theorem R_quarter : R (1 / 4) (-1 / 4) = varpi / 2 := by
  sorry

/-- Roadmap K8: `A p` is purely imaginary, `conj (A p) = −A p`. -/
theorem conj_A (p : ℕ) [NeZero p] : starRingEnd ℂ (A p) = -A p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have key : ∀ c : ZMod p, ∃ k : ℤ, ((-c).val : ℂ) = -(c.val : ℂ) + k * p ∧ (k = 0 ∨ k = 1) := by
    intro c
    by_cases h : c = 0
    · exact ⟨0, by simp [h], Or.inl rfl⟩
    · refine ⟨1, ?_, Or.inr rfl⟩
      rw [ZMod.neg_val, ite_eq_right_iff.2 (fun h' => absurd h' h), Nat.cast_sub (ZMod.val_lt _).le]
      push_cast; ring
  have hx : ∀ β : ZMod p × ZMod p,
      x p (-β.2, -β.1) = -starRingEnd ℂ (x p β) := by
    intro β
    obtain ⟨k, hk, hk01⟩ := key β.2
    obtain ⟨l, hl, hl01⟩ := key β.1
    have hmem : ((k * varpi + l * (varpi * I) : ℂ)) ∈ squareLattice.lattice := by
      refine PeriodPair.mem_lattice.2 ⟨k, l, ?_⟩
      simp [squareLattice_ω₁, squareLattice_ω₂]
    have hz : ((((-β.2, -β.1) : ZMod p × ZMod p).1.val + ((-β.2, -β.1) : ZMod p × ZMod p).2.val * I)
          * varpi / p : ℂ)
        = -(I * (starRingEnd ℂ) ((β.1.val + β.2.val * I) * varpi / p))
          + ((k * varpi + l * (varpi * I) : ℂ) : ℂ) := by
      simp only [map_div₀, map_mul, map_add, conj_ofReal, conj_I, map_natCast]
      rw [hk, hl]
      field_simp
      ring_nf
      simp only [I_sq]
      ring
    rw [x_eq, hz, squareLattice.weierstrassP_add_coe _ ⟨_, hmem⟩]
    rw [PeriodPair.weierstrassP_neg, weierstrassP_I_mul, weierstrassP_conj, x_eq]
  have hσ : ∀ β ∈ squares p, ((-β.2, -β.1) : ZMod p × ZMod p) ∈ squares p := by
    intro β h
    exact neg_swap_mem_squares h
  rw [A_eq_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun β _ => ((-β.2, -β.1) : ZMod p × ZMod p)) hσ ?_ ?_ ?_
  · intro a _ b _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.2 h.1
  · intro b hb
    refine ⟨(-b.2, -b.1), hσ b hb, ?_⟩
    simp
  · intro β _
    rw [hx]
    simp only [map_div₀, map_one, map_sub, conj_I]
    rw [one_div, one_div, show (-starRingEnd ℂ (x p β) - I) = -(starRingEnd ℂ (x p β) - -I) by ring,
      inv_neg, neg_neg]

/-- Roadmap K9 (corollary): for `p ≡ 3 (mod 4)` prime,
`∑_{β ≠ 0} R(a/p − 1/4, b/p + 1/4) = (p+1)ϖ/2`, where `β = (a, b)` with `a = β.1.val`, `b = β.2.val`. -/
theorem sum_R_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ β ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase 0,
        R ((β.1.val : ℝ) / p - 1 / 4) ((β.2.val : ℝ) / p + 1 / 4) =
      (p + 1) * varpi / 2 := by
  sorry

end WeakBSD32a.TwistCentralValue
