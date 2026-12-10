/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/

import WeakBSD32a.Basic
import WeakBSD32a.CotSeries
import WeakBSD32a.DivisionValues
import WeakBSD32a.TwistContinuation


/-!
# `L(E_p, 1)` through the cotangent series

`L(1) = 4πp ∫₀^∞ θ_p`, the integral `∫ t^{-3/2} e^{-B/t - At}`, the mixed integral of the odd and
even Hurwitz kernels, `L(1)` as a sum of values of `R`, and the character bookkeeping
(docs/twist-central-value.md §3bis.3, roadmap K10–K14). All statements are still to be proved.
`IsLFunction` lives in `TwistCentralValue.lean` (which imports this file), so the hypotheses on `L`
are spelled out.
-/

open Complex HurwitzZeta Set
open scoped Real

namespace WeakBSD32a.TwistCentralValue

/-- Roadmap K10: `L(1) = 4πp ∫₀^∞ θ_p`, for `L` entire and equal to the Dirichlet series of `E_p` on
`3/2 < re s`. -/
theorem L_one_eq_integral_theta (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ}
    (hL : Differentiable ℂ L)
    (hLs : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((jacobiSym p n * coeff n : ℤ) : ℂ)) s) :
    L 1 = 4 * π * p * ((∫ t in Ioi (0 : ℝ), TwistContinuation.theta p t : ℝ) : ℂ) := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  rw [TwistContinuation.eq_continuation p (Fact.out : p.Prime) hp hL hLs 1,
    congr_fun (TwistContinuation.isStrongFEPair hp0).Λ_eq 1, mellin]
  simp only [Complex.cpow_one, sub_self, Complex.cpow_zero, one_smul, Complex.Gamma_one, inv_one,
    mul_one]
  rw [show (∫ t in Ioi (0 : ℝ), (TwistContinuation.fePair hp0).f t) =
    ((∫ t in Ioi (0 : ℝ), TwistContinuation.theta p t : ℝ) : ℂ) from
    integral_ofReal]
  ring

section K11
open MeasureTheory

noncomputable def kernelH (a b x : ℝ) : ℝ := Real.exp (-(a ^ 2 * x ^ 2 + b ^ 2 / x ^ 2))

lemma kernelH_gauss_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => (a + b / x ^ 2) * kernelH a b x) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (a + b / x ^ 2) * kernelH a b x = Real.sqrt π * Real.exp (-2 * (a * b)) := by
  set f : ℝ → ℝ := fun x => a * x - b * x⁻¹ with hf
  set f' : ℝ → ℝ := fun x => a + b / x ^ 2 with hf'
  set g : ℝ → ℝ := fun u => Real.exp (-2 * (a * b)) * Real.exp (-u ^ 2) with hg
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Ioi 0) x := by
    intro x hx
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have := ((hasDerivAt_id x).const_mul a).sub ((hasDerivAt_inv hx0).const_mul b)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [hf']; field_simp; ring
  have hinj : InjOn f (Ioi 0) := by
    have : StrictMonoOn f (Ioi 0) := by
      intro x hx y hy hxy
      have hx' : 0 < x := hx
      simp only [hf]
      have hy' : 0 < y := hy
      have : b * y⁻¹ < b * x⁻¹ := mul_lt_mul_of_pos_left (inv_strictAnti₀ hx' hxy) hb
      nlinarith
    exact this.injOn
  have himg : f '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun u => ?_
    have hs : 0 < u ^ 2 + 4 * (a * b) := by positivity
    have hsq := Real.sq_sqrt hs.le
    have hpos : 0 < (u + Real.sqrt (u ^ 2 + 4 * (a * b))) := by
      have : |u| < Real.sqrt (u ^ 2 + 4 * (a * b)) := by
        apply Real.lt_sqrt_of_sq_lt; rw [sq_abs]; nlinarith [mul_pos ha hb]
      linarith [neg_abs_le u]
    refine ⟨(u + Real.sqrt (u ^ 2 + 4 * (a * b))) / (2 * a), div_pos hpos (mul_pos two_pos ha), ?_⟩
    simp only [hf]
    set S := Real.sqrt (u ^ 2 + 4 * (a * b))
    have hne : u + S ≠ 0 := hpos.ne'
    field_simp
    nlinarith [hsq]
  have key := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ))) hd hinj g
  have key2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    hd hinj g)
  rw [himg] at key key2
  have hgi : IntegrableOn g univ := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (-2 * (a * b)))
    exact integrableOn_univ.mpr (by simpa [hg] using this)
  have hfun : ∀ x ∈ Ioi (0 : ℝ), |f' x| • g (f x) = (a + b / x ^ 2) * kernelH a b x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    simp only [hf', hf, hg, kernelH, smul_eq_mul]
    rw [abs_of_pos (by positivity), ← Real.exp_add]
    congr 2
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · exact (key2.mp hgi).congr_fun hfun measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hfun] at key
    rw [← key]
    simp only [hg]
    rw [integral_const_mul, Measure.restrict_univ]
    have := integral_gaussian 1
    simp only [neg_mul, one_mul] at this ⊢
    rw [this, div_one, mul_comm]


lemma kernelH_continuousOn (a b : ℝ) : ContinuousOn (kernelH a b) (Ioi 0) := by
  have h2 : ContinuousOn (fun x : ℝ => b ^ 2 / x ^ 2) (Ioi 0) :=
    continuousOn_const.div (continuousOn_pow 2) (fun x hx => pow_ne_zero 2 (ne_of_gt hx))
  have h1 : ContinuousOn (fun x : ℝ => a ^ 2 * x ^ 2) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_pow 2)
  exact Real.continuous_exp.comp_continuousOn (h1.add h2).neg

lemma kernelH_pos (a b x : ℝ) : 0 < kernelH a b x := Real.exp_pos _

lemma kernelH_step2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => kernelH a b x / x ^ 2) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), kernelH a b x / x ^ 2 = Real.sqrt π * Real.exp (-2 * (a * b)) / (2 * b) := by
  obtain ⟨hi, hI⟩ := kernelH_gauss_step ha hb
  have hc := kernelH_continuousOn a b
  have hi1 : IntegrableOn (fun x : ℝ => a * kernelH a b x) (Ioi 0) := by
    refine hi.mono' ((continuousOn_const.mul hc).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : 0 < kernelH a b x := kernelH_pos a b x
    rw [Real.norm_of_nonneg (by positivity)]
    have : 0 ≤ b / x ^ 2 * kernelH a b x := by positivity
    nlinarith
  have hi2 : IntegrableOn (fun x : ℝ => b * (kernelH a b x / x ^ 2)) (Ioi 0) := by
    refine hi.mono' ((continuousOn_const.mul (hc.div (by fun_prop) fun x hx =>
      pow_ne_zero 2 (ne_of_gt hx))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (0 : ℝ) < x := hx
    have : 0 < kernelH a b x := kernelH_pos a b x
    rw [Real.norm_of_nonneg (by positivity)]
    have : b * (kernelH a b x / x ^ 2) = b / x ^ 2 * kernelH a b x := by ring
    rw [this]
    have : 0 ≤ a * kernelH a b x := by positivity
    nlinarith
  have hi3 : IntegrableOn (fun x : ℝ => kernelH a b x / x ^ 2) (Ioi 0) := by
    exact (hi2.const_mul b⁻¹).congr (ae_of_all _ fun x => by field_simp)
  -- symmetry
  set k : ℝ := b / a with hk
  have hkpos : 0 < k := div_pos hb ha
  have hsym : ∫ x in Ioi (0 : ℝ), kernelH a b x / x ^ 2 = k⁻¹ * ∫ x in Ioi (0 : ℝ), kernelH a b x := by
    have e1 := integral_comp_rpow_Ioi (fun y => kernelH a b (k * y)) (p := -1) (by norm_num)
    have e2 := integral_comp_mul_left_Ioi (kernelH a b) 0 hkpos
    rw [mul_zero, smul_eq_mul] at e2
    rw [e2] at e1
    rw [← e1]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : (0 : ℝ) < x := hx
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one]
    have : kernelH a b (k * x⁻¹) = kernelH a b x := by
      unfold kernelH
      congr 2
      simp only [hk]
      field_simp
      ring
    rw [this, show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx'.le]
    norm_num
    ring
  have hs : ∫ x in Ioi (0 : ℝ), (a + b / x ^ 2) * kernelH a b x =
      a * (∫ x in Ioi (0 : ℝ), kernelH a b x) + b * ∫ x in Ioi (0 : ℝ), kernelH a b x / x ^ 2 := by
    have e := integral_add hi1 hi2
    rw [integral_const_mul, integral_const_mul] at e
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_) e
    ring
  refine ⟨hi3, ?_⟩
  have hkb : b * k⁻¹ = a := by simp only [hk]; field_simp
  have hbW : b * ∫ x in Ioi (0 : ℝ), kernelH a b x / x ^ 2 = a * ∫ x in Ioi (0 : ℝ), kernelH a b x := by
    rw [hsym, ← mul_assoc, hkb]
  rw [hI, show -2 * (a * b) = -(2 * a * b) by ring] at hs
  field_simp
  linarith



theorem integral_rpow_neg_three_halves_exp_aux {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ) * Real.exp (-B / t - A * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-B / t - A * t) =
        Real.sqrt (π / B) * Real.exp (-2 * Real.sqrt (A * B)) := by
  set a := Real.sqrt A with ha
  set b := Real.sqrt B with hb
  have ha0 : 0 < a := Real.sqrt_pos.mpr hA
  have hb0 : 0 < b := Real.sqrt_pos.mpr hB
  have hA' : A = a ^ 2 := (Real.sq_sqrt hA.le).symm
  have hB' : B = b ^ 2 := (Real.sq_sqrt hB.le).symm
  obtain ⟨hi, hI⟩ := kernelH_step2 ha0 hb0
  set G : ℝ → ℝ := fun t => t ^ (-3 / 2 : ℝ) * Real.exp (-B / t - A * t) with hG
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x ^ (2 : ℝ)) (2 * x ^ (2 - 1 : ℝ))
      (Ioi 0) x := fun x hx =>
    (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x ^ (2 : ℝ)) (Ioi 0) :=
    (Real.rpow_left_injOn (by norm_num)).mono (by grind)
  have himg : (fun x : ℝ => x ^ (2 : ℝ)) '' Ioi 0 = Ioi 0 := by
    ext x; rw [mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩; exact Real.rpow_pos_of_pos hy _
    · exact fun hx => ⟨x ^ (1 / (2 : ℝ)), Real.rpow_pos_of_pos hx _, by
        rw [← Real.rpow_mul (le_of_lt hx)]; norm_num⟩
  have hfun : ∀ x ∈ Ioi (0 : ℝ), |2 * x ^ (2 - 1 : ℝ)| • G (x ^ (2 : ℝ)) =
      2 * (kernelH a b x / x ^ 2) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    simp only [hG, kernelH, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    have e1 : (x ^ (2 : ℝ)) ^ (-3 / 2 : ℝ) = (x ^ 3)⁻¹ := by
      rw [← Real.rpow_mul hx0.le]
      rw [show (2 : ℝ) * (-3 / 2) = -(3 : ℕ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    have e2 : x ^ (2 - 1 : ℝ) = x := by norm_num
    rw [e1, e2, Real.rpow_two, hA', hB']
    rw [show -b ^ 2 / x ^ 2 - a ^ 2 * x ^ 2 = -(a ^ 2 * x ^ 2 + b ^ 2 / x ^ 2) by ring]
    field_simp
  have key2 := integrableOn_image_iff_integrableOn_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    hd hinj G
  have key := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    hd hinj G
  rw [himg] at key key2
  have hi2 : IntegrableOn (fun x : ℝ => 2 * (kernelH a b x / x ^ 2)) (Ioi 0) := hi.const_mul 2
  refine ⟨key2.mpr (hi2.congr_fun (fun x hx => (hfun x hx).symm) measurableSet_Ioi), ?_⟩
  rw [key, setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul, hI]
  rw [Real.sqrt_div' _ hB.le, show A * B = (a * b) ^ 2 by rw [hA', hB']; ring,
    Real.sqrt_sq (by positivity)]
  field_simp
  rfl


end K11

/-- Roadmap K11: `∫₀^∞ t^{-3/2} e^{-B/t - At} dt = √(π/B) e^{-2√(AB)}` (`K_{1/2}`), with the
integrand integrable. -/
theorem integral_rpow_neg_three_halves_exp {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ) * Real.exp (-B / t - A * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-B / t - A * t) =
        Real.sqrt (π / B) * Real.exp (-2 * Real.sqrt (A * B)) := by
  exact integral_rpow_neg_three_halves_exp_aux hA hB

/-- Roadmap K12: the mixed integral of the odd and even kernels, for `b ∉ ℤ`:
`∫₀^∞ oddKernel a (Xt) evenKernel b (Yt) dt = (2/X) ∑_{(n,m) : ℕ × ℤ} sin(2π(n+1)a) e^{−2π(n+1)|m+b|ρ}`,
`ρ = √(Y/X)`; the integrand is integrable and the family is summable. -/
theorem integral_oddKernel_mul_evenKernel (a b : ℝ) (hb : ∀ m : ℤ, b ≠ m) {X Y : ℝ} (hX : 0 < X)
    (hY : 0 < Y) :
    MeasureTheory.IntegrableOn (fun t : ℝ => oddKernel (a : UnitAddCircle) (X * t) *
      evenKernel (b : UnitAddCircle) (Y * t)) (Ioi 0) ∧
    Summable (fun q : ℕ × ℤ => Real.sin (2 * π * ((q.1 : ℝ) + 1) * a) *
      Real.exp (-(2 * π * ((q.1 : ℝ) + 1) * |(q.2 : ℝ) + b| * Real.sqrt (Y / X)))) ∧
    ∫ t in Ioi (0 : ℝ), oddKernel (a : UnitAddCircle) (X * t) *
        evenKernel (b : UnitAddCircle) (Y * t) =
      2 / X * ∑' q : ℕ × ℤ, Real.sin (2 * π * ((q.1 : ℝ) + 1) * a) *
        Real.exp (-(2 * π * ((q.1 : ℝ) + 1) * |(q.2 : ℝ) + b| * Real.sqrt (Y / X))) := by
  sorry

/-- Roadmap K13: `L(1) = (1/(4p)) ∑_{i,j<p} wᵢⱼ (R(αᵢ, βⱼ/2) + R(αᵢ, (βⱼ+1)/2))`, with
`αᵢ = (4i+1)/(4p)`, `βⱼ = (2j+1)/(2p)`. -/
theorem L_one_eq_sum_R (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ}
    (hL : Differentiable ℂ L)
    (hLs : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((jacobiSym p n * coeff n : ℤ) : ℂ)) s) :
    L 1 = 1 / (4 * p) * ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
      (TwistContinuation.weight p i j : ℂ) *
        ((R ((4 * i + 1 : ℝ) / (4 * p)) ((2 * j + 1 : ℝ) / (2 * p) / 2) : ℝ) +
          (R ((4 * i + 1 : ℝ) / (4 * p)) (((2 * j + 1 : ℝ) / (2 * p) + 1) / 2) : ℝ)) := by
  sorry

/-- The quadratic character `ψ(β) = ((a² + b²) / p) ∈ {0, ±1}` of `β = (a, b)`, `a = β.1.val`,
`b = β.2.val`. -/
def psi (p : ℕ) [Fact p.Prime] (β : ZMod p × ZMod p) : ℤ :=
  legendreSym p ((β.1.val : ℤ) ^ 2 + (β.2.val : ℤ) ^ 2)

theorem psi_eq (p : ℕ) [Fact p.Prime] (β : ZMod p × ZMod p) :
    psi p β = legendreSym p ((β.1.val : ℤ) ^ 2 + (β.2.val : ℤ) ^ 2) := by
  unfold psi
  rfl

/-- Roadmap K14(a): the sum of K13 is `2ε ∑_β ψ(β) R(a/p − 1/4, b/p + 1/4)`, `ε = (−1)^((p+1)/4)`. -/
theorem sum_weight_R_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
      (TwistContinuation.weight p i j : ℝ) *
        (R ((4 * i + 1 : ℝ) / (4 * p)) ((2 * j + 1 : ℝ) / (2 * p) / 2) +
          R ((4 * i + 1 : ℝ) / (4 * p)) (((2 * j + 1 : ℝ) / (2 * p) + 1) / 2)) =
      2 * (-1) ^ ((p + 1) / 4) * ∑ β : ZMod p × ZMod p, (psi p β : ℝ) *
        R ((β.1.val : ℝ) / p - 1 / 4) ((β.2.val : ℝ) / p + 1 / 4) := by
  sorry

/-- Roadmap K14(b): `ψ β = 1 ↔ β ∈ squares p`. -/
theorem psi_eq_one_iff (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (β : ZMod p × ZMod p) :
    psi p β = 1 ↔ β ∈ squares p := by
  sorry

/-- Roadmap K14(b): `#squares p = (p² − 1)/2`. -/
theorem card_squares (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (squares p).card = (p ^ 2 - 1) / 2 := by
  sorry

/-- Roadmap K14(b): `∑_β ψ(β) = 0`. -/
theorem sum_psi (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ β : ZMod p × ZMod p, psi p β = 0 := by
  sorry

end WeakBSD32a.TwistCentralValue
