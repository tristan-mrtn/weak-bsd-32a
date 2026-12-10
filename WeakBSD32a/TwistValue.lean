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

section K12
open MeasureTheory

lemma exists_dist_int_pos (b : ℝ) (hb : ∀ m : ℤ, b ≠ m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℤ, δ ≤ |(m : ℝ) + b| := by
  set f : ℝ := Int.fract b with hf
  have hf0 : 0 < f := by
    rcases (Int.fract_nonneg b).lt_or_eq with h | h
    · linarith
    · exfalso
      apply hb ⌊b⌋
      linarith [Int.floor_add_fract b]
  have hf1 : f < 1 := Int.fract_lt_one b
  refine ⟨min f (1 - f), lt_min hf0 (by linarith), fun m => ?_⟩
  have hb' : b = (⌊b⌋ : ℝ) + f := by linarith [Int.floor_add_fract b]
  set j : ℤ := m + ⌊b⌋ with hj
  have : (m : ℝ) + b = (j : ℝ) + f := by rw [hj]; push_cast; linarith
  rw [this]
  rcases lt_trichotomy j 0 with h | h | h
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    rw [abs_of_neg (by linarith)]
    exact (min_le_right _ _).trans (by linarith)
  · rw [h]; simp [abs_of_pos hf0]
  · have : (1 : ℝ) ≤ j := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    exact (min_le_left _ _).trans (by linarith)

lemma summable_exp_prod_K12 (b : ℝ) (hb : ∀ m : ℤ, b ≠ m) {c : ℝ} (hc : 0 < c) :
    Summable (fun q : ℕ × ℤ => Real.exp (-(c * ((q.1 : ℝ) + 1) * |(q.2 : ℝ) + b|))) := by
  obtain ⟨δ, hδ, hδm⟩ := exists_dist_int_pos b hb
  have h1 : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (-(c * δ)))) :=
    Real.summable_exp_nat_mul_iff.mpr (by nlinarith)
  have hv : Summable (fun m : ℤ => Real.exp (-c * |(m : ℝ)|)) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
    · simpa [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
  have h2 : Summable (fun m : ℤ => Real.exp (-c * |(m : ℝ) + b|)) := by
    refine (hv.mul_left (Real.exp (c * |b|))).of_nonneg_of_le (fun _ => by positivity) fun m => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : |(m : ℝ)| ≤ |(m : ℝ) + b| + |b| := by
      calc |(m : ℝ)| = |((m : ℝ) + b) - b| := by ring_nf
        _ ≤ _ := abs_sub _ _
    nlinarith
  refine (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)).of_nonneg_of_le
    (fun _ => by positivity) fun q => ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ q.1 := Nat.cast_nonneg _
  have := hδm q.2
  have h3 : (q.1 : ℝ) * δ ≤ (q.1 : ℝ) * |(q.2 : ℝ) + b| := mul_le_mul_of_nonneg_left this hn
  nlinarith

lemma integrable_of_hasSum_summable_integral_norm {ι : Type*} [Countable ι] {μ : Measure ℝ}
    {F : ι → ℝ → ℝ} {g : ℝ → ℝ} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i => ∫ t, ‖F i t‖ ∂μ) (hg : AEStronglyMeasurable g μ)
    (hlim : ∀ᵐ t ∂μ, HasSum (fun i => F i t) (g t)) : Integrable g μ := by
  refine ⟨hg, ?_⟩
  have hle : ∫⁻ t, ‖g t‖ₑ ∂μ ≤ ∫⁻ t, ∑' i, ‖F i t‖ₑ ∂μ := by
    refine lintegral_mono_ae (hlim.mono fun t ht => ?_)
    rw [← ht.tsum_eq]
    exact eNorm_tsum_le_tsum_eNorm
  have hsum : ∫⁻ t, ∑' i, ‖F i t‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (hF_int i).1.eNorm)]
    have (i : ι) : ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)).symm
    rw [funext this, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i => integral_nonneg fun a => norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hsum)

/-- The `(n, m)` term of the double series expansion of the integrand in K12. -/
noncomputable def termK12 (a b X Y : ℝ) (q : ℕ × ℤ) (t : ℝ) : ℝ :=
  (2 * ((q.1 : ℝ) + 1) * Real.sin (2 * π * ((q.1 : ℝ) + 1) * a) * X ^ (-3 / 2 : ℝ)) *
    (t ^ (-3 / 2 : ℝ) * Real.exp (-(π * ((q.1 : ℝ) + 1) ^ 2 / X) / t -
      (π * ((q.2 : ℝ) + b) ^ 2 * Y) * t))

lemma integral_termK12_aux {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) {N s : ℝ} (hN : 0 < N)
    (hs : s ≠ 0) (σ : ℝ) :
    IntegrableOn (fun t : ℝ => (2 * N * σ * X ^ (-3 / 2 : ℝ)) *
      (t ^ (-3 / 2 : ℝ) * Real.exp (-(π * N ^ 2 / X) / t - (π * s ^ 2 * Y) * t))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (2 * N * σ * X ^ (-3 / 2 : ℝ)) *
      (t ^ (-3 / 2 : ℝ) * Real.exp (-(π * N ^ 2 / X) / t - (π * s ^ 2 * Y) * t)) =
      2 / X * σ * Real.exp (-(2 * π * N * |s| * Real.sqrt (Y / X))) := by
  have hA : 0 < π * s ^ 2 * Y := by positivity
  have hB : 0 < π * N ^ 2 / X := by positivity
  obtain ⟨h1, h2⟩ := integral_rpow_neg_three_halves_exp hA hB
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2]
  have e1 : Real.sqrt (π / (π * N ^ 2 / X)) = Real.sqrt X / N := by
    have : π / (π * N ^ 2 / X) = (Real.sqrt X / N) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hX.le]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  have e2 : Real.sqrt (π * s ^ 2 * Y * (π * N ^ 2 / X)) = π * N * |s| * Real.sqrt (Y / X) := by
    have : π * s ^ 2 * Y * (π * N ^ 2 / X) = (π * N * |s|) ^ 2 * (Y / X) := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have e3 : X ^ (-3 / 2 : ℝ) * Real.sqrt X = 1 / X := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX]
    norm_num
    rw [Real.rpow_neg_one]
  rw [e1, e2]
  have : -2 * (π * N * |s| * Real.sqrt (Y / X)) = -(2 * π * N * |s| * Real.sqrt (Y / X)) := by ring
  rw [this]
  calc 2 * N * σ * X ^ (-3 / 2 : ℝ) * (Real.sqrt X / N * Real.exp (-(2 * π * N * |s| * Real.sqrt (Y / X))))
      = 2 * σ * (X ^ (-3 / 2 : ℝ) * Real.sqrt X) * Real.exp (-(2 * π * N * |s| * Real.sqrt (Y / X))) := by
        field_simp
    _ = _ := by rw [e3]; ring

lemma hasSum_termK12 (a b : ℝ) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) {t : ℝ} (ht : 0 < t) :
    HasSum (fun q : ℕ × ℤ => termK12 a b X Y q t)
      (oddKernel (a : UnitAddCircle) (X * t) * evenKernel (b : UnitAddCircle) (Y * t)) := by
  have hXt : 0 < X * t := mul_pos hX ht
  set s : ℝ := 1 / (X * t) with hs
  have hs0 : 0 < s := by positivity
  set u : ℕ → ℝ := fun n => 2 * (n : ℝ) * Real.sin (2 * π * a * n) * Real.exp (-π * n ^ 2 * s)
    with hu
  have hS := hasSum_nat_sinKernel a hs0
  have hu0 : u 0 = 0 := by simp [hu]
  have hS1 : HasSum (fun n : ℕ => u (n + 1)) (sinKernel (a : UnitAddCircle) s) := by
    rw [hasSum_nat_add_iff (f := u) 1]
    simp only [Finset.sum_range_one, hu0, add_zero]
    exact hS
  have hnorm : Summable (fun n : ℕ => ‖u n‖) := by
    have hr : 0 < π * s := by positivity
    refine ((Real.summable_pow_mul_exp_neg_nat_mul 1 hr).mul_left 2).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_
    simp only [hu, norm_mul, Real.norm_eq_abs, Real.abs_exp, pow_one]
    have h1 : |Real.sin (2 * π * a * n)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : Real.exp (-π * n ^ 2 * s) ≤ Real.exp (-(π * s) * n) := by
      apply Real.exp_le_exp.mpr
      have : (n : ℝ) ≤ n ^ 2 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          nlinarith
      nlinarith [Real.pi_pos]
    rw [abs_two, Nat.abs_cast]
    have : 0 ≤ 2 * (n : ℝ) := by positivity
    calc 2 * (n : ℝ) * |Real.sin (2 * π * a * n)| * Real.exp (-π * n ^ 2 * s)
        ≤ 2 * (n : ℝ) * 1 * Real.exp (-(π * s) * n) := by gcongr
      _ = 2 * (n * Real.exp (-(π * s) * n)) := by ring
  have hnorm1 : Summable (fun n : ℕ => ‖u (n + 1)‖) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖u n‖) 1).mpr hnorm
  have hE := hasSum_int_evenKernel b (mul_pos hY ht)
  have hEnorm : Summable (fun m : ℤ => ‖Real.exp (-π * ((m : ℝ) + b) ^ 2 * (Y * t))‖) := by
    exact hE.summable.congr fun m => (Real.norm_of_nonneg (Real.exp_nonneg _)).symm
  have hsm : Summable (fun x : ℕ × ℤ => u (x.1 + 1) *
      Real.exp (-π * ((x.2 : ℝ) + b) ^ 2 * (Y * t))) :=
    summable_mul_of_summable_norm (f := fun n : ℕ => u (n + 1))
      (g := fun m : ℤ => Real.exp (-π * ((m : ℝ) + b) ^ 2 * (Y * t))) hnorm1 hEnorm
  have hprod := HasSum.mul hS1 hE hsm
  have hfin := hprod.mul_left (1 / (X * t) ^ (3 / 2 : ℝ))
  rw [oddKernel_functional_equation, mul_assoc]
  refine hfin.congr_fun ?_
  rintro ⟨n, m⟩
  simp only [termK12, hu]
  have hr : (X * t) ^ (3 / 2 : ℝ) = X ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) :=
    Real.mul_rpow hX.le ht.le
  have hX' : X ^ (-3 / 2 : ℝ) = (X ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hX.le]
  have ht' : t ^ (-3 / 2 : ℝ) = (t ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg ht.le]
  have hXp : 0 < X ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  have htp : 0 < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  have hexp : Real.exp (-(π * ((n : ℝ) + 1) ^ 2 / X) / t - (π * ((m : ℝ) + b) ^ 2 * Y) * t) =
      Real.exp (-π * ((n : ℝ) + 1) ^ 2 * s) * Real.exp (-π * ((m : ℝ) + b) ^ 2 * (Y * t)) := by
    rw [← Real.exp_add, hs]
    congr 1
    field_simp
    ring
  have hsin : 2 * π * a * ((n : ℝ) + 1) = 2 * π * ((n : ℝ) + 1) * a := by ring
  push_cast
  rw [hexp, hr, hX', ht', hsin]
  field_simp

end K12

open MeasureTheory in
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
  have hρ : 0 < Real.sqrt (Y / X) := Real.sqrt_pos.mpr (by positivity)
  have hm : ∀ m : ℤ, (m : ℝ) + b ≠ 0 := fun m h => hb (-m) (by push_cast; linarith)
  have hN : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  set S : ℕ × ℤ → ℝ := fun q => Real.sin (2 * π * ((q.1 : ℝ) + 1) * a) *
    Real.exp (-(2 * π * ((q.1 : ℝ) + 1) * |(q.2 : ℝ) + b| * Real.sqrt (Y / X))) with hSdef
  have hS : Summable S := by
    refine (summable_exp_prod_K12 b hb (c := 2 * π * Real.sqrt (Y / X))
      (by positivity)).of_norm_bounded fun q => ?_
    simp only [hSdef, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    have h1 : |Real.sin (2 * π * ((q.1 : ℝ) + 1) * a)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : 2 * π * ((q.1 : ℝ) + 1) * |(q.2 : ℝ) + b| * Real.sqrt (Y / X) =
        2 * π * Real.sqrt (Y / X) * ((q.1 : ℝ) + 1) * |(q.2 : ℝ) + b| := by ring
    rw [h2]
    calc _ ≤ 1 * Real.exp (-(2 * π * Real.sqrt (Y / X) * ((q.1 : ℝ) + 1) * |(q.2 : ℝ) + b|)) := by
          gcongr
      _ = _ := one_mul _
  have hterm := fun q : ℕ × ℤ => integral_termK12_aux hX hY (hN q.1) (hm q.2)
    (Real.sin (2 * π * ((q.1 : ℝ) + 1) * a))
  have hint : ∀ q : ℕ × ℤ, Integrable (termK12 a b X Y q) (volume.restrict (Ioi 0)) :=
    fun q => (hterm q).1
  have hintval : ∀ q : ℕ × ℤ, ∫ t in Ioi (0 : ℝ), termK12 a b X Y q t = 2 / X * S q :=
    fun q => by simp only [termK12]; rw [(hterm q).2]; simp only [hSdef]; ring
  have hnorm : ∀ q : ℕ × ℤ, ∫ t in Ioi (0 : ℝ), ‖termK12 a b X Y q t‖ = 2 / X * |S q| := by
    intro q
    have h := (integral_termK12_aux hX hY (hN q.1) (hm q.2)
      |Real.sin (2 * π * ((q.1 : ℝ) + 1) * a)|).2
    have e : ∫ t in Ioi (0 : ℝ), ‖termK12 a b X Y q t‖ = ∫ t in Ioi (0 : ℝ),
        (2 * ((q.1 : ℝ) + 1) * |Real.sin (2 * π * ((q.1 : ℝ) + 1) * a)| * X ^ (-3 / 2 : ℝ)) *
        (t ^ (-3 / 2 : ℝ) * Real.exp (-(π * ((q.1 : ℝ) + 1) ^ 2 / X) / t -
          (π * ((q.2 : ℝ) + b) ^ 2 * Y) * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht' : (0 : ℝ) < t := ht
      have h1 : 0 < t ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos ht' _
      have hXr : 0 < X ^ (-3 / 2 : ℝ) := Real.rpow_pos_of_pos hX _
      simp only [termK12, Real.norm_eq_abs]
      rw [abs_mul, abs_of_nonneg (mul_nonneg h1.le (Real.exp_pos _).le)]
      congr 1
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (hN q.1), abs_of_pos hXr]
    rw [e, h]
    simp only [hSdef, abs_mul, Real.abs_exp]
    ring
  have hsumint : Summable (fun q : ℕ × ℤ => ∫ t in Ioi (0 : ℝ), ‖termK12 a b X Y q t‖) := by
    simp_rw [hnorm]
    exact hS.abs.mul_left _
  have hlim : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun q => termK12 a b X Y q t)
      (oddKernel (a : UnitAddCircle) (X * t) * evenKernel (b : UnitAddCircle) (Y * t)) :=
    fun t ht => hasSum_termK12 a b hX hY ht
  have hcont : ContinuousOn (fun t : ℝ => oddKernel (a : UnitAddCircle) (X * t) *
      evenKernel (b : UnitAddCircle) (Y * t)) (Ioi 0) := by
    refine ContinuousOn.mul ?_ ?_
    · refine (continuousOn_oddKernel _).comp (by fun_prop) fun t ht => ?_
      exact mul_pos hX ht
    · refine (continuousOn_evenKernel _).comp (by fun_prop) fun t ht => ?_
      exact mul_pos hY ht
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), HasSum (fun q => termK12 a b X Y q t)
      (oddKernel (a : UnitAddCircle) (X * t) * evenKernel (b : UnitAddCircle) (Y * t)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi hlim
  have hI : IntegrableOn (fun t : ℝ => oddKernel (a : UnitAddCircle) (X * t) *
      evenKernel (b : UnitAddCircle) (Y * t)) (Ioi 0) :=
    integrable_of_hasSum_summable_integral_norm hint hsumint
      (hcont.aestronglyMeasurable measurableSet_Ioi) hae
  refine ⟨hI, hS, ?_⟩
  have h1 := hasSum_integral_of_summable_integral_norm hint hsumint
  have h2 : ∫ t in Ioi (0 : ℝ), (∑' q, termK12 a b X Y q t) =
      ∫ t in Ioi (0 : ℝ), oddKernel (a : UnitAddCircle) (X * t) *
        evenKernel (b : UnitAddCircle) (Y * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => (hlim t ht).tsum_eq
  rw [h2] at h1
  simp_rw [hintval] at h1
  exact h1.unique (hS.hasSum.mul_left (2 / X))

lemma hasSum_R_split {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    HasSum (fun q : ℤ × ℕ => 2 * π * Real.sin (2 * π * ((q.2 : ℝ) + 1) * a) *
      Real.exp (-(2 * π * ((q.2 : ℝ) + 1) * |(q.1 : ℝ) + b| * (1 / 2))))
      (R a (b / 2) + R a ((b + 1) / 2)) := by
  have hne : ∀ y : ℝ, 0 < y → y < 1 → ∀ m : ℤ, y ≠ m := by
    intro y h0 h1 m h
    rcases le_or_gt m 0 with hm | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  set G : ℤ × ℕ → ℝ := fun q => 2 * π * Real.sin (2 * π * ((q.2 : ℝ) + 1) * a) *
      Real.exp (-(2 * π * ((q.2 : ℝ) + 1) * |(q.1 : ℝ) + b| * (1 / 2))) with hG
  have hE := hasSum_R (x := a) (hne (b / 2) (by linarith) (by linarith))
  have hO := hasSum_R (x := a) (hne ((b + 1) / 2) (by linarith) (by linarith))
  let gE : ℤ × ℕ → ℤ × ℕ := fun q => (2 * q.1, q.2)
  let gO : ℤ × ℕ → ℤ × ℕ := fun q => (2 * q.1 + 1, q.2)
  have iE : Function.Injective gE := by
    intro x y h; simp only [gE, Prod.mk.injEq] at h; ext <;> omega
  have iO : Function.Injective gO := by
    intro x y h; simp only [gO, Prod.mk.injEq] at h; ext <;> omega
  have hE' : HasSum (Set.indicator (Set.range gE) G) (R a (b / 2)) := by
    rw [← iE.hasSum_iff (fun x hx => Set.indicator_of_notMem hx _)]
    refine hE.congr_fun ?_
    rintro ⟨m, n⟩
    rw [Function.comp_apply, Set.indicator_of_mem (Set.mem_range_self (f := gE) (m, n))]
    have : |(((2 * m : ℤ) : ℝ)) + b| * (1 / 2) = |b / 2 + m| := by
      rw [show (((2 * m : ℤ) : ℝ)) + b = 2 * (b / 2 + m) by push_cast; ring, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      ring
    simp only [gE, hG]
    rw [mul_assoc (2 * π * ((n : ℝ) + 1)), this]
  have hO' : HasSum (Set.indicator (Set.range gO) G) (R a ((b + 1) / 2)) := by
    rw [← iO.hasSum_iff (fun x hx => Set.indicator_of_notMem hx _)]
    refine hO.congr_fun ?_
    rintro ⟨m, n⟩
    rw [Function.comp_apply, Set.indicator_of_mem (Set.mem_range_self (f := gO) (m, n))]
    have : |(((2 * m + 1 : ℤ) : ℝ)) + b| * (1 / 2) = |(b + 1) / 2 + m| := by
      rw [show (((2 * m + 1 : ℤ) : ℝ)) + b = 2 * ((b + 1) / 2 + m) by push_cast; ring, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
      ring
    simp only [gO, hG]
    rw [mul_assoc (2 * π * ((n : ℝ) + 1)), this]
  refine (hE'.add hO').congr_fun ?_
  rintro ⟨m, n⟩
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [Set.indicator_of_mem (⟨(k, n), rfl⟩ : (2 * k, n) ∈ Set.range gE), Set.indicator_of_notMem, add_zero]
    rintro ⟨⟨k', n'⟩, h⟩
    simp only [gO, Prod.mk.injEq] at h
    omega
  · have hm : (2 * k + 1, n) ∈ Set.range gO := ⟨(k, n), rfl⟩
    rw [Set.indicator_of_mem hm (f := G), Set.indicator_of_notMem, zero_add]
    rintro ⟨⟨k', n'⟩, h⟩
    simp only [gE, Prod.mk.injEq] at h
    omega

open MeasureTheory in
lemma integral_term_eq_R {p : ℕ} (hp : 0 < p) {a b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    IntegrableOn (fun t : ℝ => oddKernel (a : UnitAddCircle) (16 * (p : ℝ) ^ 2 * t) *
      evenKernel (b : UnitAddCircle) (4 * (p : ℝ) ^ 2 * t)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), oddKernel (a : UnitAddCircle) (16 * (p : ℝ) ^ 2 * t) *
      evenKernel (b : UnitAddCircle) (4 * (p : ℝ) ^ 2 * t) =
    1 / (16 * (p : ℝ) ^ 2 * π) * (R a (b / 2) + R a ((b + 1) / 2)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hb : ∀ m : ℤ, b ≠ m := by
    intro m h
    rcases le_or_gt m 0 with hm | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  obtain ⟨h1, -, h3⟩ := integral_oddKernel_mul_evenKernel a b hb
    (X := 16 * (p : ℝ) ^ 2) (Y := 4 * (p : ℝ) ^ 2) (by positivity) (by positivity)
  refine ⟨h1, ?_⟩
  rw [h3]
  have hsq : Real.sqrt (4 * (p : ℝ) ^ 2 / (16 * (p : ℝ) ^ 2)) = 1 / 2 := by
    rw [show 4 * (p : ℝ) ^ 2 / (16 * (p : ℝ) ^ 2) = (1 / 2) ^ 2 by field_simp; norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsq]
  have hs := hasSum_R_split (a := a) hb0 hb1
  have hs' := (Equiv.prodComm ℕ ℤ).hasSum_iff.mpr hs
  have e := hs'.tsum_eq
  have e2 : ∑' q : ℕ × ℤ, Real.sin (2 * π * ((q.1 : ℝ) + 1) * a) *
      Real.exp (-(2 * π * ((q.1 : ℝ) + 1) * |(q.2 : ℝ) + b| * (1 / 2))) =
      1 / (2 * π) * (R a (b / 2) + R a ((b + 1) / 2)) := by
    rw [← e, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    simp only [Function.comp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    field_simp
  rw [e2]
  field_simp

/-- Roadmap K13: `L(1) = (1/(4p)) ∑_{i,j<p} wᵢⱼ (R(αᵢ, βⱼ/2) + R(αᵢ, (βⱼ+1)/2))`, with
`αᵢ = (4i+1)/(4p)`, `βⱼ = (2j+1)/(2p)`. -/
theorem L_one_eq_sum_R (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ}
    (hL : Differentiable ℂ L)
    (hLs : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => ((jacobiSym p n * coeff n : ℤ) : ℂ)) s) :
    L 1 = 1 / (4 * p) * ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
      (TwistContinuation.weight p i j : ℂ) *
        ((R ((4 * i + 1 : ℝ) / (4 * p)) ((2 * j + 1 : ℝ) / (2 * p) / 2) : ℝ) +
          (R ((4 * i + 1 : ℝ) / (4 * p)) (((2 * j + 1 : ℝ) / (2 * p) + 1) / 2) : ℝ)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  rw [L_one_eq_integral_theta p hp hL hLs]
  have hT : ∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p,
      MeasureTheory.IntegrableOn (fun t : ℝ => (TwistContinuation.weight p i j : ℝ) *
        (oddKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle) (16 * (p : ℝ) ^ 2 * t) *
        evenKernel (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle) (4 * (p : ℝ) ^ 2 * t)))
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (TwistContinuation.weight p i j : ℝ) *
        (oddKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle) (16 * (p : ℝ) ^ 2 * t) *
        evenKernel (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle) (4 * (p : ℝ) ^ 2 * t)) =
      (TwistContinuation.weight p i j : ℝ) * (1 / (16 * (p : ℝ) ^ 2 * π) *
        (R ((4 * i + 1 : ℝ) / (4 * p)) ((2 * j + 1 : ℝ) / (2 * p) / 2) +
          R ((4 * i + 1 : ℝ) / (4 * p)) (((2 * j + 1 : ℝ) / (2 * p) + 1) / 2))) := by
    intro i _ j hj
    have hj' : (j : ℝ) + 1 ≤ p := by exact_mod_cast Finset.mem_range.mp hj
    have h0 : (0 : ℝ) < (2 * j + 1 : ℝ) / (2 * p) := by positivity
    have h1 : (2 * j + 1 : ℝ) / (2 * p) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    obtain ⟨hi, hv⟩ := integral_term_eq_R hp0 (a := (4 * i + 1 : ℝ) / (4 * p)) h0 h1
    refine ⟨hi.const_mul _, ?_⟩
    rw [MeasureTheory.integral_const_mul, hv]
  have hth : ∫ t in Ioi (0 : ℝ), TwistContinuation.theta p t =
      ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, (TwistContinuation.weight p i j : ℝ) *
        (1 / (16 * (p : ℝ) ^ 2 * π) *
        (R ((4 * i + 1 : ℝ) / (4 * p)) ((2 * j + 1 : ℝ) / (2 * p) / 2) +
          R ((4 * i + 1 : ℝ) / (4 * p)) (((2 * j + 1 : ℝ) / (2 * p) + 1) / 2))) := by
    unfold TwistContinuation.theta
    rw [MeasureTheory.integral_finsetSum _ fun i hi =>
      MeasureTheory.integrable_finsetSum _ fun j hj => (hT i hi j hj).1]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j hj => (hT i hi j hj).1]
    exact Finset.sum_congr rfl fun j hj => (hT i hi j hj).2
  rw [hth]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  field_simp
  ring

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
