/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib

public section

/-!
# The cotangent series `cotZ` and its real part `R`

`cotZ u = ∑_n π cot π(u + ni)` (symmetric sum), its quasi-periodicity and the real part `R`
(docs/twist-central-value.md §3bis.3, roadmap K1–K4, K9). All statements are still to be proved.
-/

open Complex
open scoped Real

namespace WeakBSD32a.TwistCentralValue

/-- The cotangent series `cotZ u := π cot(πu) + ∑'_{n : ℕ} (π cot π(u + (n+1)i) + π cot π(u − (n+1)i))`. -/
noncomputable def cotZ (u : ℂ) : ℂ :=
  π * Complex.cot (π * u) + ∑' n : ℕ,
    (π * Complex.cot (π * (u + (n + 1) * I)) + π * Complex.cot (π * (u - (n + 1) * I)))

theorem cotZ_eq (u : ℂ) : cotZ u = π * Complex.cot (π * u) + ∑' n : ℕ,
    (π * Complex.cot (π * (u + (n + 1) * I)) + π * Complex.cot (π * (u - (n + 1) * I))) := by
  unfold cotZ
  rfl

/-- `π cot (π w)`. -/
noncomputable def cotPi (w : ℂ) : ℂ := π * Complex.cot (π * w)

/-- The `n`-th (paired) term of the series. -/
noncomputable def cotTerm (u : ℂ) (n : ℕ) : ℂ :=
  cotPi (u + (n + 1) * I) + cotPi (u - (n + 1) * I)

lemma cotZ_eq' (u : ℂ) : cotZ u = cotPi u + ∑' n : ℕ, cotTerm u n := by
  rw [cotZ_eq]
  rfl

lemma sin_pi_mul_eq_zero_iff (w : ℂ) : Complex.sin (π * w) = 0 ↔ ∃ k : ℤ, w = k := by
  rw [Complex.sin_eq_zero_iff]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, mul_left_cancel₀ this (by rw [hk]; ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

lemma sin_pi_mul_ne_zero {w : ℂ} (h : ∀ k : ℤ, w ≠ k) : Complex.sin (π * w) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := (sin_pi_mul_eq_zero_iff w).1 h0
  exact h k hk

lemma sin_pi_mul_ne_zero_of_im {w : ℂ} (h : w.im ≠ 0) : Complex.sin (π * w) ≠ 0 :=
  sin_pi_mul_ne_zero fun k hk => h (by rw [hk]; simp)

lemma cotPi_add_one (w : ℂ) : cotPi (w + 1) = cotPi w := by
  unfold cotPi
  have : π * (w + 1) = π * w + π := by ring
  rw [this, Complex.cot, Complex.cot, Complex.sin_add_pi, Complex.cos_add_pi, neg_div_neg_eq]

lemma cotPi_neg (w : ℂ) : cotPi (-w) = - cotPi w := by
  unfold cotPi
  rw [mul_neg, Complex.cot, Complex.cot, Complex.sin_neg, Complex.cos_neg, div_neg]
  ring

lemma cotPi_conj (w : ℂ) : cotPi (starRingEnd ℂ w) = starRingEnd ℂ (cotPi w) := by
  unfold cotPi
  have h : (π : ℂ) * starRingEnd ℂ w = starRingEnd ℂ (π * w) := by
    simp
  rw [h, Complex.cot_conj]
  simp

lemma analyticAt_cotPi_shift (c : ℂ) {u : ℂ} (h : Complex.sin (π * (u + c)) ≠ 0) :
    AnalyticAt ℂ (fun u => cotPi (u + c)) u := by
  unfold cotPi
  simp only [Complex.cot]
  refine analyticAt_const.mul (AnalyticAt.div ?_ ?_ h)
  · fun_prop
  · fun_prop

lemma meromorphicAt_cotPi_shift (c u : ℂ) : MeromorphicAt (fun u => cotPi (u + c)) u := by
  unfold cotPi
  simp only [Complex.cot]
  refine (analyticAt_const.meromorphicAt).mul (MeromorphicAt.div ?_ ?_)
  · exact (by fun_prop : AnalyticAt ℂ (fun u : ℂ => Complex.cos (π * (u + c))) u).meromorphicAt
  · exact (by fun_prop : AnalyticAt ℂ (fun u : ℂ => Complex.sin (π * (u + c))) u).meromorphicAt

lemma norm_cotPi_add_pi_I_le {w : ℂ} (hw : 1 ≤ w.im) :
    ‖cotPi w + π * I‖ ≤ 2 * π * Real.exp (-(2 * π * w.im)) / (1 - Real.exp (-(2 * π))) := by
  set e : ℂ := Complex.exp (2 * π * I * w) with he
  have hne : ‖e‖ = Real.exp (-(2 * π * w.im)) := by
    rw [he, Complex.norm_exp]
    congr 1
    simp
  have hr : Real.exp (-(2 * π)) < 1 := by
    rw [Real.exp_lt_one_iff]; have := Real.pi_pos; linarith
  have hle : ‖e‖ ≤ Real.exp (-(2 * π)) := by
    rw [hne]; apply Real.exp_le_exp.2
    have := Real.pi_pos; nlinarith
  have hpos : 0 < 1 - Real.exp (-(2 * π)) := by linarith
  have h1e : ‖(1 : ℂ) - e‖ ≥ 1 - Real.exp (-(2 * π)) := by
    have := norm_sub_norm_le (1 : ℂ) e
    simp only [norm_one] at this
    linarith
  have h1ne : (1 : ℂ) - e ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1e
    linarith
  have key : cotPi w + π * I = 2 * π * e / (I * (1 - e)) := by
    unfold cotPi
    rw [Complex.cot_pi_eq_exp_ratio, ← he]
    have hI : I * (1 - e) ≠ 0 := mul_ne_zero Complex.I_ne_zero h1ne
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [key, norm_div, norm_mul I, Complex.norm_I, one_mul, norm_mul, norm_mul]
  have h2 : ‖(2 : ℂ)‖ * ‖(π : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2, hne.symm, div_le_div_iff₀ (lt_of_lt_of_le hpos h1e) hpos]
  have h0 : 0 ≤ 2 * π * ‖e‖ := by positivity
  calc 2 * π * ‖e‖ * (1 - Real.exp (-(2 * π))) ≤ 2 * π * ‖e‖ * ‖(1 : ℂ) - e‖ :=
        mul_le_mul_of_nonneg_left h1e h0
    _ = _ := by ring

/-- Roadmap K1(a): tail bound. For `|Im u| ≤ T` and `T ≤ n`, the `n`-th term has norm
`≤ 4π e^{−2π(n+1−T)} / (1 − e^{−2π})`. -/
theorem norm_cotZ_term_le {u : ℂ} {T : ℝ} (hu : |u.im| ≤ T) {n : ℕ} (hn : T ≤ n) :
    ‖π * Complex.cot (π * (u + (n + 1) * I)) + π * Complex.cot (π * (u - (n + 1) * I))‖ ≤
      4 * π * Real.exp (-(2 * π * (n + 1 - T))) / (1 - Real.exp (-(2 * π))) := by
  have hT := abs_le.1 hu
  have hpos : 0 < 1 - Real.exp (-(2 * π)) := by
    have : Real.exp (-(2 * π)) < 1 := by
      rw [Real.exp_lt_one_iff]; have := Real.pi_pos; linarith
    linarith
  set w1 : ℂ := u + (n + 1) * I with hw1
  set w2 : ℂ := -(u - (n + 1) * I) with hw2
  have him1 : w1.im = u.im + (n + 1) := by simp [hw1]
  have him2 : w2.im = -u.im + (n + 1) := by simp [hw2]; ring
  have e1 : cotPi (u - (n + 1) * I) = - cotPi w2 := by
    rw [hw2, cotPi_neg, neg_neg]
  have hsplit : π * Complex.cot (π * (u + (n + 1) * I)) + π * Complex.cot (π * (u - (n + 1) * I))
      = (cotPi w1 + π * I) - (cotPi w2 + π * I) := by
    have : π * Complex.cot (π * (u - (n + 1) * I)) = cotPi (u - (n + 1) * I) := rfl
    have h' : π * Complex.cot (π * (u + (n + 1) * I)) = cotPi w1 := rfl
    rw [this, h', e1]; ring
  have b1 : ‖cotPi w1 + π * I‖ ≤ 2 * π * Real.exp (-(2 * π * (n + 1 - T))) /
      (1 - Real.exp (-(2 * π))) := by
    refine (norm_cotPi_add_pi_I_le (by rw [him1]; linarith)).trans ?_
    gcongr
    rw [him1]; have := Real.pi_pos; nlinarith
  have b2 : ‖cotPi w2 + π * I‖ ≤ 2 * π * Real.exp (-(2 * π * (n + 1 - T))) /
      (1 - Real.exp (-(2 * π))) := by
    refine (norm_cotPi_add_pi_I_le (by rw [him2]; linarith)).trans ?_
    gcongr
    rw [him2]; have := Real.pi_pos; nlinarith
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have : 4 * π * Real.exp (-(2 * π * (n + 1 - T))) / (1 - Real.exp (-(2 * π))) =
      2 * π * Real.exp (-(2 * π * (n + 1 - T))) / (1 - Real.exp (-(2 * π))) +
      2 * π * Real.exp (-(2 * π * (n + 1 - T))) / (1 - Real.exp (-(2 * π))) := by ring
  rw [this]
  exact add_le_add b1 b2

/-- The tail bound. -/
noncomputable def tailBound (N n : ℕ) : ℝ :=
  4 * π * Real.exp (-(2 * π * (((n + N : ℕ) : ℝ) + 1 - N))) / (1 - Real.exp (-(2 * π)))

lemma summable_tailBound (N : ℕ) : Summable (tailBound N) := by
  have hr : Real.exp (-(2 * π)) < 1 := by
    rw [Real.exp_lt_one_iff]; have := Real.pi_pos; linarith
  have h : tailBound N = fun n : ℕ =>
      (4 * π * Real.exp (-(2 * π)) / (1 - Real.exp (-(2 * π)))) * Real.exp (-(2 * π)) ^ n := by
    funext n
    unfold tailBound
    have : Real.exp (-(2 * π * (((n + N : ℕ) : ℝ) + 1 - N))) =
        Real.exp (-(2 * π)) * Real.exp (-(2 * π)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  rw [h]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _

lemma norm_cotTerm_le {u : ℂ} {N : ℕ} (hu : |u.im| ≤ N) (n : ℕ) :
    ‖cotTerm u (n + N)‖ ≤ tailBound N n := by
  have := norm_cotZ_term_le hu (n := n + N) (by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  exact this

lemma summable_cotTerm {u : ℂ} {N : ℕ} (hu : |u.im| ≤ N) :
    Summable fun n : ℕ => cotTerm u (n + N) :=
  Summable.of_norm_bounded (summable_tailBound N) (norm_cotTerm_le hu)

lemma isOpen_strip (N : ℕ) : IsOpen {u : ℂ | |u.im| < N} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma differentiableOn_cotTerm_tail (N n : ℕ) :
    DifferentiableOn ℂ (fun u => cotTerm u (n + N)) {u : ℂ | |u.im| < N} := by
  intro u hu
  have hu' : |u.im| < N := hu
  have hb := abs_lt.1 hu'
  have hn : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have s1 : Complex.sin (π * (u + (((n + N : ℕ) : ℂ) + 1) * I)) ≠ 0 := by
    apply sin_pi_mul_ne_zero_of_im
    simp
    linarith
  have s2 : Complex.sin (π * (u + (-((((n + N : ℕ) : ℂ) + 1) * I)))) ≠ 0 := by
    apply sin_pi_mul_ne_zero_of_im
    simp
    linarith
  have a1 := analyticAt_cotPi_shift ((((n + N : ℕ) : ℂ) + 1) * I) s1
  have a2 := analyticAt_cotPi_shift (-((((n + N : ℕ) : ℂ) + 1) * I)) s2
  have := (a1.add a2).differentiableAt
  unfold cotTerm
  simp only [← sub_eq_add_neg] at this
  exact this.differentiableWithinAt

lemma differentiableOn_cotTerm_tsum (N : ℕ) :
    DifferentiableOn ℂ (fun u => ∑' n : ℕ, cotTerm u (n + N)) {u : ℂ | |u.im| < N} :=
  differentiableOn_tsum_of_summable_norm (summable_tailBound N)
    (differentiableOn_cotTerm_tail N) (isOpen_strip N)
    (fun n _ hw => norm_cotTerm_le (le_of_lt hw) n)

lemma cotZ_split {u : ℂ} {N : ℕ} (hu : |u.im| < N) :
    cotZ u = cotPi u + (∑ n ∈ Finset.range N, cotTerm u n + ∑' n : ℕ, cotTerm u (n + N)) := by
  rw [cotZ_eq', ← (summable_nat_add_iff N).1 (summable_cotTerm hu.le) |>.sum_add_tsum_nat_add N]

lemma exists_strip (u : ℂ) : ∃ N : ℕ, |u.im| < N := by
  obtain ⟨N, hN⟩ := exists_nat_gt |u.im|
  exact ⟨N, hN⟩

lemma analyticAt_cotTerm_sum {u : ℂ} {N : ℕ} (hu : |u.im| < N)
    (hs : ∀ n : ℕ, Complex.sin (π * (u + (n + 1) * I)) ≠ 0 ∧
      Complex.sin (π * (u - (n + 1) * I)) ≠ 0) :
    AnalyticAt ℂ (fun u => ∑ n ∈ Finset.range N, cotTerm u n + ∑' n : ℕ, cotTerm u (n + N)) u := by
  refine AnalyticAt.add ?_ ?_
  · refine Finset.analyticAt_fun_sum _ fun n _ => ?_
    have a1 := analyticAt_cotPi_shift (((n : ℂ) + 1) * I) (hs n).1
    have a2 := analyticAt_cotPi_shift (-(((n : ℂ) + 1) * I))
      (by simpa [← sub_eq_add_neg] using (hs n).2)
    have := a1.add a2
    unfold cotTerm
    simp only [← sub_eq_add_neg] at this
    exact this
  · exact (differentiableOn_cotTerm_tsum N).analyticAt ((isOpen_strip N).mem_nhds hu)

lemma cotZ_eventuallyEq {u : ℂ} {N : ℕ} (hu : |u.im| < N) :
    cotZ =ᶠ[nhds u] fun u => cotPi u +
      (∑ n ∈ Finset.range N, cotTerm u n + ∑' n : ℕ, cotTerm u (n + N)) := by
  filter_upwards [(isOpen_strip N).mem_nhds hu] with v hv using cotZ_split hv

/-- Roadmap K1(b): `cotZ` is analytic off `ℤ[i]`. -/
theorem analyticAt_cotZ {u : ℂ} (hu : ∀ m n : ℤ, u ≠ m + n * I) : AnalyticAt ℂ cotZ u := by
  obtain ⟨N, hN⟩ := exists_strip u
  have h0 : Complex.sin (π * (u + (0 : ℂ))) ≠ 0 := by
    rw [add_zero]
    exact sin_pi_mul_ne_zero fun k hk => hu k 0 (by simpa using hk)
  have hc := analyticAt_cotPi_shift 0 h0
  simp only [add_zero] at hc
  have hs : ∀ n : ℕ, Complex.sin (π * (u + (n + 1) * I)) ≠ 0 ∧
      Complex.sin (π * (u - (n + 1) * I)) ≠ 0 := by
    intro n
    constructor
    · refine sin_pi_mul_ne_zero fun k hk => hu k (-((n : ℤ) + 1)) ?_
      push_cast
      linear_combination hk
    · refine sin_pi_mul_ne_zero fun k hk => hu k ((n : ℤ) + 1) ?_
      push_cast
      linear_combination hk
  exact (hc.add (analyticAt_cotTerm_sum hN hs)).congr (cotZ_eventuallyEq hN).symm

/-- Roadmap K1(b): `cotZ` is meromorphic. -/
theorem meromorphic_cotZ : Meromorphic cotZ := by
  intro u
  obtain ⟨N, hN⟩ := exists_strip u
  have hc := meromorphicAt_cotPi_shift 0 u
  simp only [add_zero] at hc
  have hf : MeromorphicAt (fun u => ∑ n ∈ Finset.range N, cotTerm u n) u := by
    refine MeromorphicAt.fun_sum fun n _ => ?_
    unfold cotTerm
    have a1 := meromorphicAt_cotPi_shift (((n : ℂ) + 1) * I) u
    have a2 := meromorphicAt_cotPi_shift (-(((n : ℂ) + 1) * I)) u
    simp only [← sub_eq_add_neg] at a2
    exact a1.add a2
  have ht : AnalyticAt ℂ (fun u => ∑' n : ℕ, cotTerm u (n + N)) u :=
    (differentiableOn_cotTerm_tsum N).analyticAt ((isOpen_strip N).mem_nhds hN)
  exact (hc.add (hf.add ht.meromorphicAt)).congr
    ((cotZ_eventuallyEq hN).filter_mono nhdsWithin_le_nhds).symm

lemma exists_analytic_cotPi_sub_inv : ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
    (fun u => cotPi u - 1 / u) =ᶠ[nhdsWithin 0 {0}ᶜ] H := by
  set f : ℂ → ℂ := fun u => Complex.sin (π * u) with hf
  have hfd : Differentiable ℂ f := by
    intro u; simp only [hf]; fun_prop
  set g : ℂ → ℂ := dslope f 0 with hgdef
  have hgd : Differentiable ℂ g := fun u =>
    (((Complex.differentiableOn_dslope Filter.univ_mem).2 hfd.differentiableOn) u
      (Set.mem_univ _)).differentiableAt Filter.univ_mem
  have hg : AnalyticAt ℂ g 0 := hgd.analyticAt 0
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg0 : g 0 = π := by
    rw [hgdef, dslope_same]
    have : HasDerivAt f (Complex.cos (π * 0) * (π * 1)) 0 :=
      (Complex.hasDerivAt_sin (π * 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ))
    rw [this.deriv]; simp
  set k : ℂ → ℂ := fun u => π * Complex.cos (π * u) - g u with hkdef
  have hkd : Differentiable ℂ k := by
    intro u; simp only [hkdef]
    exact (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => (π : ℂ) * Complex.cos (π * u)) u).sub
      (hgd u)
  have hk0 : k 0 = 0 := by simp [hkdef, hg0]
  set k1 : ℂ → ℂ := dslope k 0 with hk1def
  have hk1d : Differentiable ℂ k1 := fun u =>
    (((Complex.differentiableOn_dslope Filter.univ_mem).2 hkd.differentiableOn) u
      (Set.mem_univ _)).differentiableAt Filter.univ_mem
  refine ⟨fun u => k1 u / g u, (hk1d.analyticAt 0).div hg (by rw [hg0]; exact hpi), ?_⟩
  have hev : ∀ᶠ u in nhds (0 : ℂ), g u ≠ 0 :=
    hg.continuousAt.eventually_ne (by rw [hg0]; exact hpi)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with u hu hu0
  have hu0' : u ≠ 0 := hu0
  have hs : Complex.sin (π * u) = u * g u := by
    have := sub_smul_dslope f 0 u
    simp only [smul_eq_mul, sub_zero, hf, mul_zero, Complex.sin_zero] at this
    rw [hgdef]; exact this.symm
  have hk' : k u = u * k1 u := by
    have := sub_smul_dslope k 0 u
    simp only [smul_eq_mul, sub_zero, hk0] at this
    rw [hk1def]; exact this.symm
  have hk'' : π * Complex.cos (π * u) = u * k1 u + g u := by
    have h : π * Complex.cos (π * u) - g u = u * k1 u := hk'
    linear_combination h
  show cotPi u - 1 / u = k1 u / g u
  unfold cotPi
  rw [Complex.cot, hs, mul_div_assoc', hk'']
  field_simp
  ring

/-- Roadmap K1(b): `cotZ u − 1/u` has order `≥ 0` at `0` (residue `1`). -/
theorem meromorphicOrderAt_cotZ_sub_inv_nonneg :
    0 ≤ meromorphicOrderAt (fun u : ℂ => cotZ u - 1 / u) 0 := by
  obtain ⟨H, hH, hev⟩ := exists_analytic_cotPi_sub_inv
  have hN : |(0 : ℂ).im| < (1 : ℕ) := by simp
  have hs : ∀ n : ℕ, Complex.sin (π * ((0 : ℂ) + (n + 1) * I)) ≠ 0 ∧
      Complex.sin (π * ((0 : ℂ) - (n + 1) * I)) ≠ 0 := by
    intro n
    constructor <;> (apply sin_pi_mul_ne_zero_of_im; simp)
    · exact Nat.cast_add_one_ne_zero n
    · intro h
      have : ((n : ℝ) + 1) = 0 := by linarith
      exact Nat.cast_add_one_ne_zero n this
  have hA := analyticAt_cotTerm_sum hN hs
  have hev2 : (fun u : ℂ => cotZ u - 1 / u) =ᶠ[nhdsWithin 0 {0}ᶜ] fun u =>
      H u + (∑ n ∈ Finset.range 1, cotTerm u n + ∑' n : ℕ, cotTerm u (n + 1)) := by
    filter_upwards [hev, nhdsWithin_le_nhds (cotZ_eventuallyEq hN)] with u h1 h2
    rw [h2]
    have : cotPi u + (∑ n ∈ Finset.range 1, cotTerm u n + ∑' n : ℕ, cotTerm u (n + 1)) - 1 / u =
        (cotPi u - 1 / u) + (∑ n ∈ Finset.range 1, cotTerm u n + ∑' n : ℕ, cotTerm u (n + 1)) := by
      ring
    rw [this, h1]
  rw [meromorphicOrderAt_congr hev2]
  exact (hH.add hA).meromorphicOrderAt_nonneg

/-- Roadmap K1(c): `1`-periodicity, valid for all `u` (junk values at the poles included). -/
theorem cotZ_add_one (u : ℂ) : cotZ (u + 1) = cotZ u := by
  rw [cotZ_eq', cotZ_eq', cotPi_add_one]
  congr 1
  refine tsum_congr fun n => ?_
  unfold cotTerm
  rw [show u + 1 + (n + 1) * I = (u + (n + 1) * I) + 1 by ring,
    show u + 1 - (n + 1) * I = (u - (n + 1) * I) + 1 by ring, cotPi_add_one, cotPi_add_one]

/-- Roadmap K1(c): `cotZ` is odd. -/
theorem cotZ_neg (u : ℂ) : cotZ (-u) = -cotZ u := by
  rw [cotZ_eq', cotZ_eq', cotPi_neg, neg_add, ← tsum_neg]
  congr 1
  refine tsum_congr fun n => ?_
  unfold cotTerm
  rw [show -u + (n + 1) * I = -(u - (n + 1) * I) by ring,
    show -u - (n + 1) * I = -(u + (n + 1) * I) by ring, cotPi_neg, cotPi_neg]
  ring

/-- Roadmap K1(c): `cotZ` commutes with complex conjugation. -/
theorem cotZ_conj (u : ℂ) : cotZ (starRingEnd ℂ u) = starRingEnd ℂ (cotZ u) := by
  rw [cotZ_eq', cotZ_eq', map_add, cotPi_conj, Complex.conj_tsum]
  congr 1
  refine tsum_congr fun n => ?_
  unfold cotTerm
  rw [map_add, show starRingEnd ℂ u + (n + 1) * I = starRingEnd ℂ (u - (n + 1) * I) by simp,
    show starRingEnd ℂ u - (n + 1) * I = starRingEnd ℂ (u + (n + 1) * I) by simp [sub_eq_add_neg],
    cotPi_conj, cotPi_conj, add_comm]

lemma tendsto_cotPi_add_nat_I (w : ℂ) :
    Filter.Tendsto (fun N : ℕ => cotPi (w + (N : ℂ) * I)) Filter.atTop (nhds (-(π * I))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpos : (0 : ℝ) ≤ 2 * π / (1 - Real.exp (-(2 * π))) := by
    have : Real.exp (-(2 * π)) < 1 := by
      rw [Real.exp_lt_one_iff]; have := Real.pi_pos; linarith
    have := Real.pi_pos
    positivity
  have hlim : Filter.Tendsto (fun N : ℕ =>
      2 * π / (1 - Real.exp (-(2 * π))) * Real.exp (-(2 * π * (w.im + N)))) Filter.atTop
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => 2 * π * (w.im + N)) Filter.atTop Filter.atTop := by
      have := Real.pi_pos
      refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
      exact Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (2 * π / (1 - Real.exp (-(2 * π))))
    simpa using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop (⌈1 - w.im⌉₊)] with N hN
  have h1 : 1 - w.im ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have := norm_cotPi_add_pi_I_le (w := w + (N : ℂ) * I) (by simp; linarith)
  rw [sub_neg_eq_add]
  refine this.trans (le_of_eq ?_)
  simp
  ring

lemma tendsto_cotPi_sub_nat_I (u : ℂ) :
    Filter.Tendsto (fun N : ℕ => cotPi (u - (N : ℂ) * I)) Filter.atTop (nhds (π * I)) := by
  have := (tendsto_cotPi_add_nat_I (-u)).neg
  rw [neg_neg] at this
  refine this.congr fun N => ?_
  rw [← cotPi_neg]
  congr 1
  ring

lemma partial_cotZ (u : ℂ) (N : ℕ) :
    cotPi (u + I) + ∑ n ∈ Finset.range N, cotTerm (u + I) n =
      cotPi u + ∑ n ∈ Finset.range N, cotTerm u n +
        cotPi (u + ((N : ℂ) + 1) * I) - cotPi (u - (N : ℂ) * I) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
    unfold cotTerm
    rw [show u + I + ((N : ℂ) + 1) * I = u + (((N + 1 : ℕ) : ℂ) + 1) * I by push_cast; ring,
      show u + I - ((N : ℂ) + 1) * I = u - (N : ℂ) * I by ring,
      show u - ((N + 1 : ℕ) : ℂ) * I = u - ((N : ℂ) + 1) * I by push_cast; ring,
      show u + (((N : ℂ)) + 1) * I = u + ((N : ℂ) + 1) * I from rfl]
    push_cast
    ring

lemma tendsto_partial_cotZ (u : ℂ) :
    Filter.Tendsto (fun N : ℕ => cotPi u + ∑ n ∈ Finset.range N, cotTerm u n) Filter.atTop
      (nhds (cotZ u)) := by
  obtain ⟨M, hM⟩ := exists_strip u
  have hs : Summable fun n : ℕ => cotTerm u n :=
    (summable_nat_add_iff M).1 (summable_cotTerm hM.le)
  rw [cotZ_eq']
  exact hs.hasSum.tendsto_sum_nat.const_add _

/-- Roadmap K2: the quasi-period `cotZ (u + i) = cotZ u − 2πi`. -/
theorem cotZ_add_I (u : ℂ) : cotZ (u + I) = cotZ u - 2 * π * I := by
  have h1 := tendsto_partial_cotZ (u + I)
  have h2 := (((tendsto_partial_cotZ u).add
    (tendsto_cotPi_add_nat_I (u + I))).sub (tendsto_cotPi_sub_nat_I u))
  have h3 : Filter.Tendsto (fun N : ℕ => cotPi (u + I) + ∑ n ∈ Finset.range N, cotTerm (u + I) n)
      Filter.atTop (nhds (cotZ u + -(π * I) - π * I)) := by
    refine h2.congr fun N => ?_
    have := partial_cotZ u N
    rw [show u + ((N : ℂ) + 1) * I = u + I + (N : ℂ) * I by ring] at this
    exact this.symm
  have := tendsto_nhds_unique h1 h3
  rw [this]
  ring

/-- The real part `R x y := Re cotZ (x + yi)`. -/
noncomputable def R (x y : ℝ) : ℝ := (cotZ ((x : ℂ) + y * I)).re

theorem R_eq (x y : ℝ) : R x y = (cotZ ((x : ℂ) + y * I)).re := by
  unfold R
  rfl

/-- Roadmap K3(a): `R` is `1`-periodic in `x`. -/
theorem R_add_one_left (x y : ℝ) : R (x + 1) y = R x y := by
  unfold R
  rw [show (((x + 1 : ℝ)) : ℂ) + y * I = ((x : ℂ) + y * I) + 1 by push_cast; ring, cotZ_add_one]

/-- Roadmap K3(a): `R` is `1`-periodic in `y`. -/
theorem R_add_one_right (x y : ℝ) : R x (y + 1) = R x y := by
  unfold R
  rw [show (x : ℂ) + ((y + 1 : ℝ) : ℂ) * I = ((x : ℂ) + y * I) + I by push_cast; ring,
    cotZ_add_I]
  simp

/-- Roadmap K3(a): `R` is odd. -/
theorem R_neg_neg (x y : ℝ) : R (-x) (-y) = -R x y := by
  unfold R
  rw [show (((-x : ℝ)) : ℂ) + ((-y : ℝ) : ℂ) * I = -((x : ℂ) + y * I) by push_cast; ring,
    cotZ_neg]
  simp

/-- Roadmap K3(a): `R` is even in `y`. -/
theorem R_neg_right (x y : ℝ) : R x (-y) = R x y := by
  unfold R
  rw [show (x : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((x : ℂ) + y * I) by simp,
    cotZ_conj]
  simp

lemma hasSum_re_cotPi_pos (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => 2 * π * Real.sin (2 * π * ((k : ℝ) + 1) * x) *
      Real.exp (-(2 * π * ((k : ℝ) + 1) * t))) (cotPi ((x : ℂ) + t * I)).re := by
  set w : ℂ := (x : ℂ) + t * I with hw
  have hwim : 0 < w.im := by simp [hw, ht]
  set q : ℂ := Complex.exp (2 * π * I * w) with hq
  have hqn : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨w, hwim⟩
  have hgeo : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ := hasSum_geometric_of_norm_lt_one hqn
  have hgeo1 : HasSum (fun k : ℕ => q ^ (k + 1)) ((1 - q)⁻¹ - 1) := by
    have := (hasSum_nat_add_iff' 1).2 hgeo
    simpa using this
  have hcot : cotPi w = -(π * I) + (-(2 * π * I)) * ((1 - q)⁻¹ - 1) := by
    have h := pi_mul_cot_pi_q_exp ⟨w, hwim⟩
    have h' : cotPi w = π * I - 2 * π * I * ∑' n : ℕ, q ^ n := h
    rw [h', hgeo.tsum_eq]
    ring
  have h2 := hgeo1.mul_left (-(2 * π * I))
  have hre := Complex.reCLM.hasSum h2
  simp only [Complex.reCLM_apply] at hre
  have hval : (cotPi w).re = (-(2 * π * I) * ((1 - q)⁻¹ - 1)).re := by
    rw [hcot]; simp
  rw [hval]
  convert hre using 1
  funext k
  have hqk : q ^ (k + 1) = Complex.exp ((((k : ℂ) + 1) * (2 * π * I * w))) := by
    rw [hq, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [hqk]
  have hre' : ((-(2 * π * I) * Complex.exp (((k : ℂ) + 1) * (2 * π * I * w)))).re =
      2 * π * (Complex.exp (((k : ℂ) + 1) * (2 * π * I * w))).im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre', Complex.exp_im]
  have e1 : ((((k : ℂ) + 1) * (2 * π * I * w))).re = -(2 * π * ((k : ℝ) + 1) * t) := by
    simp [hw, Complex.mul_re, Complex.mul_im]
    ring
  have e2 : ((((k : ℂ) + 1) * (2 * π * I * w))).im = 2 * π * ((k : ℝ) + 1) * x := by
    simp [hw, Complex.mul_re, Complex.mul_im]
    ring
  rw [e1, e2]
  ring

lemma hasSum_re_cotPi (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasSum (fun k : ℕ => 2 * π * Real.sin (2 * π * ((k : ℝ) + 1) * x) *
      Real.exp (-(2 * π * ((k : ℝ) + 1) * |t|))) (cotPi ((x : ℂ) + t * I)).re := by
  rcases lt_or_gt_of_ne ht with h | h
  · have := hasSum_re_cotPi_pos x (neg_pos.2 h)
    rw [abs_of_neg h]
    have e : cotPi ((x : ℂ) + t * I) = starRingEnd ℂ (cotPi ((x : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
      rw [← cotPi_conj]; congr 1; simp
    rw [e, Complex.conj_re]; exact this
  · rw [abs_of_pos h]; exact hasSum_re_cotPi_pos x h

lemma exists_delta {y : ℝ} (hy : ∀ m : ℤ, y ≠ m) : ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℤ, δ ≤ |y + m| := by
  have hf0 : 0 < Int.fract y := by
    refine lt_of_le_of_ne (Int.fract_nonneg y) fun h => hy ⌊y⌋ ?_
    have := Int.self_sub_floor y
    linarith
  have hf1 := Int.fract_lt_one y
  refine ⟨min (Int.fract y) (1 - Int.fract y), lt_min hf0 (by linarith), fun m => ?_⟩
  have hfl : Int.fract y = y - ⌊y⌋ := (Int.self_sub_floor y).symm
  by_cases hj : 0 ≤ ⌊y⌋ + m
  · have : (0 : ℝ) ≤ ((⌊y⌋ + m : ℤ) : ℝ) := by exact_mod_cast hj
    push_cast at this
    exact (min_le_left _ _).trans (by
      refine le_trans ?_ (le_abs_self _); linarith)
  · have : ((⌊y⌋ + m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : ⌊y⌋ + m ≤ -1)
    push_cast at this
    exact (min_le_right _ _).trans (by
      refine le_trans ?_ (neg_le_abs _); linarith)

lemma summable_exp_abs_int (y : ℝ) : Summable fun m : ℤ => Real.exp (-(2 * π * |y + m|)) := by
  have hr : Real.exp (-(2 * π)) < 1 := by
    rw [Real.exp_lt_one_iff]; have := Real.pi_pos; linarith
  have hb : ∀ m : ℤ, Real.exp (-(2 * π * |y + m|)) ≤
      Real.exp (2 * π * |y|) * Real.exp (-(2 * π)) ^ m.natAbs := by
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : (m.natAbs : ℝ) = |(m : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    have h2 : |(m : ℝ)| ≤ |y + m| + |y| := by
      have := abs_sub (y + m) y
      simpa [abs_sub_comm] using this
    have := Real.pi_pos
    rw [h1]
    nlinarith
  have hs : Summable fun n : ℕ => Real.exp (2 * π * |y|) * Real.exp (-(2 * π)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  refine Summable.of_nat_of_neg ?_ ?_
  · exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => by
      simpa using hb n) hs
  · exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => by
      simpa using hb (-n)) hs

lemma summable_R_family {x y : ℝ} (hy : ∀ m : ℤ, y ≠ m) :
    Summable (fun q : ℤ × ℕ =>
      2 * π * Real.sin (2 * π * ((q.2 : ℝ) + 1) * x) *
        Real.exp (-(2 * π * ((q.2 : ℝ) + 1) * |y + q.1|))) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_delta hy
  have hr : Real.exp (-(2 * π * δ)) < 1 := by
    rw [Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith
  have hg : Summable fun k : ℕ => Real.exp (-(2 * π * δ)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hr
  have hprod := ((summable_exp_abs_int y).mul_of_nonneg hg (fun _ => (Real.exp_pos _).le)
    (fun _ => pow_nonneg (Real.exp_pos _).le _)).mul_left (2 * π)
  refine Summable.of_norm_bounded hprod fun q => ?_
  obtain ⟨m, k⟩ := q
  simp only
  have hpi := Real.pi_pos
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hs := Real.abs_sin_le_one (2 * π * ((k : ℝ) + 1) * x)
  have hexp : Real.exp (-(2 * π * ((k : ℝ) + 1) * |y + m|)) ≤
      Real.exp (-(2 * π * |y + m|)) * Real.exp (-(2 * π * δ)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := hδ' m
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg hk (sub_nonneg.2 this)]
  rw [Real.norm_eq_abs]
  calc 2 * π * |Real.sin (2 * π * ((k : ℝ) + 1) * x)| *
        Real.exp (-(2 * π * ((k : ℝ) + 1) * |y + m|))
      ≤ 2 * π * 1 * (Real.exp (-(2 * π * |y + m|)) * Real.exp (-(2 * π * δ)) ^ k) := by
        gcongr
    _ = _ := by ring

/-- Roadmap K3(b): for `y ∉ ℤ`, `R(x, y) = ∑_{m ∈ ℤ} ∑_{n ≥ 1} 2π sin(2πnx) e^{−2πn|y+m|}`
(absolutely summable family). -/
theorem hasSum_R {x y : ℝ} (hy : ∀ m : ℤ, y ≠ m) :
    HasSum (fun q : ℤ × ℕ =>
      2 * π * Real.sin (2 * π * ((q.2 : ℝ) + 1) * x) *
        Real.exp (-(2 * π * ((q.2 : ℝ) + 1) * |y + q.1|))) (R x y) := by
  have hsum := summable_R_family (x := x) hy
  set f : ℤ → ℝ := fun m => (cotPi ((x : ℂ) + ((y + m : ℝ) : ℂ) * I)).re with hf
  have hfib : ∀ m : ℤ, HasSum (fun k : ℕ => 2 * π * Real.sin (2 * π * ((k : ℝ) + 1) * x) *
      Real.exp (-(2 * π * ((k : ℝ) + 1) * |y + m|))) (f m) := fun m =>
    hasSum_re_cotPi x (fun h => hy (-m) (by push_cast; linarith))
  have hF : HasSum f (∑' q : ℤ × ℕ, 2 * π * Real.sin (2 * π * ((q.2 : ℝ) + 1) * x) *
      Real.exp (-(2 * π * ((q.2 : ℝ) + 1) * |y + q.1|))) := hsum.hasSum.prod_fiberwise hfib
  have h2 := (hasSum_nat_add_iff' 1).2 hF.nat_add_neg
  have hterm : ∀ n : ℕ, (cotTerm ((x : ℂ) + y * I) n).re = f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ)) := by
    intro n
    simp only [hf, cotTerm, Complex.add_re]
    rw [show ((x : ℂ) + y * I + (n + 1) * I) = (x : ℂ) + ((y + (((n + 1 : ℕ) : ℤ) : ℝ) : ℝ) : ℂ) * I by
        push_cast; ring,
      show ((x : ℂ) + y * I - (n + 1) * I) = (x : ℂ) + ((y + ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * I by
        push_cast; ring]
  obtain ⟨M, hM⟩ := exists_strip ((x : ℂ) + y * I)
  have hs : Summable fun n : ℕ => cotTerm ((x : ℂ) + y * I) n :=
    (summable_nat_add_iff M).1 (summable_cotTerm hM.le)
  have h3 := Complex.reCLM.hasSum hs.hasSum
  simp only [Complex.reCLM_apply, hterm] at h3
  have h4 := h3.unique (by simpa using h2)
  have hR : R x y = f 0 + (∑' n : ℕ, cotTerm ((x : ℂ) + y * I) n).re := by
    rw [R_eq, cotZ_eq', Complex.add_re]
    simp [hf]
  have h5 : R x y = ∑' q : ℤ × ℕ, 2 * π * Real.sin (2 * π * ((q.2 : ℝ) + 1) * x) *
      Real.exp (-(2 * π * ((q.2 : ℝ) + 1) * |y + q.1|)) := by
    rw [hR, h4]; simp
  rw [h5]
  exact hsum.hasSum

/-- Roadmap K4: simple poles. If `φ z₀ = 0` and `φ'(z₀) ≠ 0`, then `g/φ − g(z₀)/(φ'(z₀)(z − z₀))`
has order `≥ 0` at `z₀`. -/
theorem meromorphicOrderAt_div_sub_nonneg {g φ : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hφ : AnalyticAt ℂ φ z₀) (h0 : φ z₀ = 0) (h1 : deriv φ z₀ ≠ 0) :
    0 ≤ meromorphicOrderAt
      (fun z => g z / φ z - g z₀ / deriv φ z₀ / (z - z₀)) z₀ := by
  sorry

/-- Roadmap K9: distribution relation. For `p > 0` and `p y ∉ ℤ`,
`∑_{a,b<p} R(x + a/p, y + b/p) = p · R(px, py)`. -/
theorem sum_R_distribution {p : ℕ} (hp : 0 < p) (x y : ℝ) (hy : ∀ m : ℤ, (p : ℝ) * y ≠ m) :
    ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, R (x + a / p) (y + b / p) =
      p * R (p * x) (p * y) := by
  sorry

end WeakBSD32a.TwistCentralValue
