/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import WeakBSD32a.Basic

/-!
# Analytic continuation of `L(E_p, s)`

The twisted series `L(E_p, s) = ∑ (p/n) aₙ n⁻ˢ` continues to an entire function
(`exists_continuation`). The paper proof is `docs/continuation.md`.

The theta kernel of `E` is `oddKernel (1/4) (16t) · evenKernel (1/2) (4t)` (`WeakBSD32a.F`).
For `E_p` we split `a ≡ 1 (mod 4)` and `b` odd into classes mod `4p` and `2p`, and weight each
class by `((a² + b²)/2 / p)`, which only depends on `a, b mod p`:
`theta p t = ∑ᵢⱼ wᵢⱼ oddKernel ((4i+1)/4p) (16p²t) · evenKernel ((2j+1)/2p) (4p²t)`.
Mathlib's functional equations of the four Hurwitz kernels give, term by term,
`theta p (1/t) = t² / (128 p⁴) · dual p t`, with `dual` the same sum of `sinKernel · cosKernel`,
and all terms decay exponentially. So `(theta p, dual p)` is a strong FE-pair, its Mellin transform
`Λ` is entire, and `L = 2p (2π)ˢ Λ / Γ` is entire.

## Remaining inputs (`sorry`)

* `hasSum_theta`: `2p · theta p t = ∑ (p/n) aₙ e^{-2πnt}` (expanding the product; quadratic
  reciprocity, since `n = (a² + b²)/2 ≡ 1 (mod 4)`);
* `summable_twist`: `∑ |(p/n) aₙ| n^{-σ} < ∞` for `σ > 3/2`.
-/

open HurwitzZeta Complex Set Filter Asymptotics

namespace WeakBSD32a.TwistContinuation

variable (p : ℕ)

/-- The weight `((a² + b²)/2 / p)` of the class `a ≡ 4i+1 (mod 4p)`, `b ≡ 2j+1 (mod 2p)`. -/
def weight (i j : ℕ) : ℤ := jacobiSym (((4 * i + 1) ^ 2 + (2 * j + 1) ^ 2) / 2 : ℕ) p

/-- The theta kernel of `E_p`: `2p · theta p t = ∑ (p/n) aₙ e^{-2πnt}`. -/
noncomputable def theta (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, (weight p i j : ℝ) *
    (oddKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle) (16 * p ^ 2 * t) *
      evenKernel (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle) (4 * p ^ 2 * t))

/-- The dual kernel: `theta p (1/t) = t² / (128 p⁴) · dual p t`. -/
noncomputable def dual (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, (weight p i j : ℝ) *
    (sinKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle) (t / (16 * p ^ 2)) *
      cosKernel (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle) (t / (4 * p ^ 2)))

/-! ### The functional equation -/

theorem rpow_key {y : ℝ} (hy : 0 < y) :
    1 / (4 * y) ^ (3 / 2 : ℝ) * (1 / y ^ (1 / 2 : ℝ)) = 1 / (8 * y ^ 2) := by
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hy2 : y ^ (3 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y ^ 2 := by
    rw [← Real.rpow_add hy]
    norm_num
  rw [Real.mul_rpow (by norm_num) hy.le, h4, div_mul_div_comm, one_mul, mul_assoc, hy2]

theorem theta_one_div {p : ℕ} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    theta p (1 / t) = t ^ 2 / (128 * p ^ 4) * dual p t := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hy : 0 < 4 * (p : ℝ) ^ 2 / t := by positivity
  unfold theta dual
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [oddKernel_functional_equation, evenKernel_functional_equation]
  have e1 : 1 / (16 * (p : ℝ) ^ 2 * (1 / t)) = t / (16 * p ^ 2) := by field_simp
  have e2 : 1 / (4 * (p : ℝ) ^ 2 * (1 / t)) = t / (4 * p ^ 2) := by field_simp
  have e3 : 16 * (p : ℝ) ^ 2 * (1 / t) = 4 * (4 * p ^ 2 / t) := by ring
  have e4 : 4 * (p : ℝ) ^ 2 * (1 / t) = 4 * p ^ 2 / t := by ring
  rw [e1, e2, e3, e4]
  have k := rpow_key hy
  calc _ = (weight p i j : ℝ) * (sinKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle)
          (t / (16 * p ^ 2)) * cosKernel (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle)
          (t / (4 * p ^ 2))) * (1 / (4 * (4 * p ^ 2 / t)) ^ (3 / 2 : ℝ) *
          (1 / (4 * p ^ 2 / t) ^ (1 / 2 : ℝ))) := by ring
    _ = _ := by
      rw [k]
      field_simp
      ring

/-! ### Decay and continuity -/

theorem isBigO_one_of_sub {f : ℝ → ℝ} {c q : ℝ} (hq : 0 < q)
    (h : (f · - c) =O[atTop] (fun x => Real.exp (-q * x))) : f =O[atTop] (fun _ => (1 : ℝ)) := by
  have h1 : (fun x => Real.exp (-q * x)) =O[atTop] (fun _ => (1 : ℝ)) := by
    simpa using (isLittleO_exp_neg_mul_rpow_atTop hq 0).isBigO
  simpa using (h.trans h1).add (isBigO_const_one ℝ c atTop)

theorem isBigO_prod {K₁ K₂ : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : ∃ q, 0 < q ∧ K₁ =O[atTop] fun x => Real.exp (-q * x))
    (h₂ : K₂ =O[atTop] fun _ => (1 : ℝ)) (r : ℝ) :
    (fun t => K₁ (c₁ * t) * K₂ (c₂ * t)) =O[atTop] (· ^ r) := by
  obtain ⟨q, hq, h₁⟩ := h₁
  have t₁ : (fun t => K₁ (c₁ * t)) =O[atTop] fun t => Real.exp (-(q * c₁) * t) :=
    (h₁.comp_tendsto (tendsto_id.const_mul_atTop hc₁)).congr_right fun t => by
      simp only [Function.comp_apply, id]; ring_nf
  have t₂ : (fun t => K₂ (c₂ * t)) =O[atTop] fun _ => (1 : ℝ) :=
    h₂.comp_tendsto (tendsto_id.const_mul_atTop hc₂)
  simpa using (t₁.mul t₂).trans
    (by simpa using (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hq hc₁) r).isBigO)

theorem isBigO_theta {p : ℕ} (hp : p ≠ 0) (r : ℝ) : theta p =O[atTop] (· ^ r) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  unfold theta
  refine IsBigO.fun_sum fun i _ => IsBigO.fun_sum fun j _ => ?_
  refine IsBigO.const_mul_left ?_ _
  obtain ⟨q, hq, h⟩ := isBigO_atTop_evenKernel_sub (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle)
  exact isBigO_prod (by positivity) (by positivity) (isBigO_atTop_oddKernel _)
    (isBigO_one_of_sub hq h) r

theorem isBigO_dual {p : ℕ} (hp : p ≠ 0) (r : ℝ) : dual p =O[atTop] (· ^ r) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  unfold dual
  refine IsBigO.fun_sum fun i _ => IsBigO.fun_sum fun j _ => ?_
  refine IsBigO.const_mul_left ?_ _
  obtain ⟨q, hq, h⟩ := isBigO_atTop_cosKernel_sub (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle)
  have := isBigO_prod (c₁ := 1 / (16 * p ^ 2)) (c₂ := 1 / (4 * p ^ 2)) (by positivity)
    (by positivity) (isBigO_atTop_sinKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle))
    (isBigO_one_of_sub hq h) r
  refine this.congr_left fun t => ?_
  congr 2 <;> ring

theorem continuousOn_comp_mul {K : ℝ → ℝ} (hK : ContinuousOn K (Ioi 0)) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t => K (c * t)) (Ioi 0) :=
  hK.comp (continuousOn_const.mul continuousOn_id) fun t (ht : 0 < t) => (mul_pos hc ht : 0 < c * t)

theorem continuousOn_theta {p : ℕ} (hp : p ≠ 0) : ContinuousOn (theta p) (Ioi 0) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  unfold theta
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul ((continuousOn_comp_mul (continuousOn_oddKernel _) (by positivity)).mul
      (continuousOn_comp_mul (continuousOn_evenKernel _) (by positivity)))

theorem continuousOn_dual {p : ℕ} (hp : p ≠ 0) : ContinuousOn (dual p) (Ioi 0) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have e (a : ℝ) (t : ℝ) : t / a = a⁻¹ * t := by ring
  unfold dual
  simp only [e]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul ((continuousOn_comp_mul (continuousOn_sinKernel _) (by positivity)).mul
      (continuousOn_comp_mul (continuousOn_cosKernel _) (by positivity)))

theorem isBigO_ofReal {f : ℝ → ℝ} {g : ℝ → ℝ} (h : f =O[atTop] g) :
    (fun t => ((f t : ℝ) : ℂ) - 0) =O[atTop] g := by
  rw [← isBigO_norm_left] at h ⊢
  simpa [Complex.norm_real] using h

/-! ### The FE-pair -/

/-- The strong FE-pair `(theta p, dual p)` of weight `2` and root number `1/(128p⁴)`. -/
noncomputable def fePair {p : ℕ} (hp : p ≠ 0) : WeakFEPair ℂ where
  f t := (theta p t : ℂ)
  g t := (dual p t : ℂ)
  k := 2
  ε := 1 / (128 * p ^ 4)
  f₀ := 0
  g₀ := 0
  hf_int := (continuous_ofReal.comp_continuousOn (continuousOn_theta hp)).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (continuous_ofReal.comp_continuousOn (continuousOn_dual hp)).locallyIntegrableOn
    measurableSet_Ioi
  hk := by norm_num
  hε := by
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp
    simpa using this
  h_feq x hx := by
    rw [theta_one_div hp hx, Real.rpow_two, smul_eq_mul]
    push_cast
    ring
  hf_top r := isBigO_ofReal (isBigO_theta hp r)
  hg_top r := isBigO_ofReal (isBigO_dual hp r)

theorem isStrongFEPair {p : ℕ} (hp : p ≠ 0) : IsStrongFEPair (fePair hp) := ⟨rfl, rfl⟩

/-! ### The Dirichlet series (`sorry`) -/

/-- `2p · theta p t = ∑ (p/n) aₙ e^{-2πnt}`. -/
theorem hasSum_theta (hp : p.Prime) (h4 : p % 4 = 3) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => ((jacobiSym p n * coeff n : ℤ) : ℂ) * Real.exp (-(2 * Real.pi * n) * t))
      (2 * p * theta p t) := by
  sorry

/-- The series converges absolutely for `σ > 3/2`. -/
theorem summable_twist {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun n : ℕ => ‖((jacobiSym p n * coeff n : ℤ) : ℂ)‖ / (n : ℝ) ^ σ := by
  sorry

/-- `Λ s = (2p)⁻¹ (2π)⁻ˢ Γ(s) L(E_p, s)` for `re s > 3/2`. -/
theorem mellin_theta (hp : p.Prime) (h4 : p % 4 = 3) {s : ℂ} (hs : 3 / 2 < s.re) :
    mellin (fun t => (theta p t : ℂ)) s = (2 * (p : ℂ))⁻¹ * (2 * Real.pi) ^ (-s) * Gamma s *
      LSeries (fun n => ((jacobiSym p n * coeff n : ℤ) : ℂ)) s := by
  sorry

/-! ### The continuation -/

/-- `L(E_p, s)` continues to an entire function. -/
theorem exists_continuation (hp : p.Prime) (h4 : p % 4 = 3) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
      L s = LSeries (fun n => ((jacobiSym p n * coeff n : ℤ) : ℂ)) s := by
  have hp0 := hp.ne_zero
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  refine ⟨fun s => 2 * p * (2 * Real.pi) ^ s * (fePair hp0).Λ s * (Gamma s)⁻¹, ?_, fun s hs => ?_⟩
  · refine ((differentiable_const _).mul ?_).mul (isStrongFEPair hp0).differentiable_Λ |>.mul
      differentiable_one_div_Gamma
    exact fun s => (differentiableAt_id.const_cpow (Or.inl h2π))
  · have hΓ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
    have hΛ : (fePair hp0).Λ s = mellin (fun t => (theta p t : ℂ)) s :=
      congr_fun (isStrongFEPair hp0).Λ_eq s
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
    simp only
    rw [hΛ, mellin_theta p hp h4 hs, cpow_neg]
    field_simp

end WeakBSD32a.TwistContinuation
