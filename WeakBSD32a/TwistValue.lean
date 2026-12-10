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
  sorry

/-- Roadmap K11: `∫₀^∞ t^{-3/2} e^{-B/t - At} dt = √(π/B) e^{-2√(AB)}` (`K_{1/2}`), with the
integrand integrable. -/
theorem integral_rpow_neg_three_halves_exp {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ) * Real.exp (-B / t - A * t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-B / t - A * t) =
        Real.sqrt (π / B) * Real.exp (-2 * Real.sqrt (A * B)) := by
  sorry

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
