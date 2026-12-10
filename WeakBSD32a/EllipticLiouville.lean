/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib

public section

/-!
# Elliptic Liouville and the derivative of `℘`

docs/twist-central-value.md §5quater.3, lemmas L1–L3.

* `PeriodPair.apply_eq_apply_of_periodic`: an entire `Λ`-periodic function is constant;
* `PeriodPair.exists_eq_const_of_periodic` (L1): a meromorphic `Λ`-periodic function with no pole is
  constant at each of its points of analyticity;
* `PeriodPair.eventually_derivWeierstrassP_ne_zero` (L2): `℘'` is not locally zero;
* `PeriodPair.deriv_derivWeierstrassP` (L3): `℘'' = 6 ℘² - g₂ / 2` off the lattice.
-/

open Filter Topology
open scoped PeriodPair

namespace WeakBSD32a

open PeriodPair

/-- An entire function periodic with respect to the lattice of `L` is constant. -/
theorem apply_eq_apply_of_periodic (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z l, l ∈ L.lattice → g (z + l) = g z) (z w : ℂ) : g z = g w :=
  hg.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice g hg.continuous hp).isBounded z w

/-- **L1 (elliptic Liouville).** A meromorphic `Λ`-periodic function `f : ℂ → ℂ` with no pole
(`0 ≤ meromorphicOrderAt f z` everywhere) is constant at every point where it is analytic: there is
a `c` with `f z = c` whenever `AnalyticAt ℂ f z`. (Removable singularities of `f` may have
arbitrary values, hence the analyticity hypothesis in the conclusion.) -/
theorem exists_eq_const_of_periodic (L : PeriodPair) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hp : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z)
    (hord : ∀ z, 0 ≤ meromorphicOrderAt f z) :
    ∃ c, ∀ z, AnalyticAt ℂ f z → f z = c := by
  set g := toMeromorphicNFOn f Set.univ with hgdef
  have hon : MeromorphicOn f Set.univ := fun z _ => hf z
  have hga : ∀ z, AnalyticAt ℂ g z := fun z => by
    have h1 := (hf z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1 (hord z)
    exact h1.congr (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hon (Set.mem_univ z)).symm
  have hgf : ∀ z, g =ᶠ[𝓝[≠] z] f := fun z =>
    hon.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)
  have hgp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z := by
    intro z l hl
    have hshift : Tendsto (fun w : ℂ => w + l) (𝓝[≠] z) (𝓝[≠] (z + l)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (((continuous_id.add continuous_const : Continuous fun w : ℂ => w + l)).tendsto z).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        simpa using hw
    have h1 : (fun w => g (w + l)) =ᶠ[𝓝[≠] z] fun w => f (w + l) := hshift.eventually (hgf (z + l))
    have h2 : (fun w => g (w + l)) =ᶠ[𝓝[≠] z] g := by
      filter_upwards [h1, hgf z] with w hw1 hw2
      rw [hw1, hp w l hl, hw2]
    have hc1 : ContinuousAt (fun w => g (w + l)) z :=
      ContinuousAt.comp (f := fun w : ℂ => w + l) (g := g) (hga (z + l)).continuousAt
        (continuous_id.add continuous_const).continuousAt
    exact ((hc1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hga z).continuousAt).1 h2).eq_of_nhds
  have hdiff : Differentiable ℂ g := fun z => (hga z).differentiableAt
  refine ⟨g 0, fun z hz => ?_⟩
  have hfg : f =ᶠ[𝓝[≠] z] g := (hgf z).symm
  rw [(hz.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hga z).continuousAt).1 hfg
    |>.eq_of_nhds]
  exact apply_eq_apply_of_periodic L hdiff hgp z 0

/-- `℘'` has a pole of order `3` at `0`. -/
theorem meromorphicOrderAt_derivWeierstrassP_zero (L : PeriodPair) :
    meromorphicOrderAt ℘'[L] 0 = ((-3 : ℤ) : WithTop ℤ) := by
  rw [← deriv_weierstrassP]
  refine meromorphicOrderAt_deriv (n := -3) (by norm_num) ?_
  simpa using L.order_weierstrassP 0 (zero_mem _)

/-- **L2.** `℘'` is not locally zero: it has no zero in a punctured neighbourhood of any point. -/
theorem eventually_derivWeierstrassP_ne_zero (L : PeriodPair) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0 := by
  have hon : MeromorphicOn ℘'[L] Set.univ := fun w _ => L.meromorphic_derivWeierstrassP w
  have h0 : meromorphicOrderAt ℘'[L] 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_derivWeierstrassP_zero]; exact WithTop.coe_ne_top
  have hz := hon.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ z) h0
  rcases (L.meromorphic_derivWeierstrassP z).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (meromorphicOrderAt_eq_top_iff.2 h) hz
  · exact h

/-- **L3.** `℘'' = 6 ℘² - g₂ / 2` off the lattice. -/
theorem deriv_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have hP : ∀ w, w ∉ L.lattice → HasDerivAt ℘[L] (℘'[L] w) w := fun w hw => by
    have := ((L.analyticOnNhd_weierstrassP w hw).differentiableAt).hasDerivAt
    rwa [deriv_weierstrassP] at this
  have hD : ∀ w, w ∉ L.lattice → HasDerivAt ℘'[L] (deriv ℘'[L] w) w := fun w hw =>
    ((L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt).hasDerivAt
  -- off the lattice, `℘' (6 ℘² - g₂/2 - ℘'') = 0`
  have key : ∀ w, w ∉ L.lattice →
      ℘'[L] w * (deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) = 0 := by
    intro w hw
    have hev : (fun x => ℘'[L] x ^ 2 - (4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)) =ᶠ[𝓝 w]
        fun _ => 0 := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with x hx
      rw [L.derivWeierstrassP_sq x hx, sub_self]
    have h1 := ((hD w hw).pow 2).sub
      (((((hP w hw).pow 3).const_mul 4).sub ((hP w hw).const_mul L.g₂)).sub_const L.g₃)
    have h2 : HasDerivAt (fun x => ℘'[L] x ^ 2 - (4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃))
        (↑2 * ℘'[L] w ^ (2 - 1) * deriv ℘'[L] w -
          (4 * (↑3 * ℘[L] w ^ (3 - 1) * ℘'[L] w) - L.g₂ * ℘'[L] w)) w := h1
    have h3 := h2.deriv
    rw [hev.deriv_eq] at h3
    simp at h3
    linear_combination (-1 / 2 : ℂ) * h3
  have hcont : ContinuousAt (fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) z := by
    have h1 := ((L.analyticOnNhd_derivWeierstrassP z hz).deriv).continuousAt
    have h2 := (L.analyticOnNhd_weierstrassP z hz).continuousAt
    fun_prop
  have hev : ∀ᶠ w in 𝓝[≠] z, deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) = 0 := by
    filter_upwards [eventually_derivWeierstrassP_ne_zero L z,
      mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)] with w hw hw'
    exact (mul_eq_zero.1 (key w hw')).resolve_left hw
  have := hcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (g := fun _ => (0 : ℂ))
    continuousAt_const |>.1 hev
  exact sub_eq_zero.1 this.eq_of_nhds

end WeakBSD32a
