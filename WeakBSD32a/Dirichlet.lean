/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import WeakBSD32a.FEPair

/-!
# The Dirichlet series

Expanding the product of the two theta series gives `F t = ½ ∑ₙ aₙ exp (-2πnt)`, and then,
for `Re s` large, `Λ s = ½ (2π)^(-s) Γ(s) ∑ₙ aₙ n^(-s)`.
-/

open HurwitzZeta Complex

namespace WeakBSD32a

theorem hasSum_F {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (coeff n : ℝ) / 2 * Real.exp (-2 * Real.pi * n * t)) (F t) := by
  sorry

theorem completedL_eq_LSeries {s : ℂ} (hs : 3 < s.re) :
    completedL s = (2 * Real.pi : ℂ) ^ (-s) * Gamma s / 2 *
      LSeries (fun n => (coeff n : ℂ)) s := by
  sorry

end WeakBSD32a
