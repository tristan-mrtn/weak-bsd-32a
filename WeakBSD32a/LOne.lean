/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import WeakBSD32a.FEPair
import WeakBSD32a.Positivity

/-!
# Non-vanishing at `s = 1`

`Λ 1 = ∫₀^∞ F t dt`, and `F > 0`, so `Λ 1 ≠ 0`. No numerical computation is needed.
-/

open MeasureTheory Set

namespace WeakBSD32a

theorem completedL_one_pos : 0 < (completedL 1).re ∧ (completedL 1).im = 0 := by
  sorry

theorem completedL_one_ne_zero : completedL 1 ≠ 0 := fun h => by
  simpa [h] using completedL_one_pos.1

end WeakBSD32a
