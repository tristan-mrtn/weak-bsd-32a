/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import WeakBSD32a.Basic

/-!
# Positivity of the kernel

`F t > 0` for `t > 0`. The factor `evenKernel (1/2)` is a sum of positive terms. The factor
`oddKernel (1/4) x = ∑ₖ (-1)ᵏ (2k+1)/4 · exp (-π (2k+1)² x / 16)` is an alternating series,
whose terms decrease when `x ≥ 1`; for `x < 1`, the functional equation
`oddKernel (1/4) x = x ^ (-3/2) * sinKernel (1/4) (1/x)` gives another alternating series,
`sinKernel (1/4) y = 2 ∑ₖ (-1)ᵏ (2k+1) exp (-π (2k+1)² y)`, whose terms decrease when `y ≥ 1`.
-/

open HurwitzZeta

namespace WeakBSD32a

theorem evenKernel_half_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x := by
  sorry

theorem oddKernel_quarter_pos {x : ℝ} (hx : 0 < x) :
    0 < oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  sorry

theorem F_pos {t : ℝ} (ht : 0 < t) : 0 < F t :=
  mul_pos (oddKernel_quarter_pos (by positivity)) (evenKernel_half_pos (by positivity))

end WeakBSD32a
