/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import Mathlib

/-!
# Descent by `2`-isogeny on `y² = x³ - p²x`, `p ≡ 3 (mod 8)`

Every rational point of `E : y² = x³ - p²x` has `y = 0` (`eq_zero_of_sq_eq`). The paper proof is
`docs/descent.md` (§ numbers below refer to it): a Fermat-style infinite descent on the denominator
of `x`, through the `2`-isogeny `E → E' : Y² = X³ + 4p²X` and back. There is no group law and no
heights; everything is explicit rational maps.

* `S p`: the `x` with `x³ - p²x` a nonzero square; `S' p`: the `X` with `X³ + 4p²X` one.
* `φ p x = (x² - p²)/x` and `ψ p X = (X² + 4p²)/(4X)`, the isogenies on `x`-coordinates.
-/

namespace WeakBSD32a.Descent

variable (p : ℕ)

/-- `x`-coordinates of the points of `y² = x³ - p²x` with `y ≠ 0`. -/
def S : Set ℚ := {x | ∃ y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x}

/-- `X`-coordinates of the points of `Y² = X³ + 4p²X` with `Y ≠ 0`. -/
def S' : Set ℚ := {X | ∃ Y : ℚ, Y ≠ 0 ∧ Y ^ 2 = X ^ 3 + 4 * (p : ℚ) ^ 2 * X}

/-- The isogeny `E → E'` on `x`-coordinates. -/
def φ (x : ℚ) : ℚ := (x ^ 2 - (p : ℚ) ^ 2) / x

/-- The dual isogeny `E' → E` on `x`-coordinates. -/
def ψ (X : ℚ) : ℚ := (X ^ 2 + 4 * (p : ℚ) ^ 2) / (4 * X)

variable {p}

/-! ### §1: translations by the `2`-torsion -/

section Translations

variable {x : ℚ} (hp : p ≠ 0)
include hp

theorem ne_zero_of_mem_S (hx : x ∈ S p) : x ≠ 0 := by
  rintro rfl
  obtain ⟨y, hy, e⟩ := hx
  exact hy (by simpa using e)

theorem sub_ne_zero_of_mem_S (hx : x ∈ S p) : x - p ≠ 0 := by
  intro h
  obtain ⟨y, hy, e⟩ := hx
  have : x = p := by linear_combination h
  subst this
  exact hy (pow_eq_zero_iff two_ne_zero |>.1 (by rw [e]; ring))

theorem add_ne_zero_of_mem_S (hx : x ∈ S p) : x + p ≠ 0 := by
  intro h
  obtain ⟨y, hy, e⟩ := hx
  have : x = -p := by linear_combination h
  subst this
  exact hy (pow_eq_zero_iff two_ne_zero |>.1 (by rw [e]; ring))

theorem τ₀_mem_S (hx : x ∈ S p) : -(p : ℚ) ^ 2 / x ∈ S p := by
  have h0 := ne_zero_of_mem_S hp hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨p ^ 2 * y / x ^ 2, by positivity, ?_⟩
  rw [show ((p : ℚ) ^ 2 * y / x ^ 2) ^ 2 = p ^ 4 / x ^ 4 * y ^ 2 by ring, e]
  field_simp
  ring

theorem τ₁_mem_S (hx : x ∈ S p) : p * (x + p) / (x - p) ∈ S p := by
  have h0 := ne_zero_of_mem_S hp hx
  have h1 := sub_ne_zero_of_mem_S hp hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨-2 * p ^ 2 * y / (x - p) ^ 2, by simp [hy, hp', h1], ?_⟩
  rw [div_pow, mul_pow, e]
  field_simp
  ring

theorem τ₂_mem_S (hx : x ∈ S p) : -p * (x - p) / (x + p) ∈ S p := by
  have h0 := ne_zero_of_mem_S hp hx
  have h1 := add_ne_zero_of_mem_S hp hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨2 * p ^ 2 * y / (x + p) ^ 2, by simp [hy, hp', h1], ?_⟩
  rw [div_pow, mul_pow, e]
  field_simp
  ring

theorem φ_τ₀ (hx : x ∈ S p) : φ p (-(p : ℚ) ^ 2 / x) = φ p x := by
  have h0 := ne_zero_of_mem_S hp hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  unfold φ
  field_simp
  ring

theorem φ_τ₁ (hx : x ∈ S p) : φ p (p * (x + p) / (x - p)) = 4 * (p : ℚ) ^ 2 / φ p x := by
  have h0 := ne_zero_of_mem_S hp hx
  have h1 := sub_ne_zero_of_mem_S hp hx
  have h2 := add_ne_zero_of_mem_S hp hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h4 : x ^ 2 - (p : ℚ) ^ 2 ≠ 0 := by
    rw [show x ^ 2 - (p : ℚ) ^ 2 = (x - p) * (x + p) by ring]; exact mul_ne_zero h1 h2
  unfold φ
  rw [eq_div_iff (div_ne_zero h4 h0)]
  field_simp
  ring

theorem φ_τ₂ (hx : x ∈ S p) : φ p (-p * (x - p) / (x + p)) = 4 * (p : ℚ) ^ 2 / φ p x := by
  have h0 := ne_zero_of_mem_S hp hx
  have h1 := sub_ne_zero_of_mem_S hp hx
  have h2 := add_ne_zero_of_mem_S hp hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h4 : x ^ 2 - (p : ℚ) ^ 2 ≠ 0 := by
    rw [show x ^ 2 - (p : ℚ) ^ 2 = (x - p) * (x + p) by ring]; exact mul_ne_zero h1 h2
  unfold φ
  rw [eq_div_iff (div_ne_zero h4 h0)]
  field_simp
  ring

end Translations

/-! ### §2–3: square classes -/

/-- §2: the square class of `x ∈ S` is `1`, `-1`, `p` or `-p`. -/
theorem sq_class_of_mem_S (hp : p.Prime) {x : ℚ} (hx : x ∈ S p) :
    ∃ z : ℚ, x = z ^ 2 ∨ x = -z ^ 2 ∨ x = p * z ^ 2 ∨ x = -p * z ^ 2 := by
  sorry

/-- §3: every `X ∈ S'` is a square. This is where `p ≡ 3 (mod 8)` is used. -/
theorem isSquare_of_mem_S' (hp : p.Prime) (h8 : p % 8 = 3) {X : ℚ} (hX : X ∈ S' p) :
    IsSquare X := by
  sorry

/-- Corollary of §2: some translate of `x ∈ S` is a square in `S`, and its image under `φ` is
`φ x` or `4p²/φ x`. -/
theorem exists_sq_translate (hp : p.Prime) {x : ℚ} (hx : x ∈ S p) :
    ∃ x' ∈ S p, IsSquare x' ∧ (φ p x' = φ p x ∨ φ p x' = 4 * (p : ℚ) ^ 2 / φ p x) := by
  have hp0 := hp.ne_zero
  have h0 := ne_zero_of_mem_S hp0 hx
  have h1 := sub_ne_zero_of_mem_S hp0 hx
  have h2 := add_ne_zero_of_mem_S hp0 hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp0
  obtain ⟨y, hy, e⟩ := id hx
  obtain ⟨z, hz | hz | hz | hz⟩ := sq_class_of_mem_S hp hx
  · exact ⟨x, hx, ⟨z, by rw [hz]; ring⟩, Or.inl rfl⟩
  · refine ⟨_, τ₀_mem_S hp0 hx, ⟨p / z, ?_⟩, Or.inl (φ_τ₀ hp0 hx)⟩
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact h0 hz
    rw [hz]; field_simp
  · refine ⟨_, τ₁_mem_S hp0 hx, ⟨p * z * y / (x * (x - p)), ?_⟩, Or.inr (φ_τ₁ hp0 hx)⟩
    field_simp
    rw [e, hz]
    ring
  · refine ⟨_, τ₂_mem_S hp0 hx, ⟨p * z * y / (x * (x + p)), ?_⟩, Or.inr (φ_τ₂ hp0 hx)⟩
    field_simp
    rw [e, hz]
    ring

/-! ### §4: lifting along the isogenies -/

/-- §4a: a square `x ∈ S` is `ψ X` for some `X ∈ S'`. -/
theorem exists_ψ_eq (hp : p ≠ 0) {x : ℚ} (hx : x ∈ S p) (hsq : IsSquare x) :
    ∃ X ∈ S' p, ψ p X = x := by
  obtain ⟨u, rfl⟩ := hsq
  have h0 := ne_zero_of_mem_S hp hx
  have hu : u ≠ 0 := by rintro rfl; simp at h0
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨y, hy, e⟩ := hx
  set v := y / u
  have hv : v ^ 2 = u ^ 4 - p ^ 2 := by
    simp only [v]; rw [div_pow, e]; field_simp
  have hX : 2 * (u ^ 2 + v) ≠ 0 := by
    intro h
    have : v = -u ^ 2 := by linear_combination h / 2
    rw [this] at hv
    exact hp' (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hv))
  have key : (2 * (u ^ 2 + v)) ^ 2 + 4 * p ^ 2 = 4 * u ^ 2 * (2 * (u ^ 2 + v)) := by
    linear_combination 4 * hv
  refine ⟨2 * (u ^ 2 + v), ⟨2 * u * (2 * (u ^ 2 + v)), by simp [hu, hX], ?_⟩, ?_⟩
  · linear_combination (-(2 * (u ^ 2 + v))) * key
  · have hv0 : u ^ 2 + v ≠ 0 := fun h => hX (by rw [h]; ring)
    unfold ψ
    rw [key]
    field_simp

/-- §4b: `X ↦ 4p²/X` preserves `S'` and `ψ`. -/
theorem inv_mem_S' (hp : p ≠ 0) {X : ℚ} (hX : X ∈ S' p) :
    4 * (p : ℚ) ^ 2 / X ∈ S' p ∧ ψ p (4 * (p : ℚ) ^ 2 / X) = ψ p X := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨Y, hY, e⟩ := hX
  have h0 : X ≠ 0 := by rintro rfl; exact hY (by simpa using e)
  refine ⟨⟨4 * p ^ 2 * Y / X ^ 2, by simp [hY, hp', h0], ?_⟩, ?_⟩
  · rw [show (4 * (p : ℚ) ^ 2 * Y / X ^ 2) ^ 2 = 16 * p ^ 4 / X ^ 4 * Y ^ 2 by ring, e]
    field_simp
    ring
  · unfold ψ
    field_simp
    ring

/-- §4c: a square `X ∈ S'` is `φ x` for some `x ∈ S`. -/
theorem exists_φ_eq (hp : p ≠ 0) {X : ℚ} (hX : X ∈ S' p) (hsq : IsSquare X) :
    ∃ x ∈ S p, φ p x = X := by
  obtain ⟨t, rfl⟩ := hsq
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨Y, hY, e⟩ := hX
  have ht : t ≠ 0 := by rintro rfl; exact hY (by simpa using e)
  set x := (t * t + Y / t) / 2
  have key : x ^ 2 - t * t * x = p ^ 2 := by
    simp only [x]
    rw [show ((t * t + Y / t) / 2) ^ 2 - t * t * ((t * t + Y / t) / 2) =
      (Y ^ 2 / t ^ 2 - t ^ 4) / 4 by ring, e]
    field_simp
    ring
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at key
    exact hp' (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -key))
  refine ⟨x, ⟨t * x, by simp [ht, hx0], ?_⟩, ?_⟩
  · linear_combination (-x) * key
  · unfold φ
    rw [div_eq_iff hx0]
    linear_combination key

/-! ### §5: denominators -/

/-- §5a: `den x ≤ den (φ x)`. -/
theorem den_le_den_φ (x : ℚ) (hx : x ≠ 0) : x.den ≤ (φ p x).den := by
  sorry

/-- §5b: `den X < den (ψ X)` for a square `X ∈ S'`. -/
theorem den_lt_den_ψ (hp : p.Prime) (hp2 : p ≠ 2) {X : ℚ} (hX : X ∈ S' p) (hsq : IsSquare X) :
    X.den < (ψ p X).den := by
  sorry

/-! ### §6: the descent -/

/-- **Descent.** For `p ≡ 3 (mod 8)` prime, `x³ - p²x` is never a nonzero rational square. -/
theorem S_eq_empty (hp : p.Prime) (h8 : p % 8 = 3) : S p = ∅ := by
  have hp0 := hp.ne_zero
  have hp2 : p ≠ 2 := by omega
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hex : ∃ n, ∃ x ∈ S p, IsSquare x ∧ x.den = n := by
    obtain ⟨x, hx, hsq, -⟩ := exists_sq_translate hp hx₀
    exact ⟨_, x, hx, hsq, rfl⟩
  classical
  obtain ⟨x, hx, hsq, hn⟩ := Nat.find_spec hex
  -- 1. `x = ψ X`, and `X`, `X' = 4p²/X` are squares of `S'` with smaller denominators
  obtain ⟨X, hX, rfl⟩ := exists_ψ_eq hp0 hx hsq
  have hXsq := isSquare_of_mem_S' hp h8 hX
  obtain ⟨hX', hψ'⟩ := inv_mem_S' hp0 hX
  have hX'sq := isSquare_of_mem_S' hp h8 hX'
  have hlt := den_lt_den_ψ hp hp2 hX hXsq
  have hlt' := den_lt_den_ψ hp hp2 hX' hX'sq
  rw [hψ'] at hlt'
  -- 2. `X = φ x₁`
  obtain ⟨x₁, hx₁, hφ₁⟩ := exists_φ_eq hp0 hX hXsq
  -- 3. a square translate `x₂` of `x₁`
  obtain ⟨x₂, hx₂, hsq₂, hφ₂⟩ := exists_sq_translate hp hx₁
  -- 4. `den x₂ ≤ den (φ x₂) < den x`
  have hle := den_le_den_φ (p := p) x₂ (ne_zero_of_mem_S hp0 hx₂)
  have hmin := Nat.find_min' hex ⟨x₂, hx₂, hsq₂, rfl⟩
  rw [hφ₁] at hφ₂
  rcases hφ₂ with h | h <;> rw [h] at hle <;> omega

/-- Every rational point of `y² = x³ - p²x` has `y = 0`. -/
theorem eq_zero_of_sq_eq (hp : p.Prime) (h8 : p % 8 = 3) {x y : ℚ}
    (h : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x) : y = 0 := by
  by_contra hy
  have : x ∈ S p := ⟨y, hy, h⟩
  rw [S_eq_empty hp h8] at this
  exact this

end WeakBSD32a.Descent
