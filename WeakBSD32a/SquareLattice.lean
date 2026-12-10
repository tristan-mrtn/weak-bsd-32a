/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
import Mathlib

/-!
# The square lattice `ϖ ℤ[i]`

§1 of `docs/twist-central-value.md`. We need a real `ϖ > 0` such that the Weierstrass function
of `ϖ ℤ[i]` satisfies `℘'² = 4℘³ - 4℘`, i.e. `g₂ = 4` and `g₃ = 0`.

`ϖ` is *defined* by this normalisation: `ϖ⁴ = 15 G₄(ℤ[i])`, which makes sense because
`G₄(ℤ[i]) > 0`. That follows from the `q`-expansion of the Eisenstein series at `τ = i`
(Mathlib's `tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow`):
`G₄(ℤ[i]) = 2ζ(4) + (16π⁴/3) ∑ σ₃(n) e^{-2πn}`.
Classically `ϖ = Γ(1/4)² / (2√(2π)) = 2.622…`, the lemniscate constant; this is checked
numerically (`scripts/`) but not needed here.

* `G_eq_of_mul`, `weierstrassP_mul`: if `l ↦ c l` maps the lattice of `L` onto that of `L'`, then
  `G_n(L') = c⁻ⁿ G_n(L)` and `℘_{L'}(c z) = c⁻² ℘_L(z)`;
* `g₂_squareLattice : g₂ = 4`, `g₃_squareLattice : g₃ = 0`;
* `weierstrassP_I_mul : ℘(i z) = -℘(z)`.
-/

open Complex
open scoped PeriodPair ArithmeticFunction.sigma

namespace WeakBSD32a.TwistCentralValue

/-! ### Multiplying a lattice by a constant -/

section Scaling

variable {L L' : PeriodPair} {c : ℂ}

/-- Multiplication by `c`, from the lattice of `L` onto that of `L'`. -/
noncomputable def mulEquiv (hc : c ≠ 0) (h : ∀ x, x ∈ L'.lattice ↔ c⁻¹ * x ∈ L.lattice) :
    L.lattice ≃ L'.lattice where
  toFun l := ⟨c * l, (h _).2 (by simp [hc])⟩
  invFun x := ⟨c⁻¹ * x, (h x).1 x.2⟩
  left_inv l := by ext; simp [hc]
  right_inv x := by ext; simp [hc]

theorem G_eq_of_mul (hc : c ≠ 0) (h : ∀ x, x ∈ L'.lattice ↔ c⁻¹ * x ∈ L.lattice) (n : ℕ) :
    L'.G n = (c ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (mulEquiv hc h).tsum_eq, ← tsum_mul_left]
  congr 1
  ext l
  simp [mulEquiv, mul_pow]
  ring

theorem weierstrassP_mul (hc : c ≠ 0) (h : ∀ x, x ∈ L'.lattice ↔ c⁻¹ * x ∈ L.lattice) (z : ℂ) :
    ℘[L'] (c * z) = (c ^ 2)⁻¹ * ℘[L] z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (mulEquiv hc h).tsum_eq,
    ← tsum_mul_left]
  congr 1
  ext l
  simp only [mulEquiv, Equiv.coe_fn_mk, ← mul_sub, mul_pow, one_div, mul_inv]

end Scaling

/-! ### The lattice `ℤ[i]` and `G₄(ℤ[i]) > 0` -/

/-- The lattice `ℤ + ℤ i`. -/
noncomputable def unitSquare : PeriodPair where
  ω₁ := 1
  ω₂ := I
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have hre := congrArg re h
    have him := congrArg im h
    simp at hre him
    exact ⟨hre, him⟩

theorem mem_unitSquare_iff_I (x : ℂ) :
    x ∈ unitSquare.lattice ↔ I⁻¹ * x ∈ unitSquare.lattice := by
  simp only [PeriodPair.mem_lattice, unitSquare]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, -m, ?_⟩
    push_cast
    rw [inv_I]
    linear_combination (n : ℂ) * I_sq
  · rintro ⟨m, n, e⟩
    refine ⟨-n, m, ?_⟩
    rw [inv_I] at e
    push_cast
    linear_combination I * e - (n + x) * I_sq

/-- The `q`-expansion of `G₄(ℤ[i])`. -/
theorem G_four_unitSquare :
    unitSquare.G 4 = ((2 * (Real.pi ^ 4 / 90) + 2 * (16 * Real.pi ^ 4 / 6) *
      ∑' n : ℕ+, (σ 3 n : ℝ) * Real.exp (-2 * Real.pi) ^ (n : ℕ) : ℝ) : ℂ) := by
  have hsum : unitSquare.G 4 = ∑' v : Fin 2 → ℤ,
      EisensteinSeries.eisSummand 4 v UpperHalfPlane.I := by
    rw [PeriodPair.G, ← unitSquare.latticeEquivProd.symm.toEquiv.tsum_eq,
      ← ((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).tsum_eq]
    congr 1
    ext v
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, PeriodPair.latticeEquiv_symm_apply,
      EisensteinSeries.eisSummand]
    simp [unitSquare]
    ring_nf
  have hq := tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow (k := 4) (by norm_num) (by decide)
    UpperHalfPlane.I
  push_cast at hq
  rw [hsum, hq]
  have hexp : cexp (2 * Real.pi * I * I) = cexp (-2 * Real.pi) := by
    congr 1
    linear_combination 2 * (Real.pi : ℂ) * I_sq
  push_cast
  rw [hexp, riemannZeta_four]
  norm_num [Nat.factorial]
  left
  rw [mul_pow, I_pow_four]
  ring

/-- `G₄(ℤ[i])`, a positive real number. -/
noncomputable def G4 : ℝ :=
  2 * (Real.pi ^ 4 / 90) + 2 * (16 * Real.pi ^ 4 / 6) *
    ∑' n : ℕ+, (σ 3 n : ℝ) * Real.exp (-2 * Real.pi) ^ (n : ℕ)

theorem G4_pos : 0 < G4 := by
  have : 0 ≤ ∑' n : ℕ+, (σ 3 n : ℝ) * Real.exp (-2 * Real.pi) ^ (n : ℕ) :=
    tsum_nonneg fun n => by positivity
  have := Real.pi_pos
  unfold G4
  positivity

/-! ### `ϖ` and the lattice `ϖ ℤ[i]` -/

/-- The real period `ϖ = (15 G₄(ℤ[i]))^{1/4}` (`= Γ(1/4)² / (2√(2π)) = 2.622…`). -/
noncomputable def varpi : ℝ := (15 * G4) ^ (4⁻¹ : ℝ)

theorem varpi_pos : 0 < varpi := Real.rpow_pos_of_pos (by linarith [G4_pos]) _

theorem varpi_pow_four : varpi ^ 4 = 15 * G4 := by
  unfold varpi
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [G4_pos])]
  norm_num

/-- The square lattice `ϖ ℤ + ϖ i ℤ`. -/
noncomputable def squareLattice : PeriodPair where
  ω₁ := varpi
  ω₂ := varpi * I
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h0 := varpi_pos.ne'
    have hre := congrArg re h
    have him := congrArg im h
    simp at hre him
    exact ⟨hre.resolve_right h0, him.resolve_right h0⟩

theorem varpi_ne_zero : (varpi : ℂ) ≠ 0 := ofReal_ne_zero.2 varpi_pos.ne'

theorem mem_squareLattice (x : ℂ) :
    x ∈ squareLattice.lattice ↔ (varpi : ℂ)⁻¹ * x ∈ unitSquare.lattice := by
  simp only [PeriodPair.mem_lattice, squareLattice, unitSquare]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by rw [eq_inv_mul_iff_mul_eq₀ varpi_ne_zero]; ring⟩
  · rintro ⟨m, n, e⟩
    exact ⟨m, n, by rw [← mul_inv_cancel_left₀ varpi_ne_zero x, ← e]; ring⟩

theorem mem_squareLattice_iff_I (x : ℂ) :
    x ∈ squareLattice.lattice ↔ I⁻¹ * x ∈ squareLattice.lattice := by
  rw [mem_squareLattice, mem_squareLattice, mem_unitSquare_iff_I, mul_left_comm]

/-! ### `g₂ = 4`, `g₃ = 0`, `℘(iz) = -℘(z)` -/

theorem g₂_squareLattice : squareLattice.g₂ = 4 := by
  have h4 : ((varpi : ℂ) ^ 4) = 15 * G4 := by exact_mod_cast varpi_pow_four
  have hG : (G4 : ℂ) ≠ 0 := ofReal_ne_zero.2 G4_pos.ne'
  rw [PeriodPair.g₂, G_eq_of_mul varpi_ne_zero mem_squareLattice, h4, G_four_unitSquare]
  change 60 * ((15 * (G4 : ℂ))⁻¹ * (G4 : ℂ)) = 4
  field_simp
  norm_num

theorem G_six_unitSquare : unitSquare.G 6 = 0 := by
  have h := G_eq_of_mul I_ne_zero mem_unitSquare_iff_I 6
  have hI : (I ^ 6)⁻¹ = (-1 : ℂ) := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, I_sq]; norm_num
  rw [hI] at h
  linear_combination h / 2

theorem g₃_squareLattice : squareLattice.g₃ = 0 := by
  rw [PeriodPair.g₃, G_eq_of_mul varpi_ne_zero mem_squareLattice, G_six_unitSquare]
  simp

theorem weierstrassP_I_mul (z : ℂ) : ℘[squareLattice] (I * z) = -℘[squareLattice] z := by
  rw [weierstrassP_mul I_ne_zero mem_squareLattice_iff_I, I_sq]
  simp

/-! ### `℘` is real on the real axis -/

section Real

open ComplexConjugate Filter Set Topology

theorem conj_mem_squareLattice {x : ℂ} (hx : x ∈ squareLattice.lattice) :
    conj x ∈ squareLattice.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨m, -n, ?_⟩
  simp [squareLattice]

/-- Complex conjugation, on the lattice. -/
noncomputable def conjEquiv : squareLattice.lattice ≃ squareLattice.lattice where
  toFun l := ⟨conj l, conj_mem_squareLattice l.2⟩
  invFun l := ⟨conj l, conj_mem_squareLattice l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

theorem weierstrassP_conj (z : ℂ) : ℘[squareLattice] (conj z) = conj (℘[squareLattice] z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, Complex.conj_tsum, ← conjEquiv.tsum_eq]
  congr 1
  ext l
  simp [conjEquiv]

theorem derivWeierstrassP_conj (z : ℂ) :
    ℘'[squareLattice] (conj z) = conj (℘'[squareLattice] z) := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, map_neg, Complex.conj_tsum,
    ← conjEquiv.tsum_eq]
  congr 2
  ext l
  simp [conjEquiv, map_ofNat]

theorem weierstrassP_ofReal (t : ℝ) : (((℘[squareLattice] t).re : ℝ) : ℂ) = ℘[squareLattice] t :=
  Complex.conj_eq_iff_re.1 (by rw [← weierstrassP_conj, conj_ofReal])

theorem derivWeierstrassP_ofReal (t : ℝ) :
    (((℘'[squareLattice] t).re : ℝ) : ℂ) = ℘'[squareLattice] t :=
  Complex.conj_eq_iff_re.1 (by rw [← derivWeierstrassP_conj, conj_ofReal])

/-- The only lattice points on `(0, ϖ)`: none. -/
theorem ofReal_notMem_squareLattice {t : ℝ} (h0 : 0 < t) (h1 : t < varpi) :
    (t : ℂ) ∉ squareLattice.lattice := by
  intro h
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 h
  have hre := congrArg re e
  simp [squareLattice] at hre
  have hv := varpi_pos
  have h2 : (0 : ℝ) < m := by nlinarith
  have h3 : (m : ℝ) < 1 := by nlinarith
  have : (0 : ℤ) < m := by exact_mod_cast h2
  have : m < (1 : ℤ) := by exact_mod_cast h3
  omega

/-- On `(0, ϖ)`, `℘ ∉ (0, 1)`, because `℘'² = 4℘(℘² - 1) ≥ 0` there. -/
theorem weierstrassP_re_notMem_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < varpi) :
    (℘[squareLattice] t).re ∉ Ioo (0 : ℝ) 1 := by
  rintro ⟨ha, hb⟩
  have hode := squareLattice.derivWeierstrassP_sq t (ofReal_notMem_squareLattice h0 h1)
  rw [g₂_squareLattice, g₃_squareLattice, sub_zero, ← weierstrassP_ofReal,
    ← derivWeierstrassP_ofReal] at hode
  have : (℘'[squareLattice] t).re ^ 2 =
      4 * (℘[squareLattice] t).re ^ 3 - 4 * (℘[squareLattice] t).re := by
    exact_mod_cast hode
  have h2 : 0 < 1 - (℘[squareLattice] t).re ^ 2 := by nlinarith
  nlinarith [sq_nonneg (℘'[squareLattice] t).re, mul_pos ha h2]

/-- `℘(t) → +∞` as `t → 0⁺`. -/
theorem tendsto_weierstrassP_re :
    Tendsto (fun t : ℝ => (℘[squareLattice] t).re) (𝓝[>] 0) atTop := by
  have hcont : ContinuousAt (squareLattice.weierstrassPExcept 0) 0 :=
    (squareLattice.analyticAt_weierstrassPExcept 0).continuousAt
  have hlim : Tendsto (fun t : ℝ => (squareLattice.weierstrassPExcept 0 t).re) (𝓝[>] 0)
      (𝓝 (squareLattice.weierstrassPExcept 0 0).re) := by
    refine (Complex.continuous_re.continuousAt.comp ?_).tendsto.mono_left nhdsWithin_le_nhds
    have h0 : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    exact ContinuousAt.comp (g := squareLattice.weierstrassPExcept 0) (by simpa using hcont) h0
  have hinv : Tendsto (fun t : ℝ => t⁻¹ ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  refine (hinv.atTop_add hlim).congr fun t => ?_
  have := squareLattice.weierstrassPExcept_add 0 t
  simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero] at this
  rw [← this, add_re, add_comm]
  congr 1
  rw [one_div, ← ofReal_pow, ← ofReal_inv, ofReal_re, inv_pow]

theorem derivWeierstrassP_half : ℘'[squareLattice] (varpi / 2) = 0 := by
  have h := squareLattice.derivWeierstrassP_add_coe (-(varpi / 2))
    ⟨squareLattice.ω₁, squareLattice.ω₁_mem_lattice⟩
  rw [squareLattice.derivWeierstrassP_neg] at h
  have : -((varpi : ℂ) / 2) + squareLattice.ω₁ = varpi / 2 := by
    simp only [squareLattice]; ring
  rw [this] at h
  linear_combination h / 2

/-- `℘(ϖ/2) = 1` (§1.2). -/
theorem weierstrassP_half : ℘[squareLattice] (varpi / 2) = 1 := by
  have hv := varpi_pos
  have hnot : (varpi : ℂ) / 2 ∉ squareLattice.lattice := squareLattice.ω₁_div_two_notMem_lattice
  have hode := squareLattice.derivWeierstrassP_sq _ hnot
  rw [derivWeierstrassP_half, g₂_squareLattice, g₃_squareLattice, sub_zero] at hode
  have hr : ((varpi / 2 : ℝ) : ℂ) = (varpi : ℂ) / 2 := by push_cast; ring
  set e := (℘[squareLattice] ((varpi / 2 : ℝ) : ℂ)).re with he
  have he' : (e : ℂ) = ℘[squareLattice] ((varpi : ℂ) / 2) := by rw [he, weierstrassP_ofReal, hr]
  rw [← he'] at hode ⊢
  have hroot : e * (e - 1) * (e + 1) = 0 := by
    have : ((0 : ℝ) : ℂ) = ((4 * e ^ 3 - 4 * e : ℝ) : ℂ) := by push_cast; rw [← hode]; ring
    have : (0 : ℝ) = 4 * e ^ 3 - 4 * e := by exact_mod_cast this
    linear_combination -this / 4
  -- `e ≤ 0` is impossible: `℘` would take the value `1/2` between `t₀` and `ϖ/2`
  by_contra hne
  have hle : e ≤ 0 := by
    rcases mul_eq_zero.1 hroot with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h.le
      · exact absurd (by linarith : e = 1) (fun h' => hne (by rw [h']; simp))
    · linarith
  obtain ⟨t₀, ht₀, ht₀'⟩ := ((tendsto_weierstrassP_re.eventually (eventually_ge_atTop 1)).and
    (Ioo_mem_nhdsGT (half_pos hv))).exists
  have hcont : ContinuousOn (fun t : ℝ => (℘[squareLattice] t).re) (Icc t₀ (varpi / 2)) := by
    refine Complex.continuous_re.comp_continuousOn
      (squareLattice.differentiableOn_weierstrassP.continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun t ht => ?_)
    exact ofReal_notMem_squareLattice (by linarith [ht.1, ht₀'.1]) (by linarith [ht.2])
  obtain ⟨c, hc, hc'⟩ := intermediate_value_Icc' ht₀'.2.le hcont
    (show (1 / 2 : ℝ) ∈ Icc e (℘[squareLattice] (t₀ : ℂ)).re from
      ⟨by linarith, by linarith⟩)
  simp only at hc'
  exact weierstrassP_re_notMem_Ioo (t := c) (by linarith [hc.1, ht₀'.1]) (by linarith [hc.2])
    (by rw [hc']; norm_num)

end Real

end WeakBSD32a.TwistCentralValue
