# Integrality and parity of the central value `√p · L(E_p, 1) / ϖ`

Sources: M. J. Razar, *The non-vanishing of L(1) for certain elliptic curves with no first
descents*, Amer. J. Math. 96 (1974), §§II–IV (equation numbers `(R x.y)` below refer to it);
B. J. Birch and H. P. F. Swinnerton-Dyer, *Notes on elliptic curves II*, Crelle 218 (1965), §§3–4
(cited `[BSD]`, **not available while writing this note**: the integrality argument of §4
below is a reconstruction and must be checked against [BSD §4]).

## 0. Statement

Let `E : y² = x³ − x` (LMFDB 32.a3) and, for a prime `p ≡ 3 (mod 4)`,
`E_p : y² = x³ − p²x` (the quadratic twist of `E` by `ℚ(√p)`).
Let `ϖ = Γ(1/4)² / (2√(2π)) = 2.62205755…` (the lemniscate constant). In Lean, `ϖ` is *defined* by `ϖ⁴ = 15 G₄(ℤ[i])` (so that `g₂ = 4`), with `G₄(ℤ[i]) > 0` read off the `q`-expansion at `τ = i`; the Γ formula is a numerically checked remark and is never used.

> **Theorem.** `S_p := √p · L(E_p, 1) / ϖ` is a rational integer, and `S_p ≡ (p+1)/4 (mod 2)`.

So `S_p` is odd for `p ≡ 3 (mod 8)` and even for `p ≡ 7 (mod 8)`.

Remarks on the statement.

* `β = ϖ` is the normalisation that makes the lemma true; it is Razar's `ω` (R 1.6):
  `S_p = σ(p²)` with `σ(D) = D^{1/4} L_D(1)/ω`. Numerically `S_3 = S_11 = S_19 = S_59 = 1`,
  `S_43 = 9`.
* For `p ≡ 7 (mod 8)` in fact `S_p = 0` (root number `−1`, Birch–Stephens, R Thm 2(i)(ii)).
  The proof below does not need this: it proves evenness directly.
* Razar's Thm 1(iii) only covers `p ≡ 3 (mod 8)`, and only says `L/ω` is a 2-adic unit.
  Integrality is [BSD §4]. The `p ≡ 7 (mod 8)` half uses Razar's estimate (R 4.11), which he
  states but does not use for `D = p²`. Sections 4–5 below put the two halves together.

## 1. Analytic set-up

**1.1 Lattice and ℘.** `Λ = ϖ ℤ[i]`. `℘ = ℘(·; Λ)` satisfies `℘'² = 4℘³ − 4℘`
(`g₂ = 4`, `g₃ = 0`). This is the *definition* of `ϖ`: `g₂(ℤ[i]) · ϖ⁻⁴ = 4`, and `g₃ = 0`
because `Λ = iΛ`. Consequences of `iΛ = Λ`:

* `℘(iz) = −℘(z)`, `℘'(iz) = i ℘'(z)`; `℘` is even and `Λ`-periodic.
* `℘(ϖz)` is real for real `z`, and positive (R p.112: Laurent coefficients are real and the
  only zero of `℘` in the fundamental domain is `(1+i)ϖ/2`).

**1.2 Division values** (R p.112).

* `℘(ϖ/2)` is a root of `4x³ − 4x` (half period, `℘' = 0`), real and positive, so `℘(ϖ/2) = 1`.
* Duplication along `1+i`: `℘((1+i)z) = (℘(z)² − 1) / (2i ℘(z))`.
  `(1+i)·ϖ/(2+2i) = ϖ/2`, so `℘(ϖ/(2+2i))² − 2i ℘(ϖ/(2+2i)) − 1 = 0`, i.e.
  `℘(ϖ/(2+2i)) = i` (double root). Then `℘'(ϖ/(2+2i))² = 4i³ − 4i = −8i`, so
  `℘'(ϖ/(2+2i)) = ±2(1−i)`, the sign `+` by the positivity argument of 1.1.

Checked numerically: `℘(ϖ/2) = 1`, `℘(ϖ/(2+2i)) = i` to `10⁻¹⁵`.

**1.3 The curve.** `u ↦ Q(u) = (℘(u), ℘'(u)/2)` is an isomorphism `ℂ/Λ ≅ E(ℂ)`
(R 3.2). Multiplication by `α ∈ ℤ[i]` on `ℂ/Λ` is the endomorphism `[α]` of `E`, with
`[i](x, y) = (−x, iy)`. The point `x = i` is a point of order `(1+i)³` (i.e. order 4).

## 2. The L-function as a Hecke L-function

For `D` fourth-power free, `L_D(s) = Σ_{α ≡ 1 (2+2i)} (D/α)₄ · ᾱ · |α|^{−2s}` (R 1.4, 2.1–2.2),
the sum over Gaussian integers `α ≡ 1 (mod 2+2i)` (one generator per odd ideal).

For `D = p²`: `(p²/α)₄ = (p/α)₂`, and for `α` odd this equals the Jacobi symbol
`(p / N α)` (both are multiplicative in `α`; on a split prime `π`, `ℤ[i]/π ≅ 𝔽_ℓ`; on an inert
`q`, every element of `𝔽_q` is a square in `𝔽_{q²}` and `(p/q²) = 1`). Hence

`L(E_p, s) = Σ_n χ_p(n) a_n n^{−s}`, `χ_p(n) = (p/n)` for `p ∤ n`, `0` otherwise,

where `a_n` are the coefficients of `L(E, s)` (`coeff n` in `WeakBSD32a/Basic.lean`).
No quartic reciprocity is needed for `D = p²`. (Checked numerically for `p ≤ 83`.)

**Modelling choice for Lean.** As for `E` in the existing files, `L(E_p, s)` is *defined* by
this Dirichlet series and its continuation; the link with point counts on `E_p` is not
formalised.

## 3. The value `L(E_p, 1)` as a finite sum of division values

**3.1 Eisenstein–Kronecker formula** (R 2.3, from [BSD §3]). For a character `χ` of `ℤ[i]`
with `χ(i) = i` and conductor dividing `c`,

`L(1, χ) = (1/c) Σ_{α ∈ A*} χ(α) (ζ(α/c) − π ᾱ / c̄)`,

where `ζ` is the Weierstrass zeta function of the lattice `ℤ[i]`, `A*` the residues mod `c`
prime to the conductor. Proof idea: Hecke's trick. `L(s, χ)` is a finite combination of the
Epstein-type series `Σ_μ ‾(μ+α/c) |μ+α/c|^{−2s}`; at `s = 1` this is the non-holomorphic
Eisenstein series `E₁*(z) = ζ(z) − z G₂* − π z̄` (Kronecker's limit), continued from
`Re s > 3/2`. This is the analytic heart; it needs the continuation past `s = 1`.

**3.2 From ζ to ℘** (R 2.4–2.13). Addition formula
`ζ(a+b) = ζ(a) + ζ(b) + (ϖ/2)(℘'(aϖ) − ℘'(bϖ)) / (℘(aϖ) − ℘(bϖ))`.
Split `χ = χ₁χ₂` (odd part of conductor `Δ`, 2-part `2+2i`), use CRT
`α = c₂β₁ + c₁β₂`, symmetrise over `β₂ ↦ iᵛβ₂` and `β₁ ↦ −β₁` (needs `χ₁(−1) = +1`).
For `D ≡ 1 (mod 4)` (here `D = p²`) the inner sum has one term, and with 1.2 this gives
(R 2.16)

`L_D(1) = (iϖ / 2Δ) · ((1+i)/D)₄ · Σ_{β ∈ B*} (β/D)₄ · 1 / (℘(βϖ/Δ) − i)`,

`Δ ≡ 1 (mod 2+2i)` the product of the primes dividing `D`; here `Δ = −p`.
The same computation for `D = 1`, with `L₁(1) = ϖ/4` (equivalently `ζ(1/2) = π/2`,
Legendre's relation for the square lattice), gives (R 2.18)

`Σ_{β ∈ B} 1 / (℘(βϖ/Δ) − i) = (−i/2) Δ (1 − Δ̄)`.

**3.3 Specialisation to `D = p²`, `p ≡ 3 (mod 4)`** (R 4.1–4.5, 4.19).
`p` is inert in `ℤ[i]`; `B* = (ℤ[i]/p)^×`, cyclic of order `p² − 1`. Put
`x_β = ℘(βϖ/p)` (the `x`-coordinates of the points of order `p`; `−p` vs `p` is irrelevant
since `℘` is even) and

`S_ν = Σ_{(β/p)₄ = iᵛ} 1/(x_β − i)`, `ν = 0,1,2,3`.

* `(β/p²)₄ = (β/p)₄² = (−1)^ν` on the `ν`-th class.
* `ε_p := ((1+i)/p²)₄ = (i/p)₄ = i^{(p²−1)/4} = (−1)^{(p+1)/4}` (since `(a/p)₄ = 1` for
  `a ∈ ℤ` prime to `p`, and `(1+i)² = 2i`).
* R 2.16 ⇒ `S₀ − S₁ + S₂ − S₃ = 2ip ε_p · L(E_p,1)/ϖ`.
* R 2.18 with `Δ = −p` (the `β = 0` term vanishes: pole of `℘`) ⇒
  `S₀ + S₁ + S₂ + S₃ = ip(p+1)/2`.

Add and halve. With `A := S₀ + S₂ = Σ_{(β/p)₂ = 1} 1/(x_β − i)` and `S_p = √p L(E_p,1)/ϖ`:

> **(K)**  `A = i · ( p(p+1)/4 + ε_p √p · S_p )`.

Checked numerically for `p = 3, 7, 11, 19, 23, 31, 43` to `10⁻¹²`
(`A = i(3 − √3)` for `p = 3`, `A = 14i` for `p = 7`).
Everything below is algebra on (K).

## 4. `S_p` is a rational integer (reconstruction of [BSD §4])

**4.1 Galois action.** Let `K = ℚ(i, E[p])`. The endomorphisms `[α]` are defined over `ℚ(i)`,
and `E[p]` is free of rank 1 over `ℤ[i]/p` (it has `p²` elements and `p` is inert). So every
`g ∈ Gal(K/ℚ(i))` acts on `E[p]` as multiplication by a unique `a_g ∈ (ℤ[i]/p)^×`. Hence
`g(x_β) = x_{a_g β}`, `g(i) = i`, and

`g(A) = A` if `(a_g/p)₂ = 1`, `g(A) = A' := S₁ + S₃` otherwise.

**4.2 `√p ∈ K` and its conjugates.** The Weil pairing puts `ζ_p` in `K`, and
`det(a_g) = N(a_g) mod p` is the cyclotomic character. Since `p ≡ 3 (mod 4)`,
`√−p ∈ ℚ(ζ_p)`, so `√p = −i√−p ∈ K`, and `g(√p) = (N a_g / p) √p`. In `𝔽_{p²}`,
`a^{(p²−1)/2} = (a^{p+1})^{(p−1)/2} = N(a)^{(p−1)/2}`, so `(N a_g / p) = (a_g / p)₂`.

**4.3 Rationality.** From 3.3, `A − A' = 2i ε_p √p S_p`. By 4.1, `g(A − A') = (a_g/p)₂ (A − A')`;
by 4.2, `g(√p) = (a_g/p)₂ √p`. So `g(S_p) = S_p` for all `g`: `S_p ∈ ℚ(i)`. And `S_p` is real
(`L(E_p, s)` has real coefficients), so `S_p ∈ ℚ`.

**4.4 Integrality at odd primes.** Let `𝔩` be a prime of `K` above an odd prime `ℓ`.
`E` has good reduction at `ℓ` (conductor 32). Let `Q` be a point of order `p`, `Q'` the point
`x = i` (order 4).

* If `Q` reduces to `O`, then `v_𝔩(x(Q)) < 0`, so `v_𝔩(1/(x(Q) − i)) > 0`.
* Otherwise `Q̄` has order `p` and `Q̄'` has order 4 (prime-to-`ℓ` torsion reduces
  injectively when `ℓ ≠ 2`; if `ℓ = p` use instead `4Q̄' = O` and `Q̄' ≠ O`), so
  `Q̄ ≠ ±Q̄'` and `x(Q̄) ≠ x(Q̄')`: `1/(x(Q) − i)` is an `𝔩`-unit.

So `A` is `𝔩`-integral. In (K), `p(p+1)/4 ∈ ℤ[1/2]`, so `√p S_p` is `𝔩`-integral.
For `ℓ ≠ p` this gives `v_ℓ(S_p) ≥ 0`. For `ℓ = p`: `v_p(√p) = 1/2`, so `v_p(S_p) ≥ −1/2`,
and `v_p(S_p) ∈ ℤ` (4.3), so `v_p(S_p) ≥ 0`.

**4.5 Integrality at 2.** This follows from 5.2–5.3: there `A` is 2-integral, and
`p(p+1)/4 ∈ ℤ`, so `√p S_p` and then `S_p` are 2-integral.

Hence `S_p ∈ ℤ`. ∎(integrality, modulo 5)

## 5. Parity (Razar §§III–IV)

**5.1 A model with good reduction at `1+i`** (R 3.5–3.6). Over `ℚ(i, (1−2i)^{1/4})`,

`x = (1 − 2iX) / (1−2i)^{1/2}`, `y = (1+i)/(1−2i)^{3/4} · (1 − (1−i)X + 2Y)`

takes `E` to `Y² + Y = X³ + iX² + (1+i)XY`, which reduces mod `1+i` to the smooth curve
`Y² + Y = X³ + X²`. (It comes from a `(1+2i)`-division point.)

**5.2 Valuations** (R Proposition, p.115; `v` any extension of `v₂`, `v(2) = 1`).

1. `Q` of odd order: `X(Q) = 0` or `v(X(Q)) = 0`. (Distinct odd-order points stay distinct
   mod `1+i`; `X(Q) = 0` only for the `(1+2i)`-division point.)
2. `Q` of order `(1+i)^k`: `v(X(Q)) = −2^{1−k}`. (Induction with
   `X((1+i)Q) = −(X(Q)² + (1+i)X(Q))/(1 − 2iX(Q))`, start `X = 1/2i` at `k = 1`.)
3. Hence, with `x = i` of order `(1+i)³` and `Q` of odd order,
   `v(x(Q) − i) = 3/4`, and more precisely (R 3.9–3.15), for fixed 2-adic units `u_j`
   *independent of `Q`*:
   `x − i ≡ 2^{3/4} u (mod 2)`, `x² + 1 ≡ 2^{3/2} u₃ (mod 4)`, …

**5.3 Estimate of `A`** (R 4.9–4.16). The proof combines the terms for `β, iβ, −β, −iβ`.

* `p ≡ 7 (mod 8)`: `(i/p)₄ = 1`, so each class `B_ν` is stable under `β ↦ iβ`, and
  `S_ν = 4i Σ_{β ∈ B_ν'} 1/(x_β² + 1)` with `N = (p²−1)/16` terms. With 5.2,
  `S_ν ≡ N √2 u (mod 2)` (R 4.11), so `A = S₀ + S₂ ≡ 2N√2 u ≡ 0 (mod 2)`.
* `p ≡ 3 (mod 8)`: `(i/p)₄ = −1`, so `β ↦ iβ` swaps `B_ν` and `B_{ν+2}`, and
  `S₀ + S₂ = 4i Σ_{β ∈ B₀''} 1/(x_β² + 1)` with `N'' = (p²−1)/8` terms, which is odd.
  So `S₀ + S₂ ≡ N'' u √2 (mod 2)` (R 4.16), and `v(A) = 1/2`.

In both cases `A` is 2-integral (this is 4.5).

**5.4 Conclusion.** In (K), `ε_p √p S_p = −iA − p(p+1)/4`.

* `p ≡ 7 (mod 8)`: `(p+1)/4` is even, so `p(p+1)/4 ≡ 0 (mod 2)`, and `A ≡ 0 (mod 2)`.
  So `v(√p S_p) ≥ 1`. Since `v(√p) = 0` and `S_p ∈ ℤ`, `S_p` is even.
* `p ≡ 3 (mod 8)`: `p(p+1)/4` is odd (`v = 0`) and `v(A) = 1/2 > 0`, so `v(√p S_p) = 0`.
  So `S_p` is odd.

That is, `S_p ≡ (p+1)/4 (mod 2)`. ∎

## 5bis. What the main theorem really needs (simplification, to be checked)

`InfiniteFamily` only needs `L(E_p, 1) ≠ 0` for `p ≡ 3 (mod 8)`. Not `S_p ∈ ℤ`, not `p ≡ 7 (mod 8)`.

Suppose `L(E_p, 1) = 0`. Then (K) gives `A = i p(p+1)/4`, and `(p+1)/4` is odd, so
`A²/2 = −p² ((p+1)/4)² / 2` is a rational number of 2-adic valuation `−1`. But §5.3 gives
`v(A) = 1/2` for a prime above `2` of a number field containing `A`, so `A²/2` is 2-adically
integral. Contradiction.

So the proof needs only: (K); `A` algebraic (a sum of `x`-coordinates of `p`-torsion points); and the
2-adic estimate of §5.3 for `p ≡ 3 (mod 8)`. A single valuation is enough: §4.1–4.4 (Galois action,
Weil pairing, rationality, integrality at odd primes) and the case `p ≡ 7 (mod 8)` are not needed.
The Lean statements `centralValue_rat` and `isIntegral_A_sq_div_two` will be replaced accordingly.

**Numerical check** (`scripts/check_A_2adic.py`). For the 12 primes `p ≡ 3 (mod 8)`, `p ≤ 200`, `A` computed
directly from the division values (40 digits, no L-value) is `i(a + b√p)` with `a = p(p+1)/4`, `b = −S_p ∈ ℤ`,
and `v₂(a² − pb²) = 1`, so `v(A) = 1/2`. This confirms the claim of §5.3 numerically, not its proof.

## 6. What Mathlib has and what it lacks (Mathlib `fc4f59e`)

Present:

* `PeriodPair`, `℘[L]`, `℘'[L]`, periodicity, parity, meromorphy, `g₂`, `g₃` and
  `℘'² = 4℘³ − g₂℘ − g₃` (`Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`).
* `GaussianInt`, `ZMod`, Legendre/Jacobi symbols, quadratic reciprocity, `LSeries`,
  Mellin transforms, Hurwitz zeta kernels (used by the existing `WeakBSD32a` files).
* `WeierstrassCurve`, the group law on affine/Jacobian points, division polynomials.

Missing (by the section that needs it):

| § | Missing in Mathlib | Size |
|---|---|---|
| 1.1 | `g₂(ϖℤ[i]) = 4`, `g₃ = 0` for the square lattice; `℘(iz) = −℘(z)` | small to medium |
| 1.2 | addition and duplication formulas for `℘`; half-period values; real-axis positivity | medium |
| 1.3 | the uniformisation `ℂ/Λ ≅ E(ℂ)` as a group isomorphism | large |
| 3.1 | Weierstrass `ζ`, Legendre relation, the Eisenstein–Kronecker formula (Hecke's trick) for `L(1, χ)` | **very large** |
| 3.2 | addition formula for `ζ`; the character manipulations (mechanical) | medium |
| 4.1–4.2 | Galois action on torsion via `ℤ[i]/p`, Weil pairing, `√−p ∈ ℚ(ζ_p)` (Gauss sum: partly in Mathlib) | large |
| 4.4 | reduction of elliptic curves and injectivity on prime-to-`ℓ` torsion | large |
| 5.1–5.3 | 2-adic valuations on number fields for this model; the estimates R 3.9–3.15, 4.11, 4.16 | large |

`(p/α)₂ = (p/Nα)` (§2) is elementary and avoids quartic reciprocity.

## 7. Numerical checks done while writing this note

* `S_p ∈ {1, 1, 1, 9, 1, 1, 1}` for `p = 3, 11, 19, 43, 59, 67, 83`.
* Identity (K) for `p = 3, 7, 11, 19, 23, 31, 43`, error `< 10⁻¹²`.
* There are **619** primes `p ≡ 3 (mod 4)` below `10000` (311 with `p ≡ 3`, 308 with
  `p ≡ 7 (mod 8)`), not 507.

`scripts/check_twist_central_value.py` (about 10 s) checks all 619: `max |S_p − round(S_p)| = 5.7·10⁻¹⁴`,
the congruence holds, the root number is `+1` exactly for `p ≡ 3 (mod 8)`, `S_p = 0` for every
`p ≡ 7 (mod 8)`, and (K) agrees with the series for `p < 60`. Observed, not claimed: every
nonzero `S_p` is an odd perfect square (`1, 9, …, 225`), as BSD predicts for `|Ш|`.
