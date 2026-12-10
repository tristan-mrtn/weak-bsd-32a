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

> **Status.** §5.1–5.3 below are quoted from Razar and were **not** verified (and the model in 5.1
> is misquoted, see §5ter Step 1). They are superseded by §5ter, which proves the needed estimates
> directly: `v(A) = 1/2` for `p ≡ 3 (mod 8)`, `v(A) ≥ 1` for `p ≡ 7 (mod 8)`, `v(A) ≥ 0` in general.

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
`A²/2 = −p² ((p+1)/4)² / 2` is a rational number of 2-adic valuation `−1`. But §5ter gives
`v(A) = 1/2` for a prime above `2` of a number field containing `A`, so `A²/2` is 2-adically
integral. Contradiction.

So the proof needs only: (K); `A` algebraic (a sum of `x`-coordinates of `p`-torsion points); and the
2-adic estimate of §5ter (proved there) for `p ≡ 3 (mod 8)`. A single valuation is enough: §4.1–4.4 (Galois action,
Weil pairing, rationality, integrality at odd primes) and the case `p ≡ 7 (mod 8)` are not needed.
In Lean (`TwistCentralValue.lean`) this is `exists_odd_mul_isIntegral_A_sq_div_two`: an odd multiple of `A²/2`
is an algebraic integer (that is, `A` is algebraic and `v(A²/2) ≥ 0` at every prime above `2`), and
`centralValue_ne_zero` deduces non-vanishing from it and (K).

**Numerical check** (`scripts/check_A_2adic.py`). For the 12 primes `p ≡ 3 (mod 8)`, `p ≤ 200`, `A` computed
directly from the division values (40 digits, no L-value) is `i(a + b√p)` with `a = p(p+1)/4`, `b = −S_p ∈ ℤ`,
and `v₂(a² − pb²) = 1`, so `v(A) = 1/2`. This confirms the claim numerically, not its proof; the proof is §5ter, and
`scripts/check_A_2adic_proof.py` checks its intermediate valuations without L-values.

## 5ter. Proof of the 2-adic estimate for `p ≡ 3 (mod 8)`

This replaces the quotation of Razar in §5.1–5.3 (which is not used below). It proves, for every
prime `p ≡ 3 (mod 4)` (the hypothesis `p ≡ 3 (mod 8)` enters only in step 6):

> **Proposition.** Let `s ∈ ℂ` with `s² = 1 − 2i`, and `K := ℚ(i, s, x_β : β ∈ (ℤ[i]/p)^×) ⊂ ℂ`.
> `K` is a number field, and for **every** prime `𝔓` of `K` above 2, with `v = v_𝔓 / v_𝔓(2)`
> (so `v(2) = 1`):
> (a) `x_β² ≠ −1` for all `β`, so `A` is defined, and `A ∈ K`;
> (b) `A ≡ (1+3i)·N (mod v ≥ 1)`, `N := (p²−1)/8`, i.e. `v(A − (1+3i)N) ≥ 1`;
> (c) hence `v(A) = 1/2` if `p ≡ 3 (mod 8)` and `v(A) ≥ 1` if `p ≡ 7 (mod 8)`.

Here `x_β = ℘(βϖ/p)` and `A = Σ_{β ∈ (ℤ[i]/p)^×, β a square} 1/(x_β − i)` as in §3.3.
`v(1+3i) = 1/2` and `N` is odd iff `p ≡ ±3 (mod 8)`, which gives (c) from (b).
Status: **PROVED**, modulo the standard facts F1, F2b (textbook, cited, not re-proved here).

**Standard facts used.** (`E : y² = x³ − x`; `f_n` = the division polynomials of a Weierstrass
equation, normalised as Mathlib's `WeierstrassCurve.preΨ'`: `f_n = ψ_n` for odd `n`,
`f_n = ψ_n/ψ₂` for even `n`; they lie in `ℤ[b₂, b₄, b₆, b₈][x]`, defined by
`f₀ = 0, f₁ = f₂ = 1, f₃ = 3x⁴ + b₂x³ + 3b₄x² + 3b₆x + b₈`,
`f₄ = 2x⁶ + b₂x⁵ + 5b₄x⁴ + 10b₆x³ + 10b₈x² + (b₂b₈ − b₄b₆)x + (b₄b₈ − b₆²)`, and for `m ≥ 2`, with
`S := 4x³ + b₂x² + 2b₄x + b₆ (= ψ₂²)`:
`f_{2m+1} = S^{2[m even]} f_{m+2} f_m³ − S^{2[m odd]} f_{m−1} f_{m+1}³`,
`f_{2m} = f_m (f_{m+2} f_{m−1}² − f_{m−2} f_{m+1}²)`.)

* **F1** (uniformisation). `z ↦ (℘(z), ℘'(z)/2)`, `0 ↦ O`, is a group isomorphism `ℂ/Λ ≅ E(ℂ)`.
  [Silverman, AEC, Prop. VI.3.6(b), for `y² = 4x³ − 4x`, composed with `y ↦ y/2`.]
  Mathlib: **no** (§6, row 1.3).
* **F2a** For odd `n ≥ 1` and `n ≠ 0` in the base ring, `f_n` has degree `(n²−1)/2` and leading
  coefficient `n`. [Silverman, Exercise 3.7.] Mathlib: **yes** (`natDegree_preΨ'`,
  `leadingCoeff_preΨ'` in `EllipticCurve/DivisionPolynomial/Degree.lean`).
* **F2b** For `P ∈ E(ℂ) \ {O}` and odd `n`: `[n]P = O ⇒ f_n(x(P)) = 0`. [Washington, *Elliptic
  curves* (2nd ed.), Thm 3.6, proved as Thm 9.33: `[n]P = (φ_n/ψ_n², ω_n/ψ_n³)(P)`, so
  `ψ_n(P) ≠ 0` forces `[n]P` affine; Silverman Exercise 3.7. Washington's `ψ_n` for `y² = x³ + Ax + B` is `f_n` with
  `b = (0, 2A, 4B, −A²)` (checked for `n = 3, 4`; same recursion, `ψ₂² = S`).] Mathlib: **no** (the file
  `DivisionPolynomial/Basic.lean` defines `ψ_n`, `φ_n` but does not relate them to `[n]`).
* **F3** Elementary valuation theory: a number field has a prime `𝔓` above 2; `v` is a valuation
  (`v(ab) = v(a) + v(b)`, `v(a+b) ≥ min`, with equality if `v(a) ≠ v(b)`), `v ≥ 0` on algebraic
  integers, `v(n) = v₂(n)` for `n ∈ ℤ`. Mathlib: yes in substance
  (`IsDedekindDomain.HeightOneSpectrum.valuation`), the `ℚ`-valued normalisation is bookkeeping.

**Step 0 (division values; VERIFIED given F1, F2b).** For `β ∈ ℤ[i] \ pℤ[i]`, `z_β = βϖ/p ∉ Λ`
and `p z_β ∈ Λ`, so `x_β = ℘(z_β)` is finite and, by F1, is `x(Q_β)` for a point `Q_β ≠ O`
with `[p]Q_β = O`; it depends only on `β mod p`. By F2b, `f_p(x_β) = 0`, where `f_p ∈ ℤ[x]`
is the `p`-th division polynomial of `E` (`b = (b₂,b₄,b₆,b₈) = (0, −2, 0, −1)`), nonzero by F2a.
So every `x_β` is algebraic and `K` is a number field. Also `x_{−β} = x_β` (`℘` even) and
`x_{iβ} = −x_β` (`℘(iz; Λ) = i^{−2} ℘(z; i^{−1}Λ) = −℘(z; Λ)` because `iΛ = Λ`).

**Step 1 (change of variable; VERIFIED, by hand and by `sympy`).** Put
`μ := −2i/s`, `r := 1/s` (so `x = μX + r`, i.e. `x = (1 − 2iX)/s`, Razar's substitution), and
let `b'` be the transform of `b` by Silverman's Table III.1.2 (with `u² = μ`):
`μb₂' = b₂ + 12r`, `μ²b₄' = b₄ + rb₂ + 6r²`, `μ³b₆' = b₆ + 2rb₄ + r²b₂ + 4r³`,
`μ⁴b₈' = b₈ + 3rb₆ + 3r²b₄ + r³b₂ + 3r⁴`. With `s² = 1 − 2i`, `s⁴ = −3 − 4i`:

* `b₂' = 12r/μ = 12/(−2i) = 6i`;
* `b₄' = (−2 + 6/s²)/(−4/s²) = (6 − 2s²)/(−4) = −1 − i`;
* `b₆' = (−4/s + 4/s³)/(8i/s³) = 4(1 − s²)/(8i) = 1`;
* `b₈' = (−1 − 6/s² + 3/s⁴)/(16/s⁴) = (3 − 6s² − s⁴)/16 = 16i/16 = i`.

So `b' = (6i, −1−i, 1, i) ∈ ℤ[i]⁴` (and `4b₈' = b₂'b₆' − b₄'²`, as it must). These are the `b`-invariants of
`E' : Y² + (i−1)XY + Y = X³ + 2iX² − iX`, which is the image of `E` under
`x = (1 − 2iX)/t², y = (1+i)t^{−3}(1 − (1−i)X + 2Y)`, `t⁴ = 1 − 2i` (script, Part 1a);
`Δ(E') = 11 − 2i` has norm 125, so `E'` has good reduction at `1+i`, reducing to
`Y² + Y = X³ + X` — **not** used below. (Correction: §5.1 quotes this model as
`Y² + Y = X³ + iX² + (1+i)XY`, reducing to `Y² + Y = X³ + X²`; the substitution of §5.1 does not
give that equation.)

**Step 2 (transformation law; VERIFIED).** *Lemma T.* Let `w_n = n² − 1` for `n` odd,
`n² − 4` for `n` even. Then for all `n ≥ 1`, `f_n(b')(X) = μ^{−w_n/2} f_n(b)(μX + r)`, and
`S(b')(X) = μ^{−3} S(b)(μX + r)`.
*Proof.* `n = 1, 2`: `f = 1`, `w = 0`. `S`, `f₃`, `f₄`: polynomial identities in
`ℚ(b₂,b₄,b₆,r,μ)[X]` after substituting `b₈ = (b₂b₆ − b₄²)/4` (valid for `b` and, as computed, for `b'`),
checked by `sympy` (script Part 1b; `S` by hand: `S` is `4×` the right side after completing the
square). Induction: each monomial on the right of the recursions has weight `w_n` (with weight
`6` for `S`): e.g. `n = 2m+1`, `m` even: `12 + w_{m+2} + 3w_m = 12 + (m+2)² − 4 + 3(m² − 4) =
4m² + 4m = w_{2m+1}`; the three other cases (`m` odd; `n = 2m`, `m` even/odd) are equally direct
and give `4m²+4m`, `4m²−4`. Since the recursions are the same polynomial identities for `b` and
`b'`, the claim propagates. ∎ (Mathlib: not present; formalisable by the same induction on
`normEDS`.) Exact check for `n = p ∈ {3, 7, 11, 19, 23, 43}`: script Part 2b.

**Step 3 (integrality; VERIFIED).** Let `d = (p² − 1)/2` and `X_β := (x_β − r)/μ`. By Lemma T,
`f_p(b')(X_β) = μ^{−d} f_p(b)(x_β) = 0`. `f_p(b') ∈ ℤ[i][X]` (recursion over `ℤ[b]`, `b' ∈ ℤ[i]⁴`)
and its leading coefficient is `μ^{−d} · p · μ^{d} = p` (F2a for `f_p(b)`). Since `v ≥ 0` on `ℤ[i]`
and `v(p) = 0`: if `v(X_β) < 0`, the term `pX_β^d` has valuation `d·v(X_β)`, strictly smaller than
that of every other term, contradicting `f_p(b')(X_β) = 0`. So `v(X_β) ≥ 0`.

**Step 4 (constants; VERIFIED).** `v(i) = 0`; `(1+i)² = 2i ⇒ v(1±i) = 1/2`;
`(1−2i)(1+2i) = 5 ⇒ v(1−2i) = 0 ⇒ v(s) = 0`; so `v(r) = 0`, `v(μ) = 1`.
`κ := r² + 1 = (1 + s²)/s² = (2 − 2i)/(1 − 2i)`, `v(κ) = 1 + 1/2 = 3/2`.
`4i/κ = 2i(1−2i)/(1−i) = i(1−2i)(1+i) = 1 + 3i`; `(1+3i) = (1+i)(2+i)`, `(2+i)(2−i) = 5`, so
`v(1+3i) = 1/2`.

**Step 5 (each term; VERIFIED).** Put `δ_β := x_β − r = μX_β`; by steps 3–4, `v(δ_β) ≥ 1`. Then
`x_β² + 1 = (r + δ_β)² + 1 = κ + δ_β(2r + δ_β)`, and `v(δ_β(2r + δ_β)) ≥ 1 + min(1, 1) = 2`. So

`x_β² + 1 = κ(1 + ε_β)`, `ε_β := δ_β(2r + δ_β)/κ`, `v(ε_β) ≥ 1/2`.

In particular `x_β² + 1 ≠ 0` and `v(x_β² + 1) = 3/2` (so `x_β ≠ ±i`, proving (a); independently,
`±i` are `x`-coordinates of points of order **4**, not 8: `T = (i, 1−i)` has `2T = (0, 0)`).
Remark (not used): `x_β − i = (r − i) + δ_β` and `v(r − i) = v(1 − is) = 3/4` (from
`(1−is)(1+is) = 2 − 2i` and `(1+is) − (1−is) = 2is`, `v = 1`), so `v(x_β − i) = 3/4` and
`x_β − i ≡ r − i (mod 2)`: this is the content of Razar's 5.2(3), with an explicit constant.

**Step 6 (summation; VERIFIED).** `(ℤ[i]/p)^× = 𝔽_{p²}^×` (`p` inert). `i` is a square in
`𝔽_{p²}`: `2 ∈ 𝔽_p` is a square in `𝔽_{p²}` (every element of `𝔽_p` is), say `c² = 2`, and
`((1+i)/c)² = 2i/2 = i`. (The hint "for `p ≡ 3 (mod 8)`" is not needed: this holds for every odd `p`.)
So the set `Sq` of nonzero squares (`|Sq| = (p²−1)/2`) is stable under `μ₄ = {±1, ±i}`, which acts
freely (`ε − 1 ∈ {−2, −1±i}` has norm 4 or 2, prime to `p`). Each of the `N = (p²−1)/8` orbits
`{β, −β, iβ, −iβ}` contributes, by Step 0,
`2/(x_β − i) + 2/(−x_β − i) = 2 · ((−x_β − i) + (x_β − i)) / (−(x_β² + 1)) = 4i/(x_β² + 1)`.
(Correct form of the hint: `1/(x−i) + 1/(−x−i) = 2i/(x²+1)`.) Choosing one `β_j` per orbit,

`A = Σ_{j=1}^{N} 4i/(x_{β_j}² + 1) = (4i/κ) Σ_j (1 + ε_j)^{−1} = (1+3i)(N + η)`,

where `(1+ε_j)^{−1} = 1 − ε_j/(1+ε_j)` and `η := −Σ_j ε_j/(1+ε_j)` has `v(η) ≥ 1/2`. Hence
`v(A − (1+3i)N) = 1/2 + v(η) ≥ 1`, which is (b). If `p ≡ 3 (mod 8)`, `p = 8k+3`, then
`N = 8k² + 6k + 1` is odd, `v(N) = 0 < v(η)`, so `v(N + η) = 0` and **`v(A) = 1/2`**. ∎

**5ter.7 (bonus: `p ≡ 7 (mod 8)`, VERIFIED, not needed by §5bis).** Then `N = 2(4k+3)(k+1)`
(`p = 8k+7`) is even, so `v(N + η) ≥ 1/2` and `v(A) ≥ 1`: this is the claim "`A ≡ 0 (mod 2)`"
of §5.3/§5.4 (R 4.11), now proved. And for every `p ≡ 3 (mod 4)`, `v(A) ≥ 1/2 ≥ 0`: this is
the 2-integrality of `A` used in §4.5. (So §5.4 is complete given §4 and (K).)

**Numerical checks** (`scripts/check_A_2adic_proof.py`, about 50 s; **no L-value used**).
Part 1: the model and `b'` of Step 1; the base cases of Lemma T (symbolic). Part 2, for
`p = 3, 7, 11, 19, 23, 43` (degrees up to 924), exact arithmetic in `ℚ(i, s)`:
`f_p(b) ∈ ℤ[x]` has degree `d`, leading coefficient `p`, and is even; `f_p(b') ∈ ℤ[i][X]` has leading
coefficient `p` and equals `μ^{−d} f_p(b)(μX + r)` exactly; for `p = 3, 11` the `d` roots of `f_p` are
exactly the `℘(βϖ/p)` (30 digits; a numerical test of F1 + F2b); Newton polygons over `ℚ₂(i, s)`,
`ℚ₂(i)`, `ℚ₂` show that **all** roots satisfy `v(x_β − r) = 1`, `v(x_β − i) = 3/4`,
`v(x_β² + 1) = 3/2`, `v(ε_β) = 1/2`. Part 3, for `p = 3, 7, 11, 19, 23, 31, 43, 59`, with `A`
computed from the `℘` values and written `i(a + b√p)` (`b` found by rounding, residual `< 10⁻²⁵`):
`v(A − (1+3i)N) ≥ 1`, `v(A) = 1/2` for `p ≡ 3 (mod 8)`, `v(A) ≥ 1` for `p ≡ 7 (mod 8)`.
(Valuations of elements of `ℚ(i, s)` and `ℚ(i, √p)` are computed as `v(norm)/2`; this is legitimate
because `ℚ₂(i, s)` and `ℚ₂(i, √p)` are fields of degree 2 over `ℚ₂(i)`: `v(1 − is) = 3/4 ∉ ½ℤ`,
resp. `√p = −i√−p` with `−p ≡ 5 (mod 8)` generating the unramified extension.)

**Lean route (remark).** Steps 1–6 only need: F2a (in Mathlib), Lemma T (new, induction on
`normEDS`), integrality of roots of a polynomial over a valuation ring with unit leading
coefficient, and a valuation `v` on `K` extending `v₂`. Steps 0 (F1, F2b) are the expensive part, and they
are already needed for "A algebraic" in §5bis. Alternative to Lemma T: F2b for `E'` directly plus
"a change of variables is a group isomorphism" (needs `t`), or the formal group of `E'` (Silverman
VII.3.1: the kernel of reduction has no torsion of order prime to 2); neither is in Mathlib.

## 5quater. Plan for T4 (`isRoot_preΨ'_x`)

**Goal** (`TwistCentralValue.lean`): for `p` prime, `p % 4 = 3` (only `p` odd is used) and
`β ∈ squares p`, `((W₁.map (Int.castRingHom ℂ)).preΨ' p).eval (x p β) = 0`. Here `x p β = ℘(z₀)`,
`z₀ := (a + b i)ϖ/p`, `(a, b) := (β.1.val, β.2.val) ≠ (0, 0)` (`zero_notMem_squares`).
Notation: `Λ = squareLattice.lattice`, `℘ = ℘[squareLattice]`, `℘' = ℘'[squareLattice]`,
`h₁ := ϖ/2 = ω₁/2`, `h₂ := iϖ/2 = ω₂/2`; over `ℂ`, `E₁ := W₁.map (Int.castRingHom ℂ)` has
`b = (0, −2, 0, −1)`, so `Ψ₂Sq = 4X³ − 4X`, `Ψ₃ = 3X⁴ − 6X² − 1`, `preΨ₄ = 2X⁶ − 10X⁴ − 10X² + 2`,
and `℘'² = 4℘³ − 4℘` (`g₂ = 4`, `g₃ = 0`).

### 5quater.1 What Mathlib has (checked by `grep` in the pinned Mathlib)

* `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` (namespace `PeriodPair`): `lattice`, `mem_lattice`,
  `mul_ω₁_add_mul_ω₂_mem_lattice` (`α ω₁ + β ω₂ ∈ Λ ↔ α.den = 1 ∧ β.den = 1`, `α β : ℚ`),
  `ω₁_div_two_notMem_lattice`, `ω₂_div_two_notMem_lattice`, `isClosed_lattice`,
  `compl_lattice_sdiff_singleton_mem_nhds`; `℘[L - l₀]` = `weierstrassPExcept` with
  `weierstrassPExcept_add` (`℘[L - l₀] z + (1/(z - l₀)² - 1/l₀²) = ℘ z`), `weierstrassPExcept_def`,
  `weierstrassPExcept_neg`, `weierstrassPExcept_zero` (`℘[L - l₀] 0 = 0`), `analyticAt_weierstrassPExcept`,
  `iteratedDeriv_weierstrassPExcept_self`, `iteratedDeriv_derivWeierstrassPExcept_self` (Taylor
  coefficients of `℘ − 1/z²` at `0`: this is all the "Laurent expansion" there is);
  `weierstrassP_neg`, `weierstrassP_add_coe`, `weierstrassP_sub_coe`, `periodic_weierstrassP`,
  `weierstrassP_zero`, `weierstrassP_coe`, `derivWeierstrassP_neg`, `derivWeierstrassP_add_coe`,
  `deriv_weierstrassP` (`deriv ℘ = ℘'`), `differentiableOn_weierstrassP`, `analyticOnNhd_weierstrassP`,
  `analyticOnNhd_derivWeierstrassP` (on `Λᶜ`), `meromorphic_weierstrassP`, `meromorphic_derivWeierstrassP`
  (both `fun_prop`), `order_weierstrassP` (`meromorphicOrderAt ℘ l₀ = -2` for `l₀ ∈ Λ`),
  `ite_eq_one_sub_sq_mul_weierstrassP`, `G`, `G_eq_zero_of_odd`, `g₂`, `g₃`, `derivWeierstrassP_sq`.
  The only "elliptic without poles ⇒ constant" argument is the **private** `relation_eq_zero`. No
  addition formula, no `ζ`, no `σ`.
* Liouville: `Differentiable.apply_eq_apply_of_bounded` (`Analysis/Complex/Liouville.lean`);
  boundedness of periodic functions: `IsZLattice.isCompact_range_of_periodic`
  (`Algebra/Module/ZLattice/Basic.lean`). No standalone "doubly periodic entire ⇒ constant".
* Meromorphic API: `meromorphicOrderAt`, `meromorphicOrderAt_mul`, `meromorphicOrderAt_add` (`min ≤`),
  `meromorphicOrderAt_pow`, `meromorphicOrderAt_inv`, `meromorphicOrderAt_deriv`,
  `meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt`, `AnalyticAt.meromorphicOrderAt_eq`,
  `AnalyticAt.meromorphicOrderAt_nonneg`, `AnalyticAt.of_meromorphicOrderAt_pos`,
  `MeromorphicAt.meromorphicOrderAt_nonneg_iff`, `meromorphicOrderAt_eq_top_iff`,
  `MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected`,
  `MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero`, `MeromorphicAt.comp_analyticAt`,
  `tendsto_cobounded_of_meromorphicOrderAt_neg`; normal forms `toMeromorphicNFOn`,
  `toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds`, `MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE`,
  `MeromorphicAt.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt`. Calculus:
  `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`, `iteratedDeriv_comp_neg`,
  `iteratedDeriv_comp_add_const`, `iteratedDeriv_comp_sub_const`, `iteratedDeriv_fun_mul`,
  `iteratedDeriv_succ`, `iteratedDeriv_one`, `Filter.EventuallyEq.deriv_eq`, `AnalyticAt.deriv`;
  `ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE`. **No** argument principle, no residues.
* `AlgebraicGeometry/EllipticCurve/DivisionPolynomial/{Basic,Degree}.lean`: `ψ₂`, `Ψ₂Sq`, `Ψ₃`, `preΨ₄`,
  `preΨ' n = preNormEDS' (Ψ₂Sq ^ 2) Ψ₃ preΨ₄ n`, `preΨ`, `ΨSq`, `Ψ`, `Φ`, `ψ = normEDS ψ₂ (C Ψ₃) (C preΨ₄)`,
  `φ`, their recursions (`preΨ'_odd`, `preΨ'_even`, `ΨSq_odd`, `Φ_ofNat`, …), `map_*`, `baseChange_*`,
  `natDegree_preΨ'`, `leadingCoeff_preΨ'`. Nothing relates them to `[n]P` or to `℘`.
* `NumberTheory/EllipticDivisibilitySequence.lean`: `IsEllipticNet.rel W p q r s`, `IsEllipticNet`,
  `IsEllipticSequence` (`∀ p q r, rel W p q r 0 = 0`), `IsEllipticSequence.normEDS` (the canonical
  `normEDS b c d` satisfies **every** relation `rel p q r 0`), `IsEllipticNet.normEDS`,
  `IsEllipticSequence.ext` (uniqueness from `W 1 … W 4`), `IsEllipticDvdSequence.eq_smul_normEDS`,
  `normEDS_ofNat` (`normEDS b c d n = preNormEDS' (b ^ 4) c d n * if Even n then b else 1`),
  `normEDS_zero/one/two/three/four`, `map_preNormEDS'`, `map_normEDS`.

### 5quater.2 Route

Rejected: (a) the addition formula with `℘'`, then `℘(nz) = Φₙ/ΨSqₙ`: the induction needs `℘'(nz)`
(the `ωₙ` polynomial, absent from Mathlib) or the symmetric formulas below anyway, and the pole
analysis of `℘(u+v)` needs Taylor terms up to order 4. (b) `ψₙ = σ(nz)/σ(z)^{n²}`: no `σ` in Mathlib.
Uniformisation + `[n]P = O ⇒ ψₙ(P) = 0` (F1 + F2b): F2b is an algebraic theorem absent from Mathlib.

**Chosen** (variant of (b)/(c), only values of `℘`): one Liouville identity, the quadratic whose roots
are `℘(u ± v)`:

> **(Q)** for `u, v, u + v, u − v ∉ Λ` and all `T ∈ ℂ`:
> `(℘(u+v) − T)(℘(u−v) − T)(℘u − ℘v)² = Q(℘u, ℘v, T)`, where
> `Q(a, b, c) := (a−b)²c² − 2(a+b)(ab−1)c + (ab+1)²`
> `= a²b² + b²c² + c²a² − 2abc(a+b+c) + 2(ab+bc+ca) + 1`, **symmetric** in `a, b, c`.

(Equivalently `℘(u+v) + ℘(u−v) = 2(a+b)(ab−1)/(a−b)²`, `℘(u+v)℘(u−v) = (ab+1)²/(a−b)²`; for a general
lattice `Q` gains `(g₂/2 − 2)(ab+bc+ca) + g₃(a+b+c) + g₂²/16 − 1`.) It needs no `℘'`, and the pole
analysis at `u = 0` stops at the coefficient of `u⁻²` (one second derivative, `℘'' = 6℘² − 2`).
Then, for `z` with `z, 2z, …, Nz ∉ Λ`, `W_n := normEDS (℘'z) (Ψ₃(℘z)) (preΨ₄(℘z)) n` satisfies

> **C(N)** `W_{N+1} W_{N−1} = W_N² (℘z − ℘(Nz))`,

by induction using only `rel W (N−1) 2 1 0 = 0` (Mathlib) and (Q) at `((N−1)z, z)`, `T = ℘z`.
**No limit argument at the end**: at `z₀` itself, `℘((p−1)z₀) = ℘(−z₀) = ℘(z₀)`, so C(p−1) gives
`W_p W_{p−2} = 0` with `W_{p−2} ≠ 0`, and `W_p = f_p(℘z₀)` (`p` odd). No `Φₙ`, `ΨSqₙ`, `ωₙ`, `σ`,
uniformisation or argument principle.

Checks (scratch scripts, not committed): (Q) numerically from the Laurent series of `℘` (`g₂ = 4`,
`g₃ = 0`, error `< 10⁻²⁷` at random `u, v`); `sympy`: symmetry of `Q`,
`Q(a,b,b) = (b²+1)² − a(4b³ − 4b)`, `S(a,a) = 4a³ − 4a`, the base cases C(2), C(3) and the
induction step of L9 (exact rational-function identities).

### 5quater.3 Lemmas

**L1 (elliptic Liouville).** *Statement.* `L : PeriodPair`, `f : ℂ → ℂ`, `Meromorphic f`,
`∀ z, ∀ l ∈ L.lattice, f (z + l) = f z`, `∀ z, 0 ≤ meromorphicOrderAt f z`. Then
`∃ c, ∀ z, AnalyticAt ℂ f z → f z = c`.
*Proof.* `g := toMeromorphicNFOn f univ`. (1) `g` is analytic at every `z`:
`toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds` + `meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt`.
(2) `g =ᶠ[𝓝[≠] z] f` (`MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE`). (3) `g (z + l) = g z`: both
sides are continuous at `z` and agree on `𝓝[≠] z` (by (2) and periodicity of `f`; `(· + l)` maps
`𝓝[≠] z` into `𝓝[≠] (z + l)`), so they agree at `z` (`ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE`
or `tendsto_nhds_unique`). (4) As in Mathlib's `relation_eq_zero`:
`Differentiable.apply_eq_apply_of_bounded` with `(IsZLattice.isCompact_range_of_periodic L.lattice g _ _).isBounded`,
so `g = const c`. (5) If `f` is analytic at `z`, `f z = g z` by (2) and continuity. *Size:* medium.
*Reusable for (K)* (K3: the `ζ` addition formula is an elliptic identity in `u`).

**L2 (`℘'` is not locally zero).** *Statement.* `∀ z, ∀ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0`.
*Proof.* `meromorphicOrderAt ℘'[L] 0 = -3` from `meromorphicOrderAt_deriv` (`n = -3`), `order_weierstrassP`,
`deriv_weierstrassP`; so `≠ ⊤` at `0`, hence everywhere by
`MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected` (`U = univ`); conclude with
`MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero` and `meromorphicOrderAt_eq_top_iff`.
*Size:* small. *Reusable.*

**L3 (`℘''`).** *Statement.* `z ∉ L.lattice → deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2`.
*Proof.* For `w ∉ Λ`, `h := ℘'² − 4℘³ + g₂℘ + g₃` vanishes on a neighbourhood of `w`
(`derivWeierstrassP_sq`, `isClosed_lattice`), so `deriv h w = 0` (`Filter.EventuallyEq.deriv_eq`), and the
chain rule (`deriv_weierstrassP`, differentiability from `analyticOnNhd_*`) gives
`℘'(w)·(℘''(w) − 6℘(w)² + g₂/2) = 0`. The bracket is continuous at `z` (`AnalyticAt.deriv`) and
vanishes on `𝓝[≠] z` by L2, so it vanishes at `z`. *Size:* small–medium. *Reusable.*

**L4 (removing the pole at `0`).** *Statement.* `c₂ c₁ c₀ : ℂ → ℂ` analytic at `0`, `c₂` and `c₁` even
(`∀ u, c (-u) = c u`), `c₂ 0 = 0`, `iteratedDeriv 2 c₂ 0 + 2 * c₁ 0 = 0`. Then
`0 ≤ meromorphicOrderAt (fun u ↦ c₂ u * ℘[L] u ^ 2 + c₁ u * ℘[L] u + c₀ u) 0`.
*Proof.* `R := ℘[L - 0]` is analytic at `0` (`analyticAt_weierstrassPExcept`), `R 0 = 0`
(`weierstrassPExcept_zero`), even (`weierstrassPExcept_neg`, `neg_zero`), and `℘ u = R u + 1/u²` for
**all** `u` (`weierstrassPExcept_add ⟨0, zero_mem _⟩`; `1/0 = 0`). So the function is
`u⁻⁴·N u + H u`, `N := c₂ + c₁·u²`, `H := c₂·(2R·u⁻² + R²) + c₁·R + c₀`.
`analyticOrderAt N 0 ≥ 4` by `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`: order 0 is `c₂ 0 = 0`,
orders 1, 3 vanish by evenness (`iteratedDeriv_comp_neg`, as in Mathlib's `analyticAt_relation_zero`),
order 2 is `iteratedDeriv 2 c₂ 0 + 2 c₁ 0` (`iteratedDeriv_fun_mul`). Likewise
`analyticOrderAt R 0 ≥ 2`. Conclude with `AnalyticAt.meromorphicOrderAt_eq`, `meromorphicOrderAt_mul`,
`meromorphicOrderAt_inv` / `meromorphicOrderAt_zpow_id_sub_const`, `meromorphicOrderAt_add`.
*Size:* medium. *Reusable* (any identity between even elliptic functions with a double pole of `℘`).

**L5 ((Q) up to a constant).** *Statement.* `v ∉ Λ`, `T : ℂ`,
`F u := (℘(u+v) − T)(℘(u−v) − T)(℘u − ℘v)² − Q(℘u, ℘v, T)`. Then
`∃ c, ∀ u, u ∉ Λ → u + v ∉ Λ → u − v ∉ Λ → F u = c`.
*Proof.* L1 applied to `F`. Meromorphic: `fun_prop` with `meromorphic_weierstrassP`,
`MeromorphicAt.comp_analyticAt`. Periodic: `weierstrassP_add_coe`. Orders `≥ 0`:
(A) `u₀, u₀ ± v ∉ Λ`: `F` analytic (`analyticOnNhd_weierstrassP`), `AnalyticAt.meromorphicOrderAt_nonneg`.
(B) `u₀ ∉ Λ`, `u₀ + v ∈ Λ` or `u₀ − v ∈ Λ`: `℘u₀ = ℘v` (`weierstrassP_add_coe`, `weierstrassP_neg`), so
`g := ℘ − ℘v` is analytic at `u₀` with `g u₀ = 0`, order `≥ 1`; if moreover `2v ∈ Λ` (then both
`℘(u ± v)` have a pole at `u₀`), `g' u₀ = ±℘'(v) = 0` (`derivWeierstrassP_neg`, `derivWeierstrassP_add_coe`),
order `≥ 2`. Each `℘(u ± v) − T` has order `≥ −2` at `u₀` (`order_weierstrassP`,
`meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt`, `meromorphicOrderAt_add`) and `≥ 0` where the
argument is not in `Λ`; so the product has order `≥ 0` (`meromorphicOrderAt_mul`), and `Q(℘u, ℘v, T)` is
analytic at `u₀`. (C) `u₀ ∈ Λ`: by periodicity reduce to `u₀ = 0`
(`meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt`), then L4 with `b := ℘v`,
`M u := (℘(u+v) − T)(℘(u−v) − T)` (even by `weierstrassP_neg`, analytic at `0` as `v ∉ Λ`) and
`c₂ = M − (T−b)²`, `c₁ = −2bM + 2bT² + 2b²T − 2T − 2b`, `c₀ = b²M − b²T² − 2bT − 1` (so `F = c₂℘² + c₁℘ + c₀`
by `ring`). `c₂ 0 = 0`; `iteratedDeriv 2 M 0 = 2(b−T)℘''(v) − 2℘'(v)²` (two `HasDerivAt` steps; `℘'(−v) = −℘'(v)`,
`℘''(±v) = 6b² − 2` by L3 at `v` and `−v`); with `℘'(v)² = 4b³ − 4b` the condition of L4 is
`2(b−T)(6b²−2) − 2(4b³−4b) + 2(−2b(b−T)² + 2bT² + 2b²T − 2T − 2b) = 0` (`ring`).
*Size:* **large** (the hardest lemma: bookkeeping of orders and the second derivative).

**L6 ((Q)).** *Statement.* For `u, v, u + v, u − v ∉ Λ` and all `T`, `F(u; v, T) = 0`.
*Proof.* Let `c(v)` be the constant of L5 (for fixed `T`). `F(u; v) = F(v; u)` (`weierstrassP_neg`;
`Q(a,b,T) = Q(b,a,T)` by `ring`), and `F(u; v)` is `Λ`-periodic in `v`. Half periods: `h₁, h₂, h₁ ± h₂ ∉ Λ`
(`mul_ω₁_add_mul_ω₂_mem_lattice` with `±1/2`), `℘h₁ = 1` (`weierstrassP_half`), `℘h₂ = −1`
(`weierstrassP_I_mul`), `℘(h₁ ± h₂) = 0` (`weierstrassP_varpi_div_one_add_I`, `varpi_div_one_add_I`,
periodicity). So `c(h₂) = F(h₁; h₂) = (0 − T)²·(1 − (−1))² − Q(1, −1, T) = 4T² − 4T² = 0`. For `v ∉ Λ`: if `v ± h₂ ∉ Λ`,
`F(u; v) = c(v) = F(h₂; v) = F(v; h₂) = c(h₂) = 0`; otherwise `v − h₂ ∈ Λ` (as `2h₂ ∈ Λ`) and
`F(u; v) = F(u; h₂) = c(h₂) = 0`. *Size:* small–medium. *Reusable* (with L7a it is the symmetric half of
the addition theorem).

**L7 (corollaries of (Q); all use `℘'² = 4℘³ − 4℘`, i.e. `derivWeierstrassP_sq`, `g₂_squareLattice`,
`g₃_squareLattice`).**
(a) *S-form:* `(℘(u+v) + ℘(u−v))(℘u − ℘v)² = 2(℘u + ℘v)(℘u℘v − 1)` (L6 at `T = 0, 1`, `linear_combination`).
(b) *`℘u = ℘v` with `u, v, u ± v ∉ Λ` ⇒ `℘'(v) = 0`* ((a) gives `0 = 4a³ − 4a = ℘'(v)²`).
(c) *Duplication:* `z, 2z ∉ Λ ⇒ ℘(2z)℘'(z)² = (℘(z)² + 1)²`. First for `3z ∉ Λ`: L6 at `(2z, z)`,
`T = ℘z` gives `0 = Q(℘2z, ℘z, ℘z) = (℘z² + 1)² − ℘2z·(4℘z³ − 4℘z)`. Then for `3z ∈ Λ` by continuity:
`3w ∉ Λ` on `𝓝[≠] z` (`compl_lattice_sdiff_singleton_mem_nhds (3 * z)` pulled back along `w ↦ 3w`), both
sides continuous at `z` (`analyticOnNhd_weierstrassP` at `z`, `2z`).
(d) *`z, 2z ∉ Λ ⇒ ℘'(z) ≠ 0`* (square lattice): otherwise `e := ℘z ∈ {0, 1, −1} = {℘(h₁+h₂), ℘h₁, ℘h₂}`;
pick that half period `h`; `z ± h ∈ Λ` would give `2z ∈ Λ`; else L6 at `(z, h)`, `T = 0`, gives
`0 = (e² + 1)² ∈ {1, 4}`.
*Size:* small each ((c) small–medium).

**L8 (`normEDS` and `preΨ'`).** *Statement.* `x b : ℂ` with `b ^ 2 = 4x³ − 4x`; then for all `n : ℕ`,
`normEDS b (E₁.Ψ₃.eval x) (E₁.preΨ₄.eval x) n = (E₁.preΨ' n).eval x * if Even n then b else 1`; and the
explicit `E₁.Ψ₂Sq.eval x = 4x³ − 4x`, `E₁.Ψ₃.eval x = 3x⁴ − 6x² − 1`, `E₁.preΨ₄.eval x = 2x⁶ − 10x⁴ − 10x² + 2`.
*Proof.* `normEDS_ofNat`; `preΨ'` unfolds to `preNormEDS' (Ψ₂Sq ^ 2) Ψ₃ preΨ₄`; `map_preNormEDS'` with
`Polynomial.evalRingHom x`; `b ^ 4 = (b ^ 2) ^ 2`. Explicit values: `simp [Ψ₂Sq, Ψ₃, preΨ₄, W₁, b₂, b₄, b₆, b₈]`
as in `DivisionPolyChange.lean`. *Size:* small.

**L9 (x-multiplication formula C(N)).** *Statement.* `N ≥ 2`, `∀ k ∈ [1, N], (k : ℂ) * z ∉ Λ`; `x := ℘z`,
`W : ℤ → ℂ := normEDS (℘'z) (E₁.Ψ₃.eval x) (E₁.preΨ₄.eval x)`, `X k := ℘(k z)`. Then `∀ k ∈ [1, N]`,
`W k ≠ 0 ∧ W (k+1) * W (k−1) = W k ^ 2 * (x − X k)`.
*Proof.* `b := ℘'z ≠ 0` by L7d. Strong induction on `k`. `k = 1`: `W 0 = 0`. `k = 2`:
`W 3 = Ψ₃(x) = b²(x − X 2)` is L7c (+ L8 values, ODE). `k = 3` (only if `N ≥ 3`, so `3z ∉ Λ`):
the goal is `preΨ₄(x)·b² = Ψ₃(x)²·(x − X 3)` (`normEDS_four` is `d * b`): L7a at `(2z, z)` and L7c, then
`field_simp; linear_combination`.
`k ≥ 4`: `IsEllipticSequence.normEDS _ _ _ (k−1) 2 1` unfolded with `IsEllipticNet.rel` gives
`W(k+1)W(k−3) − W k W(k−2) W 2² + W 3 W(k−1)² = 0`; with C(k−1), C(k−2), C(2), L7c and L6 at
`((k−1)z, z)`, `T = x` (i.e. `(x − X k)(x − X(k−2))(x − X(k−1))² = (x²+1)² − X(k−1)·b²`), the goal times
`W(k−3)W(k−2)²` is an identity; cancel (`W(k−3), W(k−2), W(k−1) ≠ 0`). Non-vanishing:
`W(k+1) = W k²(x − X k)/W(k−1)` and `x ≠ X k` by L7b at `(k z, z)` (needs `(k+1)z ∉ Λ`, i.e. `k + 1 ≤ N`).
*Size:* medium.

**L10 (assembly).** *Statement:* `isRoot_preΨ'_x`.
*Proof.* (i) `k z₀ = (ka/p)ω₁ + (kb/p)ω₂ ∉ Λ` for `1 ≤ k ≤ p − 1` (`mul_ω₁_add_mul_ω₂_mem_lattice`; `p` prime,
`(a, b) ≢ 0 mod p`, `ZMod.val_lt`). (ii) `℘((p−1)z₀) = ℘z₀`: `(p−1)z₀ = −z₀ + (aω₁ + bω₂)`
(`weierstrassP_add_coe`, `weierstrassP_neg`). (iii) L9 with `N = p − 1 ≥ 2`, `k = p − 1`:
`W p · W(p−2) = W(p−1)²·0`, `W(p−2) ≠ 0`, so `W p = 0`. (iv) L8 (`p` odd): `W p = (E₁.preΨ' p).eval (℘z₀)`,
and `x p β = ℘z₀` by `unfold x`. For `p = 3` this is C(2) with `W 1 = 1`. *Size:* small–medium.

**Summary.** 10 lemmas: L5 large; L1, L4, L9 medium; L3, L6, L10 small–medium; L2, L7, L8 small
(rough total 600–900 lines). Hardest: L5 (with L4). UNVERIFIED: the Lean behaviour of `fun_prop` for
`fun u ↦ ℘(u + v)` and of the order bookkeeping in L4/L5 (sizes are estimates); (Q) for a general
lattice (only the square lattice is checked; L6 uses the square-lattice half-period values).
**Reusable for (K)** (§3.2, K3): L1 (`ζ(u+v) − ζ(u) − ζ(v) − ½(℘'u − ℘'v)/(℘u − ℘v)` is elliptic in `u`), L2,
L3, L4 (template; `ζ` needs a simple-pole analogue), L6/L7a. The difference formula
`(℘(u+v) − ℘(u−v))(℘u − ℘v)² = −℘'u℘'v` (needed with L7a for the full addition formula, hence for
K3) is **not** in this plan: same proof as L5 with an odd variant of L4 and `℘''' = 12℘℘'` (from L3);
its constant is `0` by oddness.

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
