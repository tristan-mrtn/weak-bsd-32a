# Prior work: non-vanishing of L(E_p, 1), p ≡ 3 (mod 8) — literature check (2026-12-11)

Scope: literature check only; no code or proof changed. Search was stopped early at the
coordinator's request, so several items are incomplete (marked). Levels used:

* **VERIFIED** = I opened the page/PDF and read the passage quoted or summarised.
* **LIKELY** = inferred from a secondary source or from a statement I read, not checked in the
  primary source.
* **NOT FOUND** = not found *in what we searched*. This is not a claim of novelty or of absence.

Curve: `E_p : y² = x³ − p²x` (congruent-number curve of `n = p`; it is also `p y² = x³ − x`).

## 1. Reports of errors or gaps in Razar 1974 or in [BSD II §4]

* **VERIFIED (bibliography).** Razar, *The non-vanishing of L(1) for certain elliptic curves with no
  first descents*, Amer. J. Math. 96 (1974) 104–126, DOI 10.2307/2373583, MR 360596 (reviewer
  J. W. S. Cassels), Zbl 0296.14015. The companion paper on Ш[2] is **also 1974**, not 1977: Razar,
  *A relation between the two-component of the Tate–Šafarevič group and L(1) for certain elliptic
  curves*, Amer. J. Math. 96 (1974) 127–144, DOI 10.2307/2373584, MR 360597, Zbl 0296.14016.
  Sources: zbMATH Open API `https://api.zbmath.org/v1/document/3463797` and `.../3463798`.
  MR numbers come from the MathSciNet mref tool (`https://mathscinet.ams.org/mathscinet-mref`).
* **NOT READ.** The Razar paper itself (JSTOR blocked the request) and the MathSciNet review text
  (paywalled). zbMATH has no review text for either Razar paper.
* **NOT FOUND.** No erratum, correction or reported gap for Razar 1974 or for BSD II in: zbMATH (search
  `ti:erratum au:Razar` is empty, and zbMATH lists no later corrigendum for BSD II, Zbl 0147.02506),
  general web searches, or the citing papers I opened (below). The papers that cite Razar treat his
  results as established:
  * Tunnell 1983, Prop. 6 remark: his criterion is "equivalent to those considered by Razar in
    [16, Theorem 2]" (VERIFIED, p. 332).
  * Evink–Top–Top (arXiv 2105.01450, §1) derive the `p ≡ 1 (mod 8)` criterion from Razar's Thm 2
    (VERIFIED).
  * Dalawat (arXiv 2201.11071, Theorem 40) credits "Genocchi 1874; Razar 1974" with "p ≡ 3 (mod 8)
    ⇒ p not congruent" (VERIFIED).
  * Zhao 2001, as summarised in Lemmermeyer's zbMATH review, says it "generalizes results obtained by
    Razar" (VERIFIED, review text).
* **VERIFIED: [BSD II] is openly readable and I read §§3–4.** Birch and Swinnerton-Dyer, *Notes on
  elliptic curves II*, J. reine angew. Math. 218 (1965) 79–108, scanned at GDZ:
  `https://gdz.sub.uni-goettingen.de/dms/resolveppn/?PPN=GDZPPN002181169` (via
  `https://eudml.org/doc/150676`). IIIF page images are at
  `https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN243919689_0218:000000NN/full/1100,/0/default.jpg`,
  with NN = journal page + 4. Contents relevant to us:
  * §3 (pp. 84–87) gives finite formulae for `L_D(1)`, `Γ_D : y² = x³ − Dx`. They use `℘` with
    periods `ω, iω` and `℘'² = 4℘³ − 4℘` (`ω = 2.6220575…`, the same normalisation as our `ϖ`).
    * (3.14), for `D ≡ 1 (mod 4)`: `L_D(1) = (iω/2Δ) Σ_β ((β(2+2i))/D)₄ · 1/(℘(βω/Δ) − i)`. This
      is the shape of our R 2.16 (§3.2 of `twist-central-value.md`). The factors `((2+2i)/D)₄` and
      `((1+i)/D)₄` agree for `D = p²`, `p ≡ 3 (mod 4)`.
    * (3.13) is an alternative with `℘/(℘² − 2℘ − 1)`.
    * `L_1(1) = ω/4` is stated (p. 86).
  * §4 "Proof of integrity" (pp. 87–92), **Theorem 1**: for `D > 1` fourth-power-free and not
    divisible by 4, `D^{1/4} L_D(1)/ω` and `(4D)^{1/4} L_{−D}(1)/ω` are rational integers. This
    covers `D = p²`, so `S_p ∈ ℤ` (our §4 "reconstruction") is exactly BSD Thm 1.
    * Proof structure: Lemmas 1–5 ("integrity … entirely elementary") come first.
      * Lemma 4 is a 2-adic estimate for division values: `2^{−λ}φ(Δ){℘(βω/Δ) − ℘(γω/(1+i)^r)}²`
        is a unit, with `λ = 1 − 2^{1−r}`.
      * Lemma 5: `2^{3/4} Δ ω^{−1} L_D(1)` is an algebraic integer. Its proof uses
        `℘² + 1 = 2^{3/2}ϑ/φ²(Δ)`, `℘ + 1 = 2^{1/2}ϑ/φ(Δ)`, …
    * Then rationality: Lemmas 6–7 and the Corollary use the Kronecker Jugendtraum (class field
      theory) to show `D^{1/4}ω^{−1}L_D(1) ∈ ℚ(i)`.
    * Conclusion (p. 92): the result is rational with denominator dividing `(2Δ)^{3/4}`, hence an
      integer.
  * I saw no gap in the parts I read. I did not check every line.
  * Note: BSD's per-term valuation `v(℘² + 1) = 3/2` for odd-order division values matches our
    `v(κ) = 3/2` in §5ter. BSD give only "unit times power of 2" for each term, with a unit that
    depends on β. A uniform congruence, needed to sum the terms, is not in BSD §4 as far as I read.

## 2. Other proofs that L(E_p, 1) ≠ 0 for p ≡ 3 (mod 8)

* **VERIFIED: Tunnell, Invent. Math. 72 (1983) 323–334, DOI 10.1007/BF01389327.** Scan:
  `https://gdz.sub.uni-goettingen.de/dms/resolveppn/?PPN=GDZPPN002099403` (via
  `https://eudml.org/doc/143024`).
  * p. 329: for squarefree `n ≡ 3 (mod 8)`, `a(n)² = β₃² L(Eⁿ,1) n^{1/2}` with `β₃² = 4/β`, where
    `β = 2.62205…`. The constants are calibrated with BSD II Table 1. The proof uses Waldspurger.
  * **Prop. 5 (p. 332):** "Let p be a prime congruent to 3 modulo 8. Then a(p) ≡ 2 (mod 4), so that
    p is not a congruent number." The proof is a short count of representations
    `p = x² + y² + 2z²`, with characters.
  * Combining the two (my arithmetic): `S_p = √p L(E_p,1)/ϖ = a(p)²/4`, which is odd and nonzero.
    So Tunnell already gives non-vanishing for p ≡ 3 (mod 8), and **S_p is a perfect square**.
  * Table 1 (p. 331) lists `a/σ₀ = 1, −1, −1, 3, 1` for `p = 3, 11, 19, 43, 59`, so `S_p = 1, 1, 1,
    9, 1`, matching our numerics.
  * The proof is not elementary: it rests on Waldspurger's theorem and the Shimura correspondence.
* **VERIFIED: Tian–Yuan–Zhang, *Genus periods, genus points and congruent number problem*, arXiv
  1411.4728 (Theorem 1.1, p. 3).** For `n ≡ 1, 2, 3 (mod 8)`, `L(n)` is an integer and
  `L(n) ≡ Σ ∏ g(d_i) (mod 2)`, with `g(d) = #2Cl(ℚ(√−d))`.
  * For `n = p ≡ 3 (mod 8)` the sum reduces to `g(p)`, which is odd because the class number of
    `ℚ(√−p)` is odd. So `L(p)` is odd and nonzero (my specialisation).
  * Their Corollary 1.4 ("n ≡ 3 (mod 8) with A₁(n)") covers it explicitly. The method is
    Waldspurger and Yuan–Zhang–Zhang (heavy). Published version: not checked.
* **VERIFIED: Burungale–Tian, *The even parity Goldfeld conjecture: congruent number elliptic curves*,
  arXiv 2104.06732.** Cor. 4.5: for `n ≡ 1, 2, 3 (mod 8)`, `L(n) ≠ 0 ⇔ corank Sel_{p^∞} = 0`
  (p-converse, including p = 2). For `p ≡ 3 (mod 8)` the 2-Selmer group is trivial, which gives
  another (very heavy) route. That last step is my inference.
* **LIKELY: Zhao, *A criterion for elliptic curves with lowest 2-power in L(1)*, Math. Proc. Camb.
  Phil. Soc. 121 (1997) 385–400, DOI 10.1017/S0305004196001247** (abstract page read on Cambridge
  Core; paper not read).
  * Rhoades (arXiv 0706.4344, Thm 6.1, VERIFIED quotation) states Zhao's Theorem 2: for
    `n = p₁⋯p_m`, `p₁ ≡ 3 (mod 8)`, `p_j ≡ 1 (mod 8)`, the 2-power in `L(ψ̄,1)/Ω` is `≥ 2m − 1`,
    with equality iff `G(n)` is odd.
  * With `m = 1` (one-vertex graph, presumably odd) this re-proves Razar's case. The method is
    elementary: the Eisenstein-series sum plus induction on the number of prime factors.
  * Follow-ups: Zhao 2001 (MPCPS 131, 385–404), 2003 (MPCPS 134, 407–420), 2005 (Acta Math. Sin.
    21). Coates–Kim–Liang–Zhao, arXiv 1303.5218 (VERIFIED intro), calls this "the rather elementary
    method" and treats CM fields other than ℚ(i). Coates–Li–Tian–Zhai, PLMS 2015, arXiv 1312.3884:
    X₀(49) twists, Zhao's method and Waldspurger.
* **Elementary non-L-function proof of finiteness only (VERIFIED, secondary sources).** Genocchi
  1855/1874 and Nagell 1929 show `p ≡ 3 (mod 8)` is not congruent by descent (Evink–Top–Top §1).
  This gives `E_p(ℚ)` finite but not `L ≠ 0`.

## 3. Our simplification and the ℤ[i] model with s² = 1 − 2i

* **Model.** Our substitution `x = (1 − 2iX)/s`, `s² = 1 − 2i`, is Razar's (R 3.5) as transcribed in
  `twist-central-value.md` §5.1/§5ter. I could not open Razar to confirm. BSD II §4 works with
  `℘(γω/(1+i)^r)` and does not use this model (VERIFIED, pp. 87–90).
  * The weight-transformation law for division polynomials under `x = u²X + r` is standard in
    substance, but I did not locate a citable statement (NOT FOUND in what we searched).
* **"Only one 2-adic valuation is needed."**
  * Razar's own Thm 1(iii), as quoted in our doc, is "L/ω is a 2-adic unit", which already implies
    non-vanishing. So the logic "algebraic plus a 2-adic unit implies nonzero" is LIKELY already
    implicit in Razar.
  * Zhao's and Tunnell's arguments are likewise 2-adic (mod 4 or exact 2-power).
  * Our specific point is that rationality and integrality at odd primes (BSD §4, class field theory)
    can be skipped and only `v(A) = 1/2` from (K) is needed. That is NOT FOUND as an explicit remark
    in what we read.
* **Cotangent-series and theta functional-equation proof of (K) instead of Kronecker's limit formula.**
  NOT FOUND (not searched in depth).

## 4. Formalisations

* **VERIFIED: Mathlib `Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`** (A. Yang,
  2025). It defines `PeriodPair.weierstrassP`, with periodicity, parity, meromorphy and
  `℘'² = 4℘³ − g₂℘ − g₃`. Read from
  `https://raw.githubusercontent.com/leanprover-community/mathlib4/master/...`.
  * Mathlib's `docs/1000.yaml` lists Tunnell's theorem as "formalised without proof in the
    formal-conjectures repo".
  * NOT FOUND in Mathlib: congruent numbers, Eisenstein–Kronecker, L(E,1).
* **VERIFIED: google-deepmind/formal-conjectures.**
  * `FormalConjectures/Wikipedia/CongruentNumber.lean` states Tunnell's theorem (both parities) with
    `sorry`, marked "research solved", and its converse as "research open". `not_congruentNumber_1`
    links to an external Lean proof.
  * `FormalConjectures/Millennium/BSD.lean` defines `WeakBSD`/`StrongBSD` (sorry).
* **VERIFIED: GitHub Lean repos (READMEs read).**
  * `EulersMules/congruent-numbers` formalises Genocchi's theorem: for p ≡ 3 (mod 8), rank 0 /
    `E_p(ℚ)` finite by 2-descent. This is **the finiteness half of our result, by descent, with no
    L-function**.
  * `joelcanary/congruent-number-curves-lean`: torsion and "congruent ⇔ positive rank"; says
    "nothing about BSD or Tunnell".
  * `joelcanary/lean-theorems-around-millennium-problems`: parity of Tunnell's counts, `a_p` of
    twists, 1 not congruent.
  * `GrgAakash/tunnell-two-to-one-map`: takes Tunnell as a hypothesis.
  * `MichaelStollBayreuth/EllipticCurves`: Mordell–Weil and explicit 2-descent, sorry-free.
  * `FormalCommons/congruent-numbers`: elementary theory; its plan README mentions no L-functions.
* **VERIFIED: Isabelle AFP.**
  * `Elliptic_Functions` (Eberl, Li, Bordg, Paulson): ℘, ζ, σ, `G_n` (including `G₂`), Legendre's
    relation, theta inversion formulas.
  * Also `Modular_Forms`, `Dirichlet_L`, and `Elliptic_Curves_Group_Law`.
  * NOT FOUND there: Hecke/elliptic-curve L-values, Eisenstein–Kronecker, BSD-type statements.
* Coq: Bartzia–Strub, ITP 2014 (elliptic-curve group law / Picard group), known only from search
  snippets; the pages were blocked. NOT FOUND: any L-value work.
* **Conclusion for 4.** In what we searched, we found no formal proof of a non-vanishing statement
  for L(E,1) of any specific elliptic curve, nor of Tunnell's theorem. Not exhaustive: arXiv/ITP
  proceedings and Coq/HOL were barely searched.

## References opened (URLs/DOIs)

* zbMATH API: https://api.zbmath.org/v1/document/3463797, /3463798, /1052846, /1679467, /1990995,
  /6406263, /6382810
* MathSciNet mref: https://mathscinet.ams.org/mathscinet-mref (MR360596, MR360597, MR179168)
* BSD II (GDZ scan): https://gdz.sub.uni-goettingen.de/dms/resolveppn/?PPN=GDZPPN002181169 ;
  https://eudml.org/doc/150676
* Tunnell 1983 (GDZ scan): https://gdz.sub.uni-goettingen.de/dms/resolveppn/?PPN=GDZPPN002099403 ;
  https://eudml.org/doc/143024 ; DOI 10.1007/BF01389327
* Zhao 1997 abstract: https://www.cambridge.org/core/product/identifier/S0305004196001247/type/journal_article
* arXiv: 2201.11071 (Dalawat), 2105.01450 (Evink–Top–Top), 1411.4728 (Tian–Yuan–Zhang),
  2104.06732 (Burungale–Tian), 1303.5218 (Coates–Kim–Liang–Zhao), 1312.3884 (Coates–Li–Tian–Zhai),
  0706.4344 (Rhoades), 1911.04532 (Kezuka–Li, abstract only; no mention of Razar)
* Mathlib: https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean ;
  .../docs/1000.yaml
* formal-conjectures: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/Wikipedia/CongruentNumber.lean ;
  .../FormalConjectures/Millennium/BSD.lean
* AFP: https://www.isa-afp.org/entries/Elliptic_Functions.html (+ Modular_Forms, Dirichlet_L,
  Elliptic_Curves_Group_Law)
* GitHub READMEs: EulersMules/congruent-numbers, joelcanary/congruent-number-curves-lean,
  joelcanary/lean-theorems-around-millennium-problems, GrgAakash/tunnell-two-to-one-map,
  MichaelStollBayreuth/EllipticCurves, FormalCommons/congruent-numbers(-plan)
