# Theorem (V₀) and the scope of the cusp argument

[Issue 4](https://github.com/rtakloo/formalization/issues/4) · [arXiv:2612.37749v1][v1], 22 December 2026, printed pp. 2, 4, 85 and 166–167.

**Finding.** The bounded-degree Theorem A at the cited commit has the hypotheses and quantifier order needed for Lemma A.1. The rational-point specialization works at statement level. Two line references on p. 166 need correction. The external proof has a solution body and a published verification report. I did not rerun Lean, check the proof dependencies independently, or formalize the specialization.

## Editions and evidence

I read [Main.lean 44–65][main], its imported [Statements.lean][defs], the [challenge][challenge] and [configuration][config] at openai/math family 383, commit `d8a83e95f2784780115951f4e26343f0de305676` [56]. The declaration is `OAI.NumberTheory.Vojta.truncated_height_inequality`. The [MIT-hosted challenge][copy] in [75] matches the pinned challenge byte for byte. A separate reader independently compared the theorem, definitions, Appendix A and MIT line references and reached the same conclusions.

* **Correct p. 166.** Replace 252–262 by **282–292** for the challenge signature. Line 293 has the placeholder. The earlier range runs into `IsOrder`. Replace 161–183 by **182–204** for the counting model, good primes, hits and count. Use 163–175 for the minimal field and discriminant.
* **Proof status.** Main 45–55 states the same theorem. Lines 56–65 apply `Geometry.truncatedInequality`, transfer normal crossings, line, bigness, model and Weil predicates, then use uniqueness of field data and the counting comparison. This is separate from the challenge's `sorry`. The [Sutherland report][mit], updated 15 December 2026, identifies Lean 4.34.1 and Mathlib d13f23b7. It reports passing comparator checks for TruncatedVojta and only propext, Classical.choice and Quot.sound in its axiom check. The report distinguishes this revision from the earlier comparator failure. These are reported checks. The mathematical interpretation below is a separate reading. I did not rely on the alternate project [1].

## Hypothesis comparison

Numbers in the first column refer to the pinned challenge. Compare v1 §18 (18.1) and Appendix A, Lemma A.1. The external K is v1's F.

| Theorem A or definition | Specialization and verdict |
|---|---|
| 283–284, number field, scheme, smooth proper map to Spec K, integral source | Take the structural morphism. Projective implies proper and geometrically integral implies integral. Smoothness is explicit. No positive-dimensional or general-type condition in A. |
| 90–103, 285, normal crossings ideal | Use the unit ideal. Smooth local rings admit regular parameters. Use the identity étale map and the empty subproduct of those parameters, with n = 0. The support is empty. |
| 110–148, log canonical bundle | The divisor line has section 1 on the trivial line. The chosen log canonical object is isomorphic to det Ω¹, via the canonical and divisor-line characterizations. Transport the height across that isomorphism. The choice by epsilon does not give definitional equality. |
| 39, 72–78, 286, line and Big | A = L very ample is invertible. For d = dim X, Hilbert polynomial growth with positive leading coefficient gives n^d ≤ C h⁰(X,L^n) eventually for some natural C, hence frequently as required. |
| 182–204, 287, counting model | Projective closure over the integers gives a proper generic-fiber model with no excluded finite primes needed. In general omit primes over S₀. A hit requires reduction into the closure of the support image. That closure is empty, so every term of the truncated sum is zero. |
| 287–288, degree, tolerance, exceptional set | Fix r = 1 and ε > 0. A gives closed Z unequal to the whole space containing the support before either height is chosen. Take E_V = Z. No uniformity in ε or varying models is required. |
| 206–276, 289, two Weil heights | Use proper models over the full integer ring for each line, separately from the counting model. Realize the line as a difference of very ample lines, restrict O(1,−1) from the product closure, choose stalk bases and conjugation-invariant continuous Hermitian metrics. The positive scale is the image norm of the basis. Multiplying by the absolute frame coordinate gives the required continuous frame norm. |
| 163–172, 274–276, 290–291, points and fields | The constant follows both heights and precedes all algebraic points and all P. Each P includes descent and minimality inside the algebraic closure. This does not quantify over arbitrary larger fields. For a rational point the bottom intermediate field gives a descent of relative degree one, and its image must be outside Z. |
| 174–175, 201–204, 256–276, 292, inequality | The discriminant is log of the absolute discriminant divided by absolute degree. Hits have weight log Nw divided by that degree, once per prime. The right side adds ε times the auxiliary height and one constant. Signs and denominators agree. |

**Height check.** For the coordinate-one vector and model frame coordinate u at w, the order is ord_w(1/u). The multiplicative valuation in `IsOrder` is exp(−ord). The numerator adds finite orders times log Nw and subtracts the archimedean log norms with multiplicity one or two. Divide by the absolute degree. Frame changes are units. The product formula eliminates the vector choice and extension multiplies numerator and denominator equally. For these model heights the bound in `Weil` is zero simultaneously for all points and minimal descents. These geometric constructions and identifications are mathematical steps in Appendix A, outside the bare signature comparison.

On F-points multiply by n_F = [F:ℚ]. The result is

    h_KX(x) ≤ ε h_L(x) + log |disc F| + n_F C.

The fixed discriminant is absorbed in O(1). Changing either adelic metric gives bounded logarithmic differences on the compact local spaces at the finitely many relevant places. Hence the constant may depend on metrics and E_V stays fixed. This yields exactly the order of choices in (18.1).

## Which arguments use (V₀)?

| Case of Theorems 1–2 | Route in v1 |
|---|---|
| (S), connected solvable | No. The unipotent and toric arguments and the mixed conclusion on pp. 49–50 use §§6–9, including Propositions 6.1 and 8.4. |
| (H), the stated homogeneous spaces | No. The conclusion on p. 76 uses Proposition 4.3 with Proposition 15.1. |
| General (G), semisimple group | Yes in the general proof. Lemma 26.2, pp. 104–105, applies (18.1) to the smooth projective resolution of the geometrically integral tuple component, not just the original compactification. When dim W ≥ 2k the lower bound exceeds 2 log(x∗) − O(1). The embedding height is ≤ c log(x∗) + O(1). Taking 0 < ε < 1/(1+c) gives an upper bound log(x∗) + O(1) off a proper closed set, contradicting density at arbitrarily large thresholds. See the cusp route through Proposition 27.1, Theorem 23.1 and Theorem 21.3 on pp. 131–132. |
| Compact adelic quotient in (G) | No. Corollary 21.4, pp. 97–98, uses anisotropy of every F-simple factor and compactness to supply the required estimate. |
| Example 36.1 | No. Over ℚ blow up ℙ³ along the right-stable line a = b = 0 in the determinant quadric for PGL₂. Proposition 36.2, pp. 136–137, supplies (21.2) directly. This exemption is specific to the example. |

## Proposed MC-07 amendment

Record the pinned statement and its specialization as independently compared, replacing the digest-only qualification for that comparison. Retain the external proof as verified according to [75] and the local formal application as open. Correct both Appendix A locators above. Repeat the p. 2 disclosure beside both theorems, specifying that the general (G) cusp proof uses [56, Theorem A] through Lemma A.1 and Lemma 26.2, with the four independent routes listed above. This audit does not certify the other steps of those routes.

[v1]: https://arxiv.org/pdf/2612.37749v1
[main]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean#L44-L65
[defs]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Statements.lean#L91-L288
[challenge]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L293
[config]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.json
[copy]: https://math.mit.edu/~drew/vojta/logs/TruncatedVojta.lean
[mit]: https://math.mit.edu/~drew/vojta/#TruncatedVojta
