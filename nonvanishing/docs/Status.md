# Classical formalization on 22 December 2026

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*.

## Manuscript revision

The current manuscript is `Quadratic_Twists_Submission_2026-12-22_10-41-37_CST.tex` (94 pages).
Its source SHA-256 is `187c6a9f43aa7fac0dc0346617cb036c74308a9f25ef9764b5b0c23820be444a`.
The corresponding bibliography is `Quadratic_Twists_References_2026-12-22_10-41-37_CST.bib`, archived as [Submission.bib](Submission.bib), SHA-256 `c6c661331423212b43f532239b5571b6a5735e917499e3d19d819e84c44a5d97`.
Remark 1.6 on page 6 cites proof revision [`64f7b49167`](https://github.com/rtakloo/formalization/tree/64f7b49167c2e230a89b7a0c44d179080fa2a5ca/nonvanishing).
The full commit is `64f7b49167c2e230a89b7a0c44d179080fa2a5ca`.
The current documentation uses the page numbers and line ranges of that manuscript.

| Manuscript location | Corresponding record |
| --- | --- |
| Remark 1.6, p. 6, lines 456–488 | [Verification notice](PaperStatement.tex) and [premise register](Premises.pdf) |
| Theorem 21.1, p. 59, lines 4564–4583 | [Rank bounds](Claims.md#item-21-1) |
| Proposition 21.2, p. 60, lines 4642–4653 | [Smooth profiles](../QuadraticTwists/ZZPolynomialProfiles.lean#L95) and [continuous profiles](../QuadraticTwists/ZZPolynomialProfiles.lean#L68) |

The 10:41:37 CST revision adds [direct citations and comparisons](External.md#iwaniec-and-sarnak)
and uses one-inch margins. The register records 142 [citation locations](SubmissionCitations.tsv)
for 60 entries. The [09:35:46 CST revision](https://github.com/rtakloo/formalization/tree/a5c513aa131ad6a13fb78c79a65f587eded8fe22/nonvanishing/docs)
has source SHA-256 `fbb29864f77bfe0c5057c756126e45c04cfd07e0afab2633083897f410131417`.
The 38 result statements, 451 displays and formal verification remark are byte-identical across the two versions. All original inline formulas occur in order, and the 190 labels retain their numbering. Page numbers refer to the distributed PDF. Typesetting with another engine can change pagination.

The `December22_input_lines` column of [Submission.tsv](Submission.tsv) refers to
the 08:33:31 CST source, SHA-256
`7394055dc4a0206de4eb24866110bef1be1cca97f572eac92801621c00804355`.
Use `submission_lines` for the current source.

The proof commit extends `ada147a29d0cbaba8a769eb0891bab76b1af3584`
by nine modules and 54 indexed theorems. The 682 earlier module sources are
unchanged. The project now has 691 modules and 5,480 indexed theorems.
Older notes and logs refer to their own revisions.

## Reading the results

- [Claims](Claims.md) reproduces all 38 statement blocks with the current page numbers, including the ten outside the classical part. [Submission.tsv](Submission.tsv) gives current line ranges.
- [Final.tsv](Final.tsv) is a list of 61 declarations associated with the 28 classical items. A single item can have several components or alternative formulations. The table includes supporting identities. The broader regression set includes 658 declarations.
- [The exact theorem types](../verification/statements.txt), [the hypotheses](Premises.tex) and [the application evidence](../verification/final.tsv) must be read together. The proof checker verifies deductions under the supplied hypotheses. A successful check does not establish a number theoretic interpretation.
- A sequence in these results may vary arbitrarily with the admissible weight and twist. To read a uniform conclusion, fix the constants and tests first. Failure of uniformity at a fixed positive tolerance gives an increasing sequence of bad weights with an admissible choice at each weight, contradicting the sequential assertion. This argument requires all such sequences in the intended family to admit the stated data and external inputs. No construction of the Hecke basis, analytic continuation or Legendre family is claimed.

## Proposition 21.2 on the closed interval

[ZZPolynomialProfiles](../QuadraticTwists/ZZPolynomialProfiles.lean)
states the two conclusions together in `polynomial_moments_smooth`.
The profiles g and f are independent real functions with
`ContDiffOn ℝ ∞` on `Set.Icc 0 a`. No condition is imposed at either
endpoint or on the values outside the interval. The proof applies
`polynomial_moments_continuous`, which needs only continuity on that
interval. In particular it includes g = 1. The printed assertion retains
smoothness. See the discussion of uniformity above and the description of local modes below.

1. [ZZBase](../QuadraticTwists/ZZBase.lean) and
   [ZZStrip](../QuadraticTwists/ZZStrip.lean) keep the value at a.
   The divisor cutoff includes equality. Replacing a profile by zero
   strictly above a leaves each sampled coefficient unchanged.
2. For any d > 0, the common measure eventually has mass at most a+1
   and CDF F satisfying |F(t)−t| ≤ d on [0,a]. With F zero for t < 0,
   the mass F(t)−F(t−d) is at most 3d for every t ≤ a. This includes
   the case t−d < 0 ≤ t, where the upper bound F(t) ≤ t+d suffices.
   At t = a−u this controls the strip after every shift u ≥ 0.
   For profiles bounded by C and differing by at most d before the
   strip, the common weighted absolute error is at most (a+1+6C)d.
   The mixed bound applies the product difference identity separately
   at the two shifts.
3. [ZZSingle](../QuadraticTwists/ZZSingle.lean) and
   [ZZMixed](../QuadraticTwists/ZZMixed.lean) use the exact arithmetic
   expansions. Removing excluded indices in an absolute sum is legitimate
   by positivity. At each fixed derivative order the total absolute tuple
   weight stays bounded independently of profiles and shifts. This gives
   the uniform bound required by [ZZTransfer](../QuadraticTwists/ZZTransfer.lean).
4. [ZZApprox](../QuadraticTwists/ZZApprox.lean) controls the limiting
   integrals by dominated convergence, including repeated primitives.
   First taper a globally smooth profile near a. Take the arithmetic
   limit for each fixed taper and then send its width to zero.
   Next approximate any continuous profile on [0,a] uniformly by
   polynomials using Mathlib's `exists_polynomial_near_of_continuousOn`.
   The same comparison now has a small error everywhere. There is no
   premise about the rate of convergence for a moving cutoff.
5. [ZZModeLimits](../QuadraticTwists/ZZModeLimits.lean) passes through
   the finite residue sums before identifying them.
   [ZZIdentify](../QuadraticTwists/ZZIdentify.lean) transports the
   identities for the mean and the mixed integral by uniform polynomial
   approximation. The final declarations use the existing arithmetic
   trace estimates. Neither takes `Rank.Test`, a coefficient limit,
   or the supplementary mean-square estimate as a hypothesis.

The separate [analytic supplement](AnalyticDetails.tex) retains the
mean-square proof for comparison. The verification above concerns both
limits themselves. It makes no claim about point sampling on equivalence
classes in L².

## Other classical results

[ZWindowLaws](../QuadraticTwists/ZWindowLaws.lean) obtains the two
laws for the joint windows from the source formulas. The harmonic
weights are raw in this declaration. Their total tends to one by
Petersson at the fixed index 1. Positivity and boundedness of a fixed
continuous local test show that dividing by the total changes the
weighted event expectation by a quantity tending to zero.
The inventory also includes the amplitude bound in Lemma 4.1 and
the dimension and counting conclusions of Theorem 19.2. In that theorem
the paper uses the mixed trace for 0 < α < 1/3 independently of the
logarithm theorem. The Lean dimension proof uses the positive harmonic
mass on rays and restricted trace energy for 0 < α < 1/2. This gives
the stated dimension bound on the entire printed range by a different
argument. It does not verify the independence of the mixed-trace proof.

[ZStationaryPhase](../QuadraticTwists/ZStationaryPhase.lean) supplies
`Cost.divisorBound` and `MellinBounds.inputs_hold` for Lemma 6.1.
In [ZPolynomialMoments](../QuadraticTwists/ZPolynomialMoments.lean) the
four counting applications use `Transfer.from_formulas`, so the
square-index Gram limits and transfer estimates are provided by Lean.
The exponential estimate has constant 32 and holds with the degree fixed
before the weight tends to infinity. The simple-zero estimate gives both
masses at least 37/64 in the limit.

Choose a common degree n of the prescribed parity and pad the shorter
coefficient vector by zeros. The multi-index of a local monomial is
represented by an integer supported on P. The Hecke recurrence gives
a monic basis at each prime, and products use coprime multiplicativity.
The local integral is the unit coefficient by Sato–Tate orthogonality.
In the theorem these coordinates are the input representation. An empty
sum has value zero. The two vectors may also be zero.

`poly_first` and `poly_mixed` derive the two polynomial assertions from
the monomial assertions for smooth profiles. In the mixed identity,
`Residue.identify` gives the product and integral for each ordered pair.
The boundary formula evaluates each mean and continuity justifies the
finite additions in both integrals. The coefficient formula uses
j(j−1) with natural subtraction, which vanishes at j=0,1.
`Modes.polynomial` distributes the finite Hecke sum over the mean.
`polynomial_moments` obtains these monomial inputs from the proved
trace and coefficient estimates, with the same profile restriction as
`moments_free` and without a transfer or clipped-law hypothesis.

## Limits of the correspondence

The earlier theorem `polynomial_moments` retains its cutoff hypothesis.
The two results in `ZZPolynomialProfiles.lean` remove this restriction.
The optimization in Theorem 21.1 continues to use that family.

The seven internal names in the full regression suite are separately
checked against direct binder types. A helper can occur inside a final
proof with its estimates supplied. The positions of the four internal names that do occur are recorded
in the last column of the verification table. For §§20.1, 20.2, 20.4
and 20.5, ProductEstimate supplies integral_bound at the application
of pointwise in mixed_trace. The rank argument supplies expansion_at
and diagonal_bound in RankFree.lean and clipped_coefficients via
clips_of_modes. The other three names are absent from these dependency
sets. See [Premises.md](Premises.md) for details.
`Residue.conditional_rank` is an auxiliary implication involving
coefficient limits under a chosen law. It is not the polynomial
extension. See [Premises.md](Premises.md) for the limitations of
syntactic head matching.

## Reproduction

Use the commands in the [README](../README.md) with the pinned
manifest. The final table is a change detector. Reasons for each
assertion must still be checked against the definitions, hypotheses and
article. The audit computes an axiom set for each of the 9,347 project proofs,
including private and generated declarations. Their union consists of
`propext`, `Classical.choice` and `Quot.sound`. Explicit theorem parameters
remain hypotheses. For Sections 22–30 see the separate [Hilbert verification](../../hilbert/coord/Applications.md).
