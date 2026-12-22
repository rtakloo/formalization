# Classical formalization on 22 December 2026

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*.

The source for this review is the December 22, 02:14:57 CST revision
(SHA-256 `fa316e6148fe0c4b86975dadc2b7c10dd676298a1bf2debeef2b18e6017e6a6d`).
The Lean parent is `39b17423aaca9bf3fc7146a3598a541395fffa5d`.
All 679 original module sources are preserved. The three new modules
add 17 public results, giving 682 modules and 5,426 indexed theorems.
Historical notes and logs elsewhere in this project apply to their own dates.

## Reading the results

- [Claims](Claims.md) preserves all 38 statement blocks in the original register, including the ten outside the classical part. [Submission.tsv](Submission.tsv) gives current line ranges.
- [Final.tsv](Final.tsv) is a list of 59 declarations associated with the 28 classical items. A single item can have several components or alternative formulations. The table includes supporting identities. The broader regression set includes 656 declarations.
- [The exact theorem types](../verification/statements.txt), [the hypotheses](Premises.tex) and [the application evidence](../verification/final.tsv) must be read together. The proof checker verifies deductions under the supplied hypotheses. A successful check does not establish a number theoretic interpretation.
- A sequence in these results may vary arbitrarily with the admissible weight and twist. To read a uniform conclusion, fix the constants and tests first. Failure of uniformity at a fixed positive tolerance gives an increasing sequence of bad weights with an admissible choice at each weight, contradicting the sequential assertion. This argument requires all such sequences in the intended family to admit the stated data and external inputs. No construction of the Hecke basis, analytic continuation or Legendre family is claimed.

## Main changes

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

`Rank.Test a g` requires smoothness on the line and a c < a with g = 0
on [c,∞). The constant profile 1 on [0,a] has no such extension.
The manuscript's monomial and polynomial statements both allow this
example. For that wider class consult the analytic supplement. A formal
extension would need, for example, a uniform bound for the translated
squarefree measures against the zero extension, followed by the
mean-square approximation argument. The limit for a fixed cutoff alone
does not justify taking the cutoff to depend on the weight. The
optimization for Theorem 21.1 only requires the existing cutoff family.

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
article. The axiom test takes the union over project theorems including
private and generated proofs. It is compatible with arbitrary explicit
parameters. Sections 22–30 have no coverage claim in this review.
