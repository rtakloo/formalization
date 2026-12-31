# Local estimates and their sources

The [v1 local calculation](https://arxiv.org/pdf/2612.37749v1#page=22) uses a single enlarged exceptional set for the twisted and untwisted applications. The deductions below are conditional. The geometric realizations and uniformity checks are still required. The external results are recorded as literature inputs and are never declared as project axioms.

## Residues and purity

We used the indexed [31 October 2019 draft by Colliot-Thélène and Skorobogatov](https://wwwf.imperial.ac.uk/~anskor/brauer.pdf#page=1). The references below use that draft's numbering. Direct retrieval of the Paris-Saclay copy failed. We have not checked page numbers against the printed edition.

* For a regular integral scheme and dense open U, the restriction on ℓ-primary Brauer groups is injective. Its image is the kernel of the residues along every irreducible divisor in the complement, for ℓ invertible throughout the scheme. [Theorem 3.7.2, (3.12), p. 94](https://wwwf.imperial.ac.uk/~anskor/brauer.pdf#page=94)
* Let Y be a regular irreducible divisor on a regular scheme and take a morphism from a regular integral scheme with image meeting the complement. For each irreducible divisor in the pullback of Y, the residue of the pulled-back class is the restricted residue times the divisor multiplicity. The class must be ℓ-primary on the complement, with ℓ invertible on the target. [Theorem 3.7.4, p. 96](https://wwwf.imperial.ac.uk/~anskor/brauer.pdf#page=96)
* For a henselian discrete valuation ring with finite residue field, the Witt residue followed by evaluation on Frobenius gives the local invariant in ℚ/ℤ. [Theorem 3.6.2 and Corollary 3.6.3, pp. 91–92](https://wwwf.imperial.ac.uk/~anskor/brauer.pdf#page=91)

For the application, work prime by prime in the torsion order and remove all places dividing it. On the regular model retain just the smooth part of one divisor away from all other branches. Verify that the class extends on its complement and the residue extends on the divisor. Pull back along the integral point. First contact has multiplicity one. Match the Witt residue sign with local reciprocity and the exponential defining the actual phase. In the global argument identify all boundary divisors, take account of constant classes in the chosen quotient, and prove that a constant residue induces the trivial ideal character exactly when the residue vanishes. These checks are open.

## Uniform counts on the retained opens

Write π_d for the size of projective d-space over the field of q elements. For a geometrically integral projective variety of dimension d and degree e, the absolute error from π_d is bounded by

    (e−1)(e−2) q^d / √q + C₊ q^d / q.

One can bound C₊ by 9 · 2^m · (mδ+3)^(N+1) for a presentation in projective N-space with m equations of degrees at most δ. [Ghorpade and Lachaud, arXiv:0808.2169v1, Theorem 11.1, p. 35](https://arxiv.org/pdf/0808.2169v1#page=35) For a projective algebraic set, the point count is at most its degree times π at its dimension, with degree summed over the irreducible components over the base field. [Proposition 12.1, p. 38](https://arxiv.org/pdf/0808.2169v1#page=38)

[The open count](../Manin/OpenCounts.lean) bounds π_d − q^d by 2q^d/q and accounts for a deleted locus of dimension at most d−1. In dimension zero the deleted locus must be empty. Bound the degrees of closures and deleted loci uniformly over all good primes and all twists. Control C₊ by a uniform presentation type or a separate estimate. Verify these bounds on the actual models.

For a cyclic cover, let H be its geometric image, k the number of lifts for a matching point and m the number of geometric components of the twist. Check that each twist used for counting has m components defined over the residue field, that k = m |H|, and that a mismatched point has no rational lift. The twists must keep the same geometric monodromy away from the exceptional set. Prove the trace of the residue on a point is a fixed unit times a character nontrivial on H. Then [the phase estimate](../Manin/FrobeniusAverage.lean) and [the ordinary count](../Manin/ResidueTotal.lean) both have error at most the error for the total lift count divided by m. The character sign and the identification of the actual finite covers remain open.

## Integral points and first-order lifts

For the general homogeneous determinant branch, to realize the numerical witnesses of [OrderFormulas](../Manin/LocalModels.lean), identify the normalized quotient of group orders, show the matrices have finite range and prove the trace relation and the quadratic precision of both group order expansions. We still need Lang's theorem in the homogeneous orbit calculation, the connected group order argument, the lattice sequence and the precise measure normalization. [The equal normal parts](../Manin/LiftIntegral.lean) require a smooth reduction calculation, including full fiber mass and nullity of the deleted divisor in the local integration space. No global normal crossings assumption is used here.

## The distinct normalization in Lemma 8.3

In the solvable case the local density on a residue disk contains the positive torus factor L = 1 / det(1 − Frob/q). For the split one-dimensional torus it is q/(q − 1). A finite family of determinant polynomials in 1/q cannot express this function on infinitely many distinct primes. The reference mass is exactly one because the normalized count of integral group points supplies the reciprocal of L.

The [order hypotheses](../Manin/LocalModels.lean) distinguish this case from the determinant ratio with trace cancellation in Lemma 3.2. The [reciprocal estimate](../Manin/TorusReciprocal.lean) proves the same first-order control of L using eventual nonvanishing, and the reference mass error vanishes. The local contact estimates use these two bounds and continue to use the same L on the residue disks. The unipotent application uses the original zero-dimensional determinant formula. One must still construct the integral models, prove the count and identify the normalized metric measure and Frobenius action in the application to the torus.
