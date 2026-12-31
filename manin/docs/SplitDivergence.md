# Reciprocal divergence in Corollary 6.4

[Manin.galois_split_reciprocals](../Manin/GaloisReciprocals.lean) proves that the sum of 1/p over the completely split rational primes of a Galois number field diverges. Here [complete splitting](../Manin/NilSplitting.lean) means that the number of primes over p equals the absolute degree. There is no input on the distribution of primes or ideals.

## Counting ideals in an integral box

Let n be the absolute degree. In [LatticeBox](../Manin/LatticeBox.lean) take the integral basis vectors with coefficients from 0 to m − 1. Choose a single integer B bounding the sum of the absolute values of the basis elements under each complex embedding. Every one of the mⁿ vectors has absolute value at most Bm in each embedding.

Translate by the integer 4Bm. The principal ideals of the translated points have absolute norms between (3Bm)ⁿ and (5Bm)ⁿ. A nonzero difference has absolute norm at most (2Bm)ⁿ. If two points generated the same ideal, its norm would divide the norm of their difference. Thus all mⁿ ideals are distinct.

If the sum of inverse ideal norms converged, the number of ideals of norm at most X divided by X would tend to zero. [IdealDivergence](../Manin/IdealDivergence.lean) uses dominated convergence with majorant 1/N(I) for the term equal to 1/X when N(I) ≤ X and zero otherwise. [LatticeDensity](../Manin/LatticeDensity.lean) contradicts this limit along X = (5Bm)ⁿ.

## From ideals to split rational primes

[PrimeIdealSum](../Manin/PrimeIdealSum.lean) transfers the divergence to prime ideals. Under the contrary assumption, any finite sum over ideals is bounded by a product over the union of their prime supports. For a prime ideal with a = 1/N(P) ≤ 1/2, its geometric factor is at most exp(2a). [EulerReciprocals](../Manin/EulerReciprocals.lean) proves the resulting uniform bound for finite sums over exponent vectors. This proof uses modulus one. The separate implication from a positive field count plays no role.

[PrimeLower](../Manin/PrimeLower.lean) bounds the contribution of prime ideals with residue degree greater than one by n times the sum of 1/p². There are at most n prime ideals over each rational prime. Thus rational primes admitting a place of norm p have divergent reciprocal sum.

In [GaloisSplit](../Manin/GaloisSplit.lean) choose an integral element separating each pair of distinct automorphisms. Take p larger than the norms of all the nonzero differences of the two images. At a place of norm p every residue lifts to an integer. If the inverse images of the place coincided for a pair of automorphisms, subtracting such a lift would put the difference in the prime ideal. This would force p to divide a smaller positive norm. The n automorphisms therefore give n distinct primes over p.

## Application and scope

[NilFromGalois](../Manin/NilFromGalois.lean) uses one Galois field over ℚ containing the base field per nontrivial conjugated layer character. [SplitNorm](../Manin/SplitNorm.lean) supplies a place of the base field of norm p for each split prime. The remaining [local model](../Manin/NilOnPrimes.lean) must work on all such places apart from a finite exceptional set. The [completion maps](SplitCompletion.md) are available for all these places. The fields of definition, transport of character and pole data, residue charts, and the scalar and global hypotheses remain to be realized.

The conclusion about primes is qualitative. The [alternative counting argument](SplitSources.md) takes a fixed-field asymptotic as input. The later estimates of §19 require separate work.
