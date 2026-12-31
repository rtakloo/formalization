# Local fields at the split primes

In [NilCompletion](../Manin/NilCompletion.lean), every place selected by the split-prime argument is a finite place v of norm p. The theorem supplies a ring isomorphism from ℚₚ to the completion of the base field at v. It is an isometry, fixes rational elements and restricts to a ring isomorphism from ℤₚ to the valuation ring.

## Calculation

[SplitRamification](../Manin/SplitRamification.lean) proves that complete splitting descends to every intermediate field. Above the rational prime all ramification indices and inertia degrees are one, by the fundamental identity and the tower laws. The argument for this local calculation does not require a Galois hypothesis.

[SplitMetric](../Manin/SplitMetric.lean) relates the exponent of the prime ideal in the principal ideal of p to the ramification index. The norm of p in the completion is 1/p, and integers prime to p have norm one. [SplitRationals](../Manin/SplitRationals.lean) extends agreement with the usual p-adic norm to ℚ.

[SplitDigits](../Manin/SplitDigits.lean) identifies the quotient of the global integer ring by the nth prime ideal power with ℤ/pⁿℤ. Both characteristic and cardinality are pⁿ. This supplies integer representatives to arbitrary precision. [RationalDense](../Manin/RationalDense.lean) uses the norm bound on each power to put every algebraic integer in the closure of ℚ. The closure is a field, so it contains the original number field and hence the entire completion.

[PadicComparison](../Manin/PadicComparison.lean) extends the rational identification by density. Completeness makes the image closed and therefore the map is onto. [SplitIntegers](../Manin/SplitIntegers.lean) restricts the comparison to the closed unit balls.

## Scope in Lemma 6.3

This gives the local field identification for every active place in the proof of Corollary 6.4. The local character in the adelic pairing, the normalization of Haar measure and the reduction charts still need to be compared through this identification.
