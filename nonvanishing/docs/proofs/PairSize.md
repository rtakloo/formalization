# Both central values above the strict threshold

Theorem `Arithmetic.Joint.pair_size_of_cross_estimates` combines the single-twist size argument of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, with the joint moment argument of §§12–17. For each fixed $\varepsilon>0$, the event is

$$
\min\bigl( |L(f\otimes\chi_{D_1},\ell)|, |L(f\otimes\chi_{D_2},\ell)|\bigr)
> (\log K)^{-1/2-\varepsilon}.
$$

Lemma `mem_pairSize` verifies both strict inequalities with the same weight and the same form. Under the hypotheses below, the lower limit of the minimum of the ordinary fraction and the unnormalized harmonic mass of this event is at least $10^{-16}$.

**Scope.** This is a conditional reduction. The twists are distinct and both signs are positive, the weight tends to infinity, and both conductors are subpower in the weight. In addition to the standing single-twist inputs, the proof needs the mixed mollified moment with limit one and all of `Joint.ProjectedEstimates` for each fixed positive clipping parameter. These are exactly the remaining hypotheses of the joint nonvanishing reduction `Joint.pair_of_cross_estimates` in `PairMoments.lean`. No extra joint estimate for small central values is imposed. For the fixed pair of Theorem 1.1, [PairReduction](PairReduction.md) uses the enlarged set of excluded primes and the proved [mixed covariance](MixedLimit.md).

**Proof.** For each fixed clipping parameter, `projection_remainder` supplies the two individual moment calculations. Together with the stated mixed and projected estimates these give `PairData` by `assemble_pair` and `pair_data`. The two applications of [the single-twist estimate](ClippedMiss.md) control the absolute first moment lost at the strict threshold separately. [The cutoff comparison](PairLeakage.md) then gives the lower bound for their intersection under this clipped law. Since the event is independent of the clipping parameter, `Transfer.both` yields the same lower bound simultaneously in the two original measures.
