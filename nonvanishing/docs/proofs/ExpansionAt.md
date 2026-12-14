# Passing from retained integrals to the arithmetic estimates

In the applications of Lemma 6.1 in §§6–9 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, the bound from `SaddleSum.entry_bound` holds for every admissible family of candidate integrals. The quantity it estimates is the difference between the original oscillation and the prescribed finite leading sum. Both of these are independent of that family.

The interfaces `Reduction.ExpansionAt` and `MixedReduction.ExpansionAt` exploit this uniformity. For each admissible instance and pair of positive Hecke factors $u,v$, one supplies a function from triples to complex numbers satisfying `SaddleSum.Expansion`. This allows the [finite sum of transformed dyadic pieces](CandidateSum.md) to be used directly. The original interfaces `Stationary` specify the transforms of the whole kernel and imply the corresponding new interfaces by `Stationary.toExpansionAt`.

The constants $B,H$ and starting weight are still fixed before the varying instances and indices. The hypotheses of `Expansion` still require both a bound against the full oscillation and the local [box estimates](CandidateBoxes.md). In the square case the range is $q^2uv\le K^{1-\eta}$ with positive sign. In the mixed case the conductors are fixed in advance, $Q$ is their least common multiple, and $Q^2uv\le K^{3/4}$.

- [Pointwise.equation_2_3_of_expansion](../../QuadraticTwists/Pointwise.lean) uses this interface, the square trace inputs and the divisor estimate. It requires no lattice decomposition.
- [Reduction.equation_2_1_of_expansion](../../QuadraticTwists/Reduction.lean) also uses the uniform finite leading-sum decomposition.
- [MixedReduction.equation_2_4_of_expansion](../../QuadraticTwists/MixedReduction.lean) uses the corresponding fixed-pair assumptions for the larger conductor first. `both_orders_of_expansion` applies the classification and exchange argument.

These intermediate deductions are conditional. [StationaryPhase](StationaryPhase.md) supplies both expansion hypotheses, leaving only the leading lattice sum in the two aggregate applications. Their conclusion, the exponent of each error, and the quantification of the arithmetic parameters agree with the original full-integral versions.
