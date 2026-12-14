# What remains for the fixed pair in Theorem 1.1

For Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§12–15, [Joint.pair_of_powers](../../QuadraticTwists/UnitProfile.lean) gives both conclusions under the [standard and cited inputs](../External.md), fixed-pair data and one remaining family of estimates.

For each fixed integer $j>0$, let $P_j$ consist of all primes up to $j$ together with the prime divisors of both conductors. The assumptions are harmonic estimates with $P=P_j$. Their starting weights may depend on $j$. See [DetectorPass.lean](../../QuadraticTwists/DetectorPass.lean) for the definitions.

**Proved correlations.** [Joint.correlation_limits](UnitProfile.md) proves all four entries of (14.3) for continuous local tests at the required length.

**Remaining absolute moments of the components.** `DetectorPowers` asks for a bound strictly below $1.26^4$ on the fourth moment of the prime part and strictly below $2.29^3$ on the third absolute moment of the semiprime part, for each twist. A bound $C$ here means $\mathbb E_K[fY]\le C\,\mathbb E_K[f]+\eta$ eventually for every $\eta>0$ and each nonnegative local Hecke expansion $f$ as specified by `HighOn`. This formulation allows $f$ to vanish. The next arithmetic steps are the even moments of the prime sums through order twelve, the product decompositions on the three regions, and the Hölder estimates with the strict numerical margins in §14. These component estimates are the version used by the numerical overlap proof.

[Proposition 12.1](MixedLimit.md) and [the pure detector moments](DetectorLimits.md) are proved at the required lengths. [DetectorPass.lean](../../QuadraticTwists/DetectorPass.lean) uses [signed moment transfer](DetectorTransfer.md) and [a nonnegative upper approximation](DetectorHigh.md) to pass all these estimates to the same fixed clipped law. The [joint deduction](../../QuadraticTwists/ProjectedPair.lean) then applies. `both_probabilities` divides the harmonic mass by the total mass tending to one. The final lower bound $10^{-16}$ is simultaneous for the ordinary and normalized harmonic probabilities, both for nonvanishing and, separately for each fixed $\varepsilon>0$, for the two strict inequalities $|L_i|>(\log K)^{-1/2-\varepsilon}$.

This result does not prove those two families of estimates. The restrictions at varying conductors in §20 and the Gaussian claims in §§16–18 are separate.
