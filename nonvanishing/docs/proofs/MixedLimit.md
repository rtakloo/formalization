# Proposition 12.1 for a fixed pair

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. See [MixedLimit.lean](../../QuadraticTwists/MixedLimit.lean), especially `Sieve.proposition_12_1`. Each row contains a full normalized Hecke basis and the continued twists. The two distinct characters are fixed across the rows. Both signs are positive and $K\to\infty$. Fix $0<a<1/3$ and a finite prime set $P$ containing all prime divisors of either conductor. The two equalities with `forbidden` express precisely these containments.

For every fixed continuous real $G$ on $[-2,2]^P$ write $M$ for its product Sato–Tate integral. The five harmonic limits in Lean are

$$
\mathbb E_K[G V_i]\to M,\quad
\mathbb E_K[G V_i^2]\to M(1+1/a)\quad (i=1,2),\qquad
\mathbb E_K[G V_1 V_2]\to M .
$$

This includes all the polynomial tests in the proposition. The unnormalized harmonic convention is unchanged. These limits use the [general inputs](../External.md), including Davenport cancellation at rational frequencies. Ordinary trace and symmetric-square comparison formulas are unnecessary for this proposition.

1. [MixedCoeff](MixedCoeff.md) normalizes the divisor convolution of the two characters. [MixedLocal](MixedLocal.md) multiplies a fixed local Hecke index by both corrections and evaluates the resulting linear functional. Only the unit index survives, with multiplier $\prod_{p\in P}(1-\psi(p)/p)$.
2. [MixedKernel](MixedKernel.md) factors the common-divisor calculation. [MixedProfile](MixedProfile.md) applies the two coefficient transforms. [MixedTransport](MixedTransport.md) uses equality of the supports, keeping the characters separate. [MixedIdentity](MixedIdentity.md) gives one finite expansion valid across all the weights. The signed error left in this equality tends to zero by [MixedCost](MixedCost.md) and (2.4).
3. [The finite replacement proof](MixedReplace.md) evaluates the remaining double sum. [MixedNorm](MixedNorm.md) shows that the common normalizer $H/\log X$ tends to $\prod_{p\in P}(1-1/p)>0$. Consequently the principal expression divided by $4H^2$ tends to one at the unit Hecke index and vanishes at each other supported index. `Sieve.mixed_means` proves the resulting limits.
4. [MixedCenter](MixedCenter.md) uses $2|V_1V_2|\le V_1^2+V_2^2$ to pass to continuous tests via uniform approximation. [LocalMoments.lean](../../QuadraticTwists/LocalMoments.lean) gives both individual moments for each twist. The result requires neither independence of the two mollifiers nor a limit for the distribution of their product.

For the simultaneous event, [MixedClip](MixedClip.md) permits the local test set to include primes from both conductors. [MixedPair](MixedPair.md) takes their union with the primes of a fixed clipping polynomial. [ProjectedPair.lean](../../QuadraticTwists/ProjectedPair.lean) uses the resulting mixed covariance internally. The [current reduction](PairReduction.md) also supplies two of the detector identities.
