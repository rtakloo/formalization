### Logarithmic coefficient and norm estimates in §10

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, “The coefficients”, including the final coefficient sum in the Petersson bound for the mollifier norm.

The explicit input `HarmonicBox.MertensProduct M` with M ≥ 0 controls the inverse prime density through every real cutoff X ≥ 1 by A = (1+M)(1+log X). Restricting to the allowed primes only decreases the product. Both absolute row sums of the local inverse matrix are at most (1−1/p)^(−2). Summing over the full Boolean cube thus yields `Sieve.profile_log` and `Sieve.sharp_log`, with uniform row bound A². This avoids the additional factor m/φ(m) in the manuscript’s individual coefficient estimate.

The reciprocal sum over the whole cube is at most A by the local bound 1+1/p ≤ (1−1/p)^(−1). Hence `Sieve.sharp_square_log` bounds the sum of x_m²/m by A⁵. This establishes the arithmetic side of the norm estimate. The Petersson comparison between that sum and the mean square of the mollifier is a separate step. The direct subpower estimate in `SharpGrowth.lean` requires no Mertens input.
