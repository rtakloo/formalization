# Enlarging the set of local primes for the two-twist argument

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§10–12, 15 and 17.

Fix the clipping index $j>0$ and a finite prime set $P$ containing all primes in `Transfer.places j`. The clipping polynomial only uses indices whose prime divisors belong to that smaller set. The same indices are therefore admissible for $P$. The theorem `Transfer.clip_center_on` applies the uniform approximation in `clip_limit` to a centered quantity with bounded harmonic absolute first moments and vanishing harmonic means against each fixed admissible polynomial. Its clipped averages tend to zero.

The theorem `Sieve.clipped_moments_on` applies this argument to the first moment centered at one and the second centered at its normalizer-dependent main term. Both use the correction and mollifier built from $P$. The length exponent satisfies $0<a<(1-2\delta)/3$ for conductors bounded by $M K^\delta$. The theorem `Sieve.projection_remainder_on` specializes to the projection length for a subpower sequence of conductors.

For `Sieve.clipped_miss_on`, the second-moment bound controls passage from a smooth mollifier to the sharp one under the clipped law. The comparison with harmonic probability transfers the smoothing estimates for the enlarged prime set. Using $\varepsilon/2$ for the smoothing event includes equality at the requested threshold among the failed points whose absolute first moment tends to zero. Both $P$ and $j$ remain fixed throughout the weight limit. These results allow the same prime set to include additional fixed conductor primes needed in a mixed computation.
