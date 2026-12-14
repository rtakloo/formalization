# One-coordinate density and moments

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §11, the local expansion in Lemma 11.1 and the limiting measure in Corollary 1.5. Lean namespace `QuadraticTwists.Arithmetic.Transfer`.

For every prime p, `density_series` sums the series of U₂ⱼ(x)/pʲ to (1+1/p)/((1+1/p)²−x²/p) throughout [−2,2]. Here Uₖ(x) denotes the Chebyshev polynomial of the second kind evaluated at x/2. The recurrence and endpoint bound come from [LocalGeometric](LocalGeometric.md). The denominator is at least (1−1/p)². The error after j terms is bounded by the tail starting at j of the [common majorant](LocalProduct.md) (2m+1)/2ᵐ, uniformly in both p and x.

For any finite base measure, `density_integral_series` multiplies the expansion by Uₖ and integrates term by term using Mathlib's `MeasureTheory.hasSum_integral_of_dominated_convergence`. The majorant is multiplied by k+1. For a probability measure with the Uₖ orthonormal, `density_integral` leaves only j=k/2 for even k and no term for odd k. Thus the weighted moment is 1/(√p)ᵏ or zero respectively, including mass one at k=0. The base orthogonality is an explicit input to this last theorem.
