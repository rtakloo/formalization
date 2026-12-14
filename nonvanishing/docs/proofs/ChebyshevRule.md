# One-dimensional Chebyshev quadrature

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, proof of Lemma 10.1. Theorem `QuadraticTwists.Typical.one_quadrature` constructs a finite law reproducing the required Chebyshev moments. It uses the finite root-of-unity sum `Poisson.roots_sum`.

For degrees up to N, put n = N+4, θᵢ = 2πi/n for 0 ≤ i < n, and use nodes 2 cos θᵢ with weights 2 sin² θᵢ / n. The Chebyshev recurrence gives

    2 sin²(θ) Uₖ(2 cos θ) = cos(kθ) − cos((k+2)θ).

The formula is valid even when sin θ vanishes. The cosine sum is zero for each frequency from 1 through n−1. At k = 0 this proves that the total weight is one. For 1 ≤ k ≤ N both frequencies have zero average. The construction includes N = 0, accepts repeated nodes and gives nonnegative weights. It supplies exactly the finite list of moments needed for the independent model.
