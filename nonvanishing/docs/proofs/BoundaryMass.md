# Relative mass of the smoothing boundary

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, proof of the smoothing comparison (10.8). Lean namespace `QuadraticTwists.Arithmetic.Sieve`.

Let κ = 1/(j+1) and Y = X^(1−κ). Then `boundary_bound` proves that the difference between the sharp profile and the smooth profile is bounded in absolute value by the indicator of Y < d ≤ X. At d = Y the taper is exactly one. This uses the positivity of log X, the lower bound d ≥ 1, and the range of the smooth transition.

For any bound e in the harmonic estimate (10.1), `boundary_error` gives

    |(H(X) − H(Y))/H(X) − κ| ≤ 2e/H(X).

It compares the two harmonic sums with c log X and c(1−κ) log X on the same set of allowed primes. The estimate includes j = 0 because Y = 1 is an allowed endpoint. No division by log Y occurs.

Under the two ordinary Mertens estimates, polynomial conductor growth and X = K^a with a > 0, the right side tends to zero. The argument uses the lower bound on the local factor, the cubic logarithm estimate and the change from c log X to the actual normalizer. `boundary_ratio_moving` allows an arbitrary sequence j(k) in this comparison. `boundary_ratio` gives the fixed-j limit. This uniformity concerns the boundary mass alone.
