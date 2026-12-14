# Weighted summation for the mixed moment

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12, the harmonic convolution estimate. Lean namespace `QuadraticTwists.Arithmetic.MixedInput`.

Write ℓ(n) = 1+log(n+1) and A(n) = ∑_{1≤a≤n} m(a). Assume |A(n)| ≤ C n/ℓ(n)³, with C positive. For 0 ≤ b ≤ 1 put w(n) = (1+b log(n+1))/(n+1) and S(n) = ∑_{i<n} m(i+1) w(i). The corrected sum S(n)−A(n)w(n) has increment A(n+1)(w(n)−w(n+1)). The two elementary bounds on log(1+1/(n+1)) imply that this increment has absolute value at most C/ℓ(n)−C/ℓ(n+1). The endpoint term has size at most C/ℓ(n).

Telescoping gives |S(k)−S(n)| ≤ 2C/ℓ(n) for all k ≥ n, including n=0. The Cauchy limit and this estimate yield `signed_estimates`. Use b=0 for the signed mean, and subtract the b=0 sum from b=1 for the logarithmic mean. For every real x ≥ 1 the resulting bounds are 2C on the signed mean and on log x times its error, and 4C on the logarithmic mean. [Finite Fourier expansion](MixedFourier.md) supplies the required cancellation relative to the cited additive estimate.
