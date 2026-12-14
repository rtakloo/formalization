### Uniform subpower coefficient estimate in §10

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, “The coefficients”, following the inversion on multiples. This proof uses Rankin’s trick inside the finite inverse tensor, so the subpower bound is independent of Mertens estimates.

For any s > 0, replace the absolute cutoff profile by (X/d)^s. The product formula for a finite sum over Boolean coordinates turns the resulting bound into X^s times a product of local row sums. Those sums are 1 + 2 p^(−s)/(p−1) and p^(1−s)/(p−1), respectively. Each is at most exp(4 p^(−1−s)), including at p = 2. Enlarging the sum of the exponents to all positive integers bounds the product by exp(4 ζ(1+s)).

`Sieve.profile_growth` holds for every profile bounded by the sharp cutoff and every X > 0. Taking X = K^a and s = t/a gives `Sieve.sharp_growth`, with one explicit positive constant for each a,t > 0, uniformly in the conductor, the excluded set, the Boolean row and the weight. The estimate also covers the empty prime support.
