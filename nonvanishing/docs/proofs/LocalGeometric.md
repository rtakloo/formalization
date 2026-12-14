# Even Chebyshev series at one prime

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §11, the generating series preceding Lemma 11.1. Lean namespace `QuadraticTwists.Arithmetic.Transfer`.

`eigen_prime_power` extracts the recurrence Uₖ₊₂(x) = xUₖ₊₁(x) − Uₖ(x) from the full Hecke relation, with x = λ(p), U₀ = 1 and U₁ = x. The invariant Uₖ₊₁² + Uₖ² − xUₖ₊₁Uₖ = 1 implies (|Uₖ₊₁| − |Uₖ|)² ≤ 1 when |x| ≤ 2. This proves |Uₖ| ≤ k+1, including both endpoints.

Thus `local_term_bound` and `local_majorant` give a summable bound (2j+1)/pʲ independent of the form. The even subsequence f(j) = λ(p^(2j))/pʲ satisfies

    f(j+2) = ((x²−2)/p) f(j+1) − f(j)/p².

`local_series` sums this recurrence using the two shifted series and the exact initial terms 1 and (x²−1)/p. Its sum is (1+1/p)/((1+1/p)²−x²/p). The denominator is bounded below by (1−1/p)² > 0 even at p = 2, which also gives `primeW_pos`.

The only arithmetic hypotheses are the normalized Hecke relation and Deligne's bound at primes.
