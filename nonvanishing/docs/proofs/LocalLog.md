# Fixed local logarithmic terms

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10. The local terms of the square expansion at the primes in a fixed P can involve a finite set S of Hecke indices. Theorem `QuadraticTwists.Arithmetic.Sieve.log_vanish` handles the resulting logarithmic coefficient after normalizing by H.

The numerator is c_q times the sum over s in S of γ(J,s) α_D(s) τ(s) log(s)/2. The coefficient γ may vary with the instance, with a common bound G on its modulus. The totient inequality gives c_q ≤ 1, and `FirstMoment.character` gives |α_D(s)| ≤ 1. Thus `log_sum_bound` bounds the entire numerator by the fixed sum of G |τ(s)| |log(s)/2|. In particular, no restriction on ramification or sign is needed.

For any fixed a > 0, as K increases and q grows at most polynomially, `lower_normalizer_excluding` with t = 1/2 gives H ≥ √(log K) eventually. This uses the two Mertens estimates from `PrimeEstimates`. Dividing the finite bound by H gives convergence to zero. All dependence on S is allowed in this estimate.
