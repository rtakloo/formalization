# Extending the mixed moment to continuous local tests and clipped laws

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Proposition 12.1 and the comparison with ordinary counting in §17.

The hypothesis `Sieve.MixedMeans R P a` asks for the harmonic means of $\lambda_f(r)V_1V_2$ to tend to $\mathbf1_{r=1}$ at each positive integer $r$ supported on $P$. It is an arithmetic input. Subtracting the fixed-index Petersson limit proves that $V_1V_2-1$ tends to zero against each Hecke polynomial supported on $P$.

The pointwise inequality $|xy-1|\le x^2+y^2+1$ bounds its harmonic absolute first moment. The two single-twist limits with constant test one follow from `continuous_moments`, and the full harmonic mass tends to one. Thus the cost of a uniform test approximation is bounded by a fixed constant times its tolerance. This argument needs only the two square estimates, with no mixed absolute second moment.

The theorem `Sieve.continuous_mixed` gives the mixed limit for a continuous local test as its integral against the product Sato–Tate law for $0<a<1/3$. It uses the unnormalized harmonic weights. The theorem `Sieve.clipped_mixed_on` applies the same centered estimate at the projection length to the normalized clipped law whenever $P$ contains all clipping primes. Its conclusion is convergence of the actual average of $V_1V_2$ to one. Both results assume subpower conductor growth for the two twists.
