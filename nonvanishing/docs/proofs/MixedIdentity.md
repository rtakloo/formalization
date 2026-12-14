# Exact mixed moment with a fixed local test

[MixedIdentity](../../QuadraticTwists/MixedIdentity.lean) combines the finite steps for the two distinct twists in Proposition 12.1 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. The declarations are in `QuadraticTwists.Arithmetic.Sieve`.

Take two fixed twists and a finite set P of primes containing every prime divisor of both conductors. Let r be positive with all its prime factors in P. For $a>0$ write $X=K^a$, $U=\{p\le X:p\notin P\}$ with p prime, and $H$ for the common normalizer. Let $F_U(X)$ denote [MixedSeries.squareSum](../../QuadraticTwists/MixedEndpoint.lean) for the product character $\psi=\chi_1\chi_2$. Under the Hecke relation, `mixed_fixed_identity` proves

$$
\operatorname{mean}\bigl(\lambda_f(r)V_1V_2\bigr)
=
\frac{4L_\psi\,\mathbf{1}_{r=1}
  \prod_{p\in P}(1-\psi(p)/p)\, F_U(X)+E}{4H^2}.
$$

Here the mean uses the harmonic weights in `TraceError.mean`, $L_\psi$ is `TraceError.Lproduct`, and $E$ is the signed [mixedCorrection](../../QuadraticTwists/MixedCost.lean) for the chosen finite expansion. The theorem retains this error for every exponent and weight. Its vanishing and the asymptotic evaluation of $F_U(X)$ are separate analytic steps.

* [MixedTransport](../../QuadraticTwists/MixedTransport.lean) supplies a common prime support and a common normalizer. The identity `mixed_square_support` transports the second character’s square relation to the same prime coordinates as the first. Each relation is checked using that twist’s own conductor.
* `mixed_alpha_psi` identifies the product of the normalized characters with $\psi(n)/n$. At each selected prime it gives the parameter $e=\psi(p)$ in the [two-sided transform](MixedProfile.md). The equality `crossRaw_squareSum` then identifies both cutoffs and the full double sum.
* `mixed_identity` uses the same coefficients to evaluate the eigenvalue expansion and the mixed diagonal. The [simultaneous expansion](../../QuadraticTwists/MixedLocal.lean) provides these coefficients for `mixed_fixed_identity`. The index set S, the coefficients and the bound $1+\sum_{s\in S}s$ are chosen before the weight and the exponent. In particular, for $r>1$ only the signed correction survives.
