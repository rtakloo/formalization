# Linear discrepancy of the sharp mollifier

This is the first line of the tested mollifier calculation in §§10 and 12 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, expressed in the Hecke basis. The article credits Balkanova–Frolenkov, Iwaniec–Sarnak and Kowalski–Michel–VanderKam for the antecedents of the mollifier at the beginning of §10.

## Result

[Linear](../../QuadraticTwists/Linear.lean) proves `Sieve.first_mollified` and [TestedLinear](../../QuadraticTwists/TestedLinear.lean) proves `Sieve.local_uniform`. Fix a finite set P of primes, a positive integer s supported on P, M > 0, a > 0, δ+a < 1, and A > 0. For every sufficiently large weight K, every instance of positive sign with q ≤ M K^δ, and X = Kᵃ,

$$
\left|\sum_i\omega_i\lambda_i(s) V_i-\mathbf1_{s=1}\right|
\le C K^{-A}.
$$

The constant and starting weight may depend on the fixed parameters and precede the instance in the Lean statement. The special case s = 1 includes P empty. Here V is the sharp mollifier multiplied by the real part of the central value and divided by 2H, including the local correction on P. [FirstMoment.center_real](../../QuadraticTwists/FirstMoment.lean) identifies that real part with the continued central value after coercion. The length restriction in this linear calculation is less restrictive than the second-moment range.

`Sieve.polynomial_limit` sums over any fixed finite linear combination of these indices and returns its coefficient at 1, or zero if 1 is absent. The test is specified by its Hecke coefficients. Translating an arbitrary polynomial in the local coordinates to those coefficients and identifying the constant with its local integral is a remaining interface. The result does not authorize replacing the fixed polynomial by a cutoff depending on K or by the positive part of a polynomial.

## Proof structure

1. [Mono](Mono.md) matches the Boolean monomial at m with α(m)λᵢ(m), including m = 1. It verifies coprimality with every prime in P and with the conductor. Consequently α(m)² = 1/m.
2. [LocalFirst](LocalFirst.md) inserts the local factors into the uniform first moment. With an index r, the contribution is 2α(r) if r is coprime to the product of P, and zero otherwise. The extra Hecke term at r/p is essential in the latter case. In particular, for r = sm and s > 1 supported on P there is no main term.
3. [SharpCost](SharpCost.md) proves H ≥ 1, the support bound, and an absolute coefficient sum ≤ X³ using the column norms of the inverse tensor. This suffices here because [equation (2.2)](FirstMoment.md) admits an arbitrary saving. For the second moment one needs finer estimates.
4. Set η = (1−δ−a)/2. `Cost.fit` absorbs M times the fixed index and local product into K^η, so qsm times the product of P is at most K^(1−η). Apply the first moment with exponent A+3a. The coefficient sum costs at most K^(3a). At s = 1 the exact squarefree identity supplies the unnormalized numerator 2H.
5. `Sieve.linear` divides by the actual harmonic mass, which tends to one by the fixed Gram estimate. The mass is positive by the given positivity of the harmonic weights. The only analytic and arithmetic inputs of the unnormalized calculation are `FirstMoment.External` and the classical Hecke law `SecondStart.Hecke`.

## What remains

`Sieve.harmonic_nonzero` reduces the nonzero event in normalized harmonic measure to the quadratic discrepancy alone for every interior length, in addition to the external inputs. This is a reduction. The quadratic discrepancy includes the arithmetic second moment. To recover the size threshold one must also prove the smoothing estimates. Ordinary counting through the clipped square-index tests requires the arithmetic estimates for each fixed truncation. A possible route to the clipped linear estimate is uniform polynomial approximation on the local cube together with an untested second-moment bound and Cauchy–Schwarz. This passage has not been checked in Lean.
