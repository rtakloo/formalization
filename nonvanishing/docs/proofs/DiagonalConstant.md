# The additive constant of the square diagonal

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§2 and 10, especially the formula defining C_q and the estimate at TeX line 1929. Namespace `QuadraticTwists.Arithmetic.Sieve`.

For K ≥ 4, `constant_bound` proves

    |C_q − log(Kq)| ≤ log 4 + |euler − log(2π)| + 1 + 4 log(1 + log q).

Here `euler` has exactly the definition from `TraceError`. This argument only uses that it is a fixed real scalar. It makes no identification of its value.

- At x = K/2, the unit secants to log Γ on either side have slopes log(x−1) and log x by the Gamma recurrence. Mathlib's `Real.convexOn_log_Gamma` and the slope inequalities of `Mathlib.Analysis.Convex.Deriv` bound Γ′(x)/Γ(x) between them. This gives the error log 4 against log K.
- For p ≤ n, the number of multiples of p in [1,n] is at least n/(2p). Also p−1 ≥ p/2. The sum of log p over distinct prime divisors of m is at most log m by `prime_log`. Summing over m and exchanging finite sums gives `weighted_primes`, the bound 4 log n for the sum of log p/(p−1) over any set of primes up to n.
- Take n = floor(log q) + 1. The contribution of primes p dividing q with p > n is at most (log q)/n ≤ 1 by the same radical bound. The argument includes q = 1.

Theorem `constant_limit` divides the error by log K and proves convergence to zero when K tends to infinity and q ≤ M K^δ eventually, for M > 0 and δ ≥ 0. It uses the polynomial budget bound from `Conductor` and `Growth.moving_log`. Neither a prime asymptotic nor a digamma asymptotic is an input.
