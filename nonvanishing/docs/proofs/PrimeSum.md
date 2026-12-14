### §§10 and 12 • The logarithmic quadratic form

**[certain] Verified deduction.** `QuadraticTwists.Arithmetic.PrimeSum` treats the prime sum in the TeX manuscript, lines 1910–1932 and 2404–2421. The sole standard prime-distribution input, `Mertens M`, is Mertens’ first theorem in the precise form M ≥ 0 and |A(x) − log x| ≤ M for every real x ≥ 1, where A(x) sums a(p) = (log p)/p over p ≤ x.

The proof uses the exact finite identity 2∑ a(p)A(p) = A(X)² + ∑ a(p)² from counting pairs of primes. The theorem `mertens_sum` gives

    |2∑_{p≤X} a(p) log(X/p) − (log X)²| ≤ M² + (2M+1)(log X+M).

This discrete argument handles real cutoffs and includes both endpoints. Theorems `restriction` and `exclusion_cost` cover every set of removed primes. If R is the sum of their logarithms, their total a-weight is at most log(1+R)+M+1, by splitting at 1+R.

For the actual squarefree Boolean support of `Sieve.Box`, the involution toggling p gives the identity H(X/p) = slice(p,X) + slice(p,X/p)/(p−1). Theorems `local_bound` and `single_prime` compare the exact logarithmic tensor coefficient against 2/p times H(X/p), with error at most 8H(X/p)/p² before multiplication by log p. The total error uses log p ≤ 2√p and the convergent series Z of `Aggregate`.

Theorem `error_bound` gives |logTerm − c(log X)²| ≤ errorFactor · log X when log X ≥ 1 and 0 ≤ c ≤ 1. The explicit factor is linear in E and log(1+R), where E bounds |H(Y)−c log Y| on the shorter arguments 1 ≤ Y ≤ X. Theorem `c_bounds` checks the product bounds, and `on_sequence` derives both limits required by the harmonic and primeSum fields of `Sieve.RawEstimates` along every sequence of weights tending to infinity if E/H and errorFactor/H tend to zero.

**Remaining inputs.** The harmonic and growth hypotheses of this module are discharged in [HarmonicBox](HarmonicBox.md), [Growth](Growth.md) and [Residuals](../../QuadraticTwists/Residuals.lean). The trace discrepancies and the local log contribution at test primes are separate from this calculation.
