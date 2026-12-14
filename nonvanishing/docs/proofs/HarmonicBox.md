### §10.1 • Instantiation of (10.1) for the actual arithmetic mollifier

**[certain] Scope.** This module completes the arithmetic specialization described at the end of the Harmonic note. Its reference is Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, TeX lines 1742–1777. The main statement is `QuadraticTwists.Arithmetic.HarmonicBox.estimate_exact`. For any `Sieve.Box` B with prime test coordinates P, take Q to be the product of the forbidden primes, including every prime factor of the conductor. Every real 1 ≤ Y ≤ B.X satisfies

- |H(B,Y) − B.c log Y| ≤ K(budget M)(1 + log log(3Q))²,
- 1/(budget M exp(4)(1 + log log(3Q))) ≤ B.c.

Here H(B,Y) is the actual Boolean divisor sum `Squarefree.H B.p (Squarefree.cut B.p Y)`, including the admissible empty divisor, and B.c is the original product over the forbidden primes. The constants are independent of the family, conductor, test primes and Y. The more general `estimate` permits a different splitting point u with the required prime-sum bounds.

**Verified steps.** `inside`, `outside` and `divides` use Mathlib's natural-number factorization to prove all valuation and divisibility inputs to `Harmonic.valuation_bound`. The finite prime list is the union of primes up to B.X and all forbidden primes. `term_ix` evaluates the valuation summand on each Boolean divisor. `ix_inj` proves distinctness. `preimage` recovers a Boolean divisor for every nonzero summand, with zero terms excluded explicitly. `reindex` combines these facts at the exact real endpoint. `c_eq` and `logs` deal separately with forbidden primes, so conductor primes above B.X remain present in the Euler factor. The argument includes Q = 1 and no lower bound on the number of available primes.

**External standard inputs.** The only analytic premises of `estimate_exact` are the two ordinary Mertens bounds, with a common constant M. They require |∑_{p≤x} log(p)/p − log x| ≤ M and ∑_{p≤x} −log(1−1/p) ≤ log((1+M)(1+log x)) for all real x ≥ 1. These are `PrimeSum.Mertens` and `HarmonicBox.MertensProduct`. The first is the classical weighted estimate, the second the upper bound from the classical Mertens product estimate, enlarged over bounded x. No estimate for a family-dependent subset is assumed. `mertens_of_standard` restricts the sums by nonnegativity, then uses the proved comparison (2+3 log p)/(p(p−1)) ≤ 16 p^(−3/2) and `Aggregate.decay_summable` for absolute convergence. This gives budget M = 1+M+16 Aggregate.Z.

The representation uses the product definitions already used by the mollifier code. Conversion of Q and B.c to the alternative literal expressions rad(q ∏ p) and φ(Q)/Q is not needed for these bounds and is not asserted here.
