# Theorem 19.1, page 48

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, lines 3487–3497. The endpoints are [theorem_19_1_fixed and theorem_19_1_growing](../../QuadraticTwists/Theorem19List.lean).

The list is fixed independently of the weight. Its entries are represented by primitive quadratic characters with distinct value functions and admissible signs on a common sequence of populations. The hypotheses include the continuation data, positive weights and the [external inputs](../External.md) for the trace and measure comparison. The passage from discriminants to distinct characters uses the classical parametrization of primitive quadratic characters.

1. [UnionMoments](../../QuadraticTwists/UnionMoments.lean) uses the continuous local test with the positive part of the density to obtain the cross moment for each length exponent strictly between zero and one third. The one-coordinate estimate supplies the first and second moments and controls absolute leakage below the threshold.
2. [UnionRows](../../QuadraticTwists/UnionRows.lean) uses one prime set for the entire finite list, including every conductor prime. The same normalized clipped law then applies to every pair. The finite covariance inequality gives the union estimate.
3. [UnionCount](../../QuadraticTwists/UnionCount.lean) transfers the estimate to counting after the weight limit. Letting the length exponent approach one third gives the lower bound n/(n+3). For s successes take s disjoint consecutive blocks of fixed size m. Eventually they lie in the prefix. The probability of missing a block has upper limit at most 3s/(m+3) by the union bound over blocks. Only now send m to infinity. This avoids any uniformity assumption in the conductors.

The empty list has lower bound zero. With zero required successes the event is certain. See the [elaborated statements and axioms](../../verification/fixed-list.log) and [dependency checks](../../tools/coverage.py).
