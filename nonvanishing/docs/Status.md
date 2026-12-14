# Scope of the relative proof

All references are to the 13 December 2026 manuscript. A Lean implication may require standard inputs and original estimates. No external fact has been added as a global axiom. Only standard inputs are accepted without proof. Other assumptions are outstanding work.

| Paper | Verified implication | Outstanding obligations |
|---|---|---|
| §3 | [Lattice](proofs/Lattice.md) proves Lemma 3.1 for both signs and weights relative to the universal differencing and first derivative tests. | Apply the lemma to the specific Fourier decomposition. |
| §§2, 4–9 | [Aggregate and TraceError](proofs/Aggregate.md) derive uniform estimates from earlier bounds and explicit constructions. [Separation](proofs/Separation.md) treats the character sums. | The analytic trace expansion, zero frequency, full stationary phase and reconstruction of the separated amplitudes for both periods. The separate untwisted argument of §4 is not included. |
| §§10 and 12 | Inversion, tensor products, signed logarithmic slice, trace discrepancy identities, smoothing removal and conductor bound. | Scalar estimates for the normalizer and prime sum, identification with the trace errors after Hecke multiplication, mixed asymptotics and smoothing estimates. |
| §§11–15 | The intersection lemma on varying probability spaces, the four integrals and strict numerical separation, and construction of PairData from lower-level estimates. | Local tests, identification of prime moments, insertion and high-moment estimates. |
| §§16–18 | [Gaussian comparisons](proofs/Gaussian.md) including tilt, conditioning and transfer. | Arithmetic verification of mixed moments, exceptional sets, and approximation by prime sums. |
| §§19–20 | [Span and plus space](proofs/Span.md), list inequalities and finite moment-to-count bounds. | Exceptional-pair, moving-conductor and resonance arguments, arithmetic realization of the rows. |
| §21 | [Rank and residue](proofs/Rank.md) including the general Legendre optimization. | Derivative trace asymptotics, typical size, uniformity and the last exponential tail estimate. |
| §§22–30 | [Hilbert](proofs/Hilbert.md) verifies parts of the lattice, transfer and sign arguments. | Automorphic and local constructions, two-period trace analysis and remaining global estimates. |

## What would suffice for the central density claims

For a sequence of admissible classical instances, `Sieve.threshold` needs `RawEstimates` and `Smoothing` for each interior length. The former consists of two scalar asymptotics and the vanishing of two explicit normalized discrepancies. The latter concerns the actual smooth cutoff, its mean-square cost and its exceptional mass. No test is chosen from the success indicator.

For a pair, `Joint.simultaneous` needs `Joint.Obligations`. The prime and semiprime supports and coefficients are concrete. The diagonal calculations use the preceding discrepancies. The mixed covariance, projection moments and component bounds must still be derived. These limits are inputs, even when they are exactly statements printed earlier in the article. They are not being counted as standard literature.

Names in this discussion are relative to `QuadraticTwists.Arithmetic`. See [the statements](../verification/statements.txt) for quantifiers and [the graph](../verification/dependencies.tsv) for uses of the proved statements.
