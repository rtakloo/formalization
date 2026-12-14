# Formalization

Lean 4 projects in number theory and automorphic forms.

## [Nonvanishing of quadratic twists](nonvanishing/)

Relative formalization in progress of Ramin Takloo-Bighash’s *Quadratic twists of modular and Hilbert modular forms in a single weight* (13 December 2026).

The [trace estimates (2.1)–(2.4)](nonvanishing/docs/proofs/TraceBounds.md), [Theorem 1.4](nonvanishing/docs/proofs/SingleDensity.md) at $|L_f|\ge(\log K)^{-1/2-\varepsilon}$ and [Corollary 1.5](nonvanishing/docs/proofs/LocalConditions.md) for fixed local conditions are proved relative to the [listed inputs](nonvanishing/docs/External.md). [Proposition 12.1](nonvanishing/docs/proofs/MixedLimit.md) now covers the unequal-twist covariance. [Theorem 1.1](nonvanishing/docs/proofs/PairReduction.md) remains conditional on correlations with the projection polynomials and higher moment bounds. See the [38 statements](nonvanishing/docs/Claims.md) and [overall status](nonvanishing/docs/Status.md).

- [Coverage and build instructions](nonvanishing/README.md)
- [Lean proof modules](nonvanishing/QuadraticTwists/)
- [Theorem index](nonvanishing/Theorems.tsv)
- [Kernel dependency audit](nonvanishing/verification/audit.txt)
- [Original archive, single-file version and coverage guide](nonvanishing/distribution/)

Run Lake from the `nonvanishing/` directory. The single-file distribution is a historical snapshot. Its declarations overlap the active project, so keep the two builds separate.
