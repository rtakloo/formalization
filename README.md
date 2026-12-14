# Formalization

Lean 4 projects in number theory and automorphic forms.

## [Nonvanishing of quadratic twists](nonvanishing/)

Relative formalization in progress of Ramin Takloo-Bighash’s *Quadratic twists of modular and Hilbert modular forms in a single weight* (13 December 2026).

The project proves the uniform first moment, the lattice estimate and the mollifier normalizations relative to standard results. It also derives [finite trace formulas](nonvanishing/docs/proofs/FiniteTrace.md) with an arbitrary power saving for the truncation. The density bounds still depend on manuscript-specific analytic estimates. See [all 38 statements](nonvanishing/docs/Claims.md) and [proof status](nonvanishing/docs/Status.md).

- [Coverage and build instructions](nonvanishing/README.md)
- [Lean proof modules](nonvanishing/QuadraticTwists/)
- [Theorem index](nonvanishing/Theorems.tsv)
- [Kernel dependency audit](nonvanishing/verification/audit.txt)
- [Original archive, single-file version and coverage guide](nonvanishing/distribution/)

Run Lake from the `nonvanishing/` directory. The single-file distribution is a historical snapshot. Its declarations overlap the active project, so keep the two builds separate.
