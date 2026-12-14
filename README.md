# Formalization

Lean 4 projects in number theory and automorphic forms.

## [Nonvanishing of quadratic twists](nonvanishing/)

Relative formalization in progress of Ramin Takloo-Bighash’s *Quadratic twists of modular and Hilbert modular forms in a single weight* (13 December 2026).

The [uniform stationary-phase estimate and its pointwise application](nonvanishing/docs/proofs/StationaryPhase.md) join the first moment, lattice estimate and mollifier normalizations proved relative to standard results. Aggregate trace bounds and the density theorems still have manuscript-specific premises. See [all 38 statements](nonvanishing/docs/Claims.md) and [proof status](nonvanishing/docs/Status.md).

- [Coverage and build instructions](nonvanishing/README.md)
- [Lean proof modules](nonvanishing/QuadraticTwists/)
- [Theorem index](nonvanishing/Theorems.tsv)
- [Kernel dependency audit](nonvanishing/verification/audit.txt)
- [Original archive, single-file version and coverage guide](nonvanishing/distribution/)

Run Lake from the `nonvanishing/` directory. The single-file distribution is a historical snapshot. Its declarations overlap the active project, so keep the two builds separate.
