# Formalization

Lean 4 projects in number theory and automorphic forms.

## [Nonvanishing of quadratic twists](nonvanishing/)

Relative formalization in progress of Ramin Takloo-Bighash’s *Quadratic twists of modular and Hilbert modular forms in a single weight* (13 December 2026).

The [trace estimates (2.1)–(2.4)](nonvanishing/docs/proofs/TraceBounds.md) and the [single-twist nonzero density](nonvanishing/docs/proofs/SharpDensity.md) are proved relative to the listed inputs. For the size event the sharp mollifier gives the density constant in both measures at $(\log K)^{-3/2-\varepsilon}$. The stronger threshold in Theorem 1.4 still needs the two harmonic smoothing estimates. See [all 38 statements](nonvanishing/docs/Claims.md) and [proof status](nonvanishing/docs/Status.md).

- [Coverage and build instructions](nonvanishing/README.md)
- [Lean proof modules](nonvanishing/QuadraticTwists/)
- [Theorem index](nonvanishing/Theorems.tsv)
- [Kernel dependency audit](nonvanishing/verification/audit.txt)
- [Original archive, single-file version and coverage guide](nonvanishing/distribution/)

Run Lake from the `nonvanishing/` directory. The single-file distribution is a historical snapshot. Its declarations overlap the active project, so keep the two builds separate.
