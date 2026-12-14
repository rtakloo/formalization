# Formalization

Lean 4 projects in number theory and automorphic forms.

## [Nonvanishing of quadratic twists](nonvanishing/)

Partial formalization of Ramin Takloo-Bighash’s *Quadratic twists of modular and Hilbert modular forms in a single weight* (13 December 2026).

The proofs include the intersection lemma, the projection constants, and the first-derivative optimization. The arithmetic density bounds still depend on explicit moment hypotheses.

- [Coverage and build instructions](nonvanishing/README.md)
- [Lean proof modules](nonvanishing/QuadraticTwists/)
- [Theorem index](nonvanishing/Theorems.tsv)
- [Build and axiom checks](nonvanishing/verification/all.log)
- [Original archive, single-file version and coverage guide](nonvanishing/distribution/)

Run Lake from the `nonvanishing/` directory. The modular project and the single-file version define the same names. Use one version at a time.
