# Parallel assignment for the arithmetic branch

The arithmetic team reports working on `manin/2612-37749-arithmetic` in `rtakloo/formalization`, starting at [ab268d2](https://github.com/rtakloo/formalization/commit/ab268d2b657cfff152b40cd2a4caef6307267986). Its publication and verification are separate from the main branch. The team reports work on narrow equivalence, finiteness and the group structure. A local branch report does not establish that a checkpoint has been published.

## Scope

Use a separate checkout. Read [AGENTS.md](../AGENTS.md), the register, [the ideal source notes](IdealSources.md) and [the analytic source notes](HeckeSources.md). The main checkout continues Sections 5–6. The arithmetic checkout owns new `Manin/Narrow*.lean` modules for Lemmas 3.3 and 8.1 and its own `docs/ArithmeticProgress.md`.

1. Begin with the actual group of narrow ray classes for a nonzero integral modulus, including all real places, and the map from [PrimeToIdeal](../Manin/NormWindows.lean). Establish its well-definedness and compatibility with the ideal indexing, modulus, signs and coprimality conditions. Verify finiteness and compare the exact windows.
2. In absolute degree at least two apply Gun, Ramaré and Sivaraman, Theorem 1, with the full Dedekind zeta residue. Match the coefficient with [RayClassEstimate](../Manin/NumberFieldIdeals.lean). Supply [FieldCountInput](../Manin/FieldCounts.lean) in an application that leaves only precise literature hypotheses. Merely renaming the current estimate on arbitrary labels would leave the main gap unchanged.
3. Compare the finite-order idèle characters to the narrow class quotient using the conductor exponents and the prime ideal convention. Check nontriviality and the normalizations of the deleted Euler factors.

Keep conditional dependencies explicit while developing. Use the same quadratic twists Lean skills and independent source review and verification. Make only additive changes to the local copies of `Manin.lean`, `Audit.lean` and `Dependencies.tsv` and use a `narrow-` prefix for register keys. Keep all changes confined to the arithmetic branch. Run the direct Lean checks and `python3 check.py` before publishing each checkpoint. Record the verified commit and outstanding premises in the handoff. The main coordinator can inspect the commit, port the additions, reconcile the register and rerun all checks on the combined development. Never merge or force-push.
