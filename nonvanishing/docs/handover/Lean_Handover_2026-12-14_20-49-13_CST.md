# Nonvanishing: Lean formalization handover (fifth addendum)

**14 December 2026, 20:39–21:05 CST.** Continues the 20:28 addendum. The author approved
`232f207` and authorized continuing without per-step approval.

New on `main`: `QuadraticTwists/ListCrossLocal.lean` (`entries_bound`, `listcross_factorization`,
`gloc_one`, `gzero`, `hasProd_le`, `hasProd_norm_le`, `gratio_bounds`). Steps 1 and 2 of the
20:28 list are done; see `docs/proofs/ListCross.md`. Audit: 434 modules, 3761 public results,
axiom union {propext, Classical.choice, Quot.sound}; `verification/ListCrossLocal_*.lean`.
No new premise; `Hadamard` remains the only new trust assumption of the day.

## Next steps (unchanged order)

3. Fubini: open h(log d/U) by `laplace_inversion` (c = 1, y = log d/U) and exchange with the
   F-series, using `pairF_summable` at s = v = 1/U and `lap_integrable_line`.
4. Dominated convergence on Re z = Re w = 1 split at |z|+|w| = U^{1/2}: `ratio_all`,
   `ratio_majorant`, `zeta_shift`, `gratio_bounds`, `lap_decay`; limit via `laplace_recip`.
   Needs ψ = χ_iχ_j as a Mathlib `DirichletCharacter` mod q_iq_j and n = q_iq_j∏P ≤ K^{O(1)}.
5. Hecke expansion with (20.1) (`ProductPeriod`), H_i ∼ c_{Q_i}U, `Exceptions.Estimates`.
