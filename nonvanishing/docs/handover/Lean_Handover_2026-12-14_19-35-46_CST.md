# Nonvanishing: Lean formalization handover (second addendum)

**14 December 2026, 19:28–19:35:46 CST.** Read the 17:55 handover and the 19:24 addendum first.

## Refs

| Ref | SHA | Status |
|---|---|---|
| `main` | `c12914db14f36925d080acc4c8a8e760fe9e1743` | Fast-forwarded at 19:28 with the author's approval. Contains (20.2), `ratio_all` and (20.3). |
| `review/2026-12-14-listcross` | see `git log` (proof commit `04587a1`, then this documentation commit) | **Awaiting author review** |
| `review/2026-12-14-handover`, `review/2026-12-14-ratio-continued` | merged into `main` | Can be deleted |

## New on the review branch

- `ConductorPrimes.lean` (unconditional, from `primorial_le_4_pow`): `primeFactors_logrecip`,
  `primeFactors_recip`, `primeFactors_euler`. These are the log log-type bounds over p | n that
  §20.3, (MH) and Theorem 20.3 need, with J = `splitJ n` ≍ log log 3n.
- `ZetaLine.lean`: `zeta_line` (‖ζ(1+δ+iτ)‖ ≤ 1 + 1/(δ log 2)) and `zeta_shift`
  (‖ζ(1+z/U)‖ ≤ 3U on Re z = 1).
- `tools/listcross_local.py`: symbolic verification of the local entries F(p,1), F(p,p) and of
  |𝒢_p − 1| ≤ 264/(p−1)². **Not a Lean proof.**
- `docs/proofs/ListCross.md`: status of every §20.3 input.

Audit at `04587a1`: 428 modules, 3,673 public results, 6,446 declarations, axiom union
{propext, Classical.choice, Quot.sound}. `coverage.py`, `index.py --check` and the checksums
pass. Trust assumptions are unchanged: `Exceptions.Ratio.Hadamard` is still the only new
premise of the day.

## Next steps for (20.4), in order

1. Formalize 𝒢_p: generate the 57 monomials from `tools/listcross_local.py`, prove the identity
   by `field_simp; ring`, and bound term by term. Then the Lipschitz bound via
   |p^{−s} − 1| ≤ |s| log p.
2. Conductor primes and the primes of P: 𝒢/𝒢(0,0) ≪ (1+B)^C using `primeFactors_*`.
3. Laplace inversion through Mathlib's Fourier inversion. Dominated convergence using
   `ratio_all`, `ratio_majorant`, `zeta_shift`, split at |z|+|w| = U^{1/2}.
4. The Hecke expansion with eq:mixed and H_i ∼ c_{Q_i}U. Check which pieces exist in
   `MixedSeries`, `Harmonic`, `Squarefree` and `ProductTail`.
5. Instantiate `Exceptions.Estimates` (§20.4).
