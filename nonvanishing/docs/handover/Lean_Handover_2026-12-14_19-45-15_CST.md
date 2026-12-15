# Nonvanishing: Lean formalization handover (third addendum)

**14 December 2026, 19:36–19:45 CST.** Read the 17:55 handover and the 19:24 and 19:35 addenda first.

## Refs

| Ref | SHA | Status |
|---|---|---|
| `main` | `a038e9c3b5ccb16c73bc2c9189732451c752e5c4` | Fast-forwarded at 19:36 on the author's "commit and continue". Contains ConductorPrimes and ZetaLine. |
| `review/2026-12-14-localfactor` | proof commit `49b8acf`, then this addendum | **Awaiting author review** |
| older `review/2026-12-14-*` branches | in `main` | Can be deleted |

## New: `QuadraticTwists/LocalFactor.lean`

Proves `gloc_bound`, `gloc_lip` and `gprod_near_one` for the unramified local factor of 𝒢,
from the manuscript's stated entries F(p,1), F(p,p); see `docs/proofs/ListCross.md`.
Audit at `49b8acf`: 429 modules, 3,697 public results, 6,483 declarations, axiom union
{propext, Classical.choice, Quot.sound}. No sorry, admit or premise. `Hadamard` is still the
only new trust assumption of the day.

## Next steps for (20.4)

1. Ramified factors (p | q_iq_j or p ∈ P): local factors with entries F(1,p) = 1/(p−1) or
   constant only. Bound 𝒢/𝒢(0,0) by (1+B)^C on the quadrant via `primeFactors_euler`,
   `primeFactors_logrecip`, and the lower bound 𝒢(0,0) ≫ (1+B)^{−2}.
2. The factorization ∑F(d,e)d^{−s}e^{−v} = ζ(1+s)ζ(1+v)L(1+s+v)/(L(1+s)L(1+v))·𝒢(s,v)
   as an identity of absolutely convergent Euler products for Re s, Re v > 0, together with the
   passage from finite to infinite products. Mathlib's `eulerProduct_completely_multiplicative`
   and `LSeries_eulerProduct_exp_log` are the likely tools.
3. The derivation of F(p,1), F(p,p) from the §8 local functionals (sympy-checked in
   `tools/listcross_local.py`).
4. Laplace inversion and dominated convergence (inputs: `ratio_all`, `ratio_majorant`,
   `zeta_shift`, `gprod_near_one`).
5. The Hecke expansion with eq. (20.1), H_i ∼ c_{Q_i}U, then `Exceptions.Estimates`.
