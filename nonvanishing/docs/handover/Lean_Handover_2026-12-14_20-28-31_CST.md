# Nonvanishing: Lean formalization handover (fourth addendum)

**14 December 2026, 20:01–20:35 CST.** Read the 17:55 handover, the 19:24, 19:35 and 19:45
addenda and `docs/proofs/ListCross.md` first. The author has authorized pushing verified work
directly to `main`.

## Environment (this session)

Lean 4.19.0 from the GitHub asset `lean-4.19.0-linux.tar.zst` (release.lean-lang.org is blocked),
elan from the GitHub release, `elan toolchain link leanprover/lean4:v4.19.0 <dir>`,
`lake exe cache get` (6641 files). Baseline `check.sh` at `c76589c` passed (430 modules, 3714
public results). Manuscript: the author uploaded
`Quadratic_Twists_2026-12-13_18-02-00_CST.tex`; its SHA-256 is `0df8d62c…ab456d9` [certain]. It
is not committed. This session read TeX 2288–2507 (§8) and 3559–3830 (§20.1–§20.3) in full.

## New results (all compiled; no sorry, admit or premise)

| Module | Result | Manuscript |
|---|---|---|
| `PairEuler` | `pair_euler`, `pairF_summable`: Euler product and absolute convergence of ∑_{d,e}F(d,e) for squarefree-pair multiplicative F with summable local data | "multiplicative in the pair", TeX 3770; finite → infinite products |
| `PairDirichlet` | `pair_factorization`: ∑F(d,e)d^{−s}e^{−v} = ζ(1+s)ζ(1+v)L(1+s+v,ψ)/(L(1+s,ψ)L(1+v,ψ))·𝒢, 𝒢 = ∏𝒢_p a convergent `HasProd`, Re s, Re v > 0 | TeX 3786–3791, 2450–2455 |
| `PairDirichlet` | `local_entries`, `local_entry_ram`: F(p,1), F(1,p), F(p,p) and the ramified F(1,p) from the §8 moment functional | TeX 2438–2447, 3771–3784 |
| `PairDirichlet` | `entries`, `gfac_types`: local factors of 𝒢 equal `Gloc`/`fB`/`fC`/`fD` by prime type | TeX 3781–3784 |
| `LaplaceLine` | `laplace_inversion`, `laplace_recip`, `lap_decay` | TeX 3809–3828 |

Audit after these: 433 modules, 3752 public results, 6580 declarations, axiom union
{propext, Classical.choice, Quot.sound}. `coverage.py`, `index.py --check`, checksums and
`verification/ListCrossSeries_2026-12-14_20-23-51_CST.lean` (log `listcross-series.log`) pass.
Trust assumptions unchanged: `Exceptions.Ratio.Hadamard` is the only new premise of the day.

## Observations on the manuscript

- [certain] The §20.3 entries agree with the §8 functional (now proved in Lean, not only sympy).
- [certain] The §20.3 convention ĥ(z) = ∫h(u)e^{zu}du is consistent with inversion on Re z = 1
  and with "(2πi)^{−1}∫ĥ(z)/z dz = ∫_0^∞h"; (20.4) states (∫_0^1 h)², the proof gives
  (∫_0^∞ h)²; these agree because h vanishes near [1,∞).
- [likely] No error found so far in TeX 3746–3830. The claim "𝒢(0,0) ≫_P (1+B)^{−2}" is the
  lower bound c_{Q} ≫ 1/log log; it follows from `primeFactors_euler` (not yet assembled).

## Next steps for (20.4), in order

1. Instantiate `pair_factorization` with `entries` (prove ‖entries‖ ≤ 4/p for ‖b‖ ≤ 1) and
   ψ = χ_iχ_j as a Mathlib `DirichletCharacter` mod q_iq_j (ψ(p) = 0 for p | q_iq_j is then
   automatic). Prove 𝒢(0,0) = c_{Q_i}c_{Q_j}∏_{p∈P}(1−ψ(p)/p)^{−1} with 𝒢(0,0) defined as the
   finite product of `gfac_types` values (unramified values are 1 by `gnum_one`).
2. Pass the finite-product bounds `gprod_near_one`, `ram_near_one_split`, `ram_size`,
   `unram_size` to the infinite product (limit of finite products along `HasProd`).
3. Open h(log d/U) by `laplace_inversion` at y = log d/U, c = 1, exchange sum and integrals
   (Fubini: `pairF_summable` at s = v = 1/U and integrability of ĥ on the line).
4. Dominated convergence on the double line integral, split at |z|+|w| = U^{1/2}, with
   `ratio_all`, `ratio_majorant`, `zeta_shift`, `lap_decay`; the limit uses `laplace_recip`.
5. Hecke expansion with eq. (20.1) (check `ProductPeriod`), H_i ∼ c_{Q_i}U, and
   `Exceptions.Estimates` (§20.4). Then Theorem 20.1, Corollary 20.2 and the remaining tracks.
