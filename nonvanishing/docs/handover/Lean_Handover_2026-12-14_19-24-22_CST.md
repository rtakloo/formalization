# Nonvanishing: Lean formalization handover (addendum)

**Session of 14 December 2026, continued 19:05–19:24 CST (Chicago).** Read `Lean_Handover_2026-12-14_17-55-18_CST.md` first. This addendum covers what changed after the author's instruction at 19:05 ("you can continue; you can also push this to main").

## Repository state

| Ref | SHA | Content | Status |
|---|---|---|---|
| `main` | `013fc3463eb229ce17411490213ed84463077e01` | Fast-forward from `6578bbe` to the 17:55 handover commit, as authorized | On `main` |
| `review/2026-12-14-handover` | `013fc34…` | Same commit as `main` | Can be deleted |
| `review/2026-12-14-ratio-continued` | `b1be4acd45ee4a1867610b6d64388c35c1c7e8c8` | `ratio_all` and `RatioMajorant` (20.3) | **Awaiting author review. Not on `main`.** |
| `review/2026-12-14-ratio-continued` (next commit) | see `git log` | This addendum | Awaiting review |

**Rule in force:** new proofs go to `review/...` branches. `main` changes only with the author's approval.

Verification at `b1be4ac` used Lean 4.19.0 and Mathlib `c44e0c8`. `check.sh --record` passed: 426 modules, 3,658 public results, 6,411 declarations, axiom union {propext, Classical.choice, Quot.sound}. `coverage.py` (new checks for `ratio_all`, `ratio_majorant`), `index.py --check`, `sha256sum -c SHA256SUMS` and `verification/RatioMajorant_2026-12-14_19-22-01_CST.lean` (log `verification/ratio-majorant.log`) also passed. No sorry, admit or new axioms. Trust assumptions are unchanged: the only new premise of the session is still `Exceptions.Ratio.Hadamard`.

## New results

1. **`DirichletRatio.ratio_all`** closes gap 2 of the 17:55 handover. Eventually in k, for **every** nontrivial `DirichletCharacter ℂ N` with N ≤ K_k whose primitive character's `LFunction` has no zero in ‖s−1‖ ≤ `radius θ (K k) (t k)`, and all z, w with Re ≥ 0 and ‖z‖, ‖w‖ ≤ M, the ratio is within ε of 1. `ratio_uniform` is its corollary, with an unchanged statement.

2. **`RatioMajorant.ratio_majorant`** proves (20.3). Eventually, for every such nonexceptional χ and all z, w with Re z = Re w = 1,
   ‖R(z,w)‖ ≤ 2·e^48·(1+‖z‖+‖w‖)^96.
   The constant and the exponent are absolute. The paper has ≪_θ with an absolute exponent C.
   - `elog_diff` and `euler_compare` are **unconditional**, for every Dirichlet character. They use Mathlib's `LSeries_eulerProduct_exp_log`.
   - `prime_sum` bounds ∑_p p^{−1−δ} min(2, |τ| log p) by 8(2 log(1+|τ|/δ)+1), **unconditionally**. It uses dyadic blocks with Mathlib's `primorial_le_4_pow` instead of the paper's Mertens split. This is a documented deviation of method; the statement is the same.
   - Only \|R(1,1)\| ≤ 2 uses `Hadamard`, via `ratio_all`.

## Next work: §20.3, equation (20.4) `listcross` (not started)

Manuscript TeX 3746–3830. Inputs and their status:

| Ingredient | Status / plan |
|---|---|
| Mixed moment (20.1) `eq:mixed`, error O(K^{−1/2+ε}√(q_iq_j)X²) | Check the Lean status of eq:mixed in `docs/Claims.md` (Theorem 20.1 notes) and `ProductTail`/`MixedTrace`. The two-period trace is proved. Confirm the full expansion is available. |
| Local entries F(p,1), F(p,p), and the factorization ∑F(d,e)d^{−s}e^{−v} = ζζ·L/(LL)·𝒢 | Algebra on Euler factors. Hand check: with x = p^{−s}, y = p^{−v}, b = ψ(p), the factor 1 + (1−b)(x+y)/(p−1) + ((p−2)b+1)xy/(p−1)² agrees with (1−x/p)^{−1}(1−y/p)^{−1}(1−bxy/p)^{−1}(1−bx/p)(1−by/p) up to O(p^{−2}). Prove 𝒢_p = 1 + O(p^{−2}) and ∂𝒢_p = O(log p/p²) uniformly on Re s, Re v ≥ 0. Needs the precise definitions from §8 (`sec:moll`, local divided difference). |
| 𝒢/𝒢(0,0) ≪ (1+B)^C and → 1 on \|s\|+\|v\| ≤ U^{−1/2} | **Needs log log-type prime sums** over p \| q_iq_j: ∑ 1/p ≪ log(1+B) and ∑ log p/p ≪ 1+B with B = log log K. O(log K) would not suffice (see the 17:55 handover). Mertens is available as `Sieve.PrimeEstimates`/`PrimeSum.Mertens`. An unconditional route via `primorial_le_4_pow` as in `prime_sum` may also work. |
| \|ζ(1+z/U)\| ≪ U on Re z = 1 | Elementary: \|ζ(σ+it)\| ≤ ζ(σ) ≤ σ/(σ−1). Mathlib has `riemannZeta` with its Dirichlet series for Re s > 1. |
| H_i ∼ c_{Q_i} U | Search `Harmonic.lean`, `Squarefree.lean`, `MixedSeries.lean` for H_Q(X) asymptotics. |
| Laplace inversion h(y) = (2πi)^{−1}∫_{(1)} ĥ(z)e^{−zy}dz, and (2πi)^{−1}∫_{(1)} ĥ(z)/z dz = ∫_0^∞ h | Through Mathlib's Fourier inversion applied to u ↦ h(u)e^{u}, which is a Schwartz function for compactly supported smooth h. |
| Dominated convergence on Re z = Re w = 1 | The integrand converges on compacts by `ratio_all`. The majorant is `ratio_majorant`, the ζ bound, (1+B)^C for 𝒢, and the rapid decay of ĥ. Split at \|z\|+\|w\| = U^{1/2} as the paper does. |

After §20.3: §20.4 (instantiating `Zeros`/`Products` with Kronecker-symbol characters as Mathlib `DirichletCharacter`s, deriving N ≤ K from `product_range`, and building `Exceptions.Estimates`). Then Theorem 20.1 and Corollary 20.2. The remaining tracks are as in the 13:32/16:53 handovers (§4, §§20.5–20.6, §21, §§22–30).

## Environment

Clone `rtakloo/formalization` (the session needs the GitHub App grant). The toolchain comes from the GitHub release asset `lean-4.19.0-linux.tar.zst`, linked with `elan toolchain link leanprover/lean4:v4.19.0 <dir>`, because `release.lean-lang.org` is blocked. Run `lake exe cache get`, which needs `lakecache.blob.core.windows.net`. A full build from cache takes about 15 minutes on 2 cores.
