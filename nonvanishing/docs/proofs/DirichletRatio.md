# Ratios of Dirichlet values near one (§20.2, equation (20.2))

Module: `QuadraticTwists/DirichletRatio.lean`, namespace `QuadraticTwists.Exceptions.Ratio`.
Manuscript: TeX lines 3676–3723 (equation (20.2)). Verified 14 December 2026.

## Endpoint

`ratio_uniform`: fix θ > 0 and an absolute constant C with `Hadamard C`. Take any sequence of
nontrivial Dirichlet characters χ_k modulo N_k ≤ K_k, any list sizes t_k → ∞ with t_k ≤ K_k, and
K_k → ∞. Suppose that eventually the primitive character inducing χ_k has no zero of
L(s, χ_k*) in the closed disk |s−1| ≤ R/U, where U = θ log K and R = √(log t). This is the
nonexceptional condition of §20.2. Then for every M and ε > 0, eventually for **all**
z, w with Re z, Re w ≥ 0 and |z|, |w| ≤ M,

    | L(1,χ)L(1+(z+w)/U,χ) / (L(1+z/U,χ)L(1+w/U,χ)) − 1 | ≤ ε.

This is (20.2) uniformly on compact sets. The half-plane contains the lines Re z = Re w = 1 used
in the paper. The L-function is Mathlib's `DirichletCharacter.LFunction`, so the statement
concerns the actual imprimitive function L(s, ψ).

## Proof structure

1. `primitive_second` follows the paper's deduction. At β = 1+u with u = R/U it bounds the finite
   sums ∑ Re 1/(β−ρ) by 1/u + 2C + ½ log K, using the Hadamard real-part identity,
   |L'/L(β)| ≤ 1/u + C and log(N*/π) ≤ log K. `Exceptions.zero_distance` converts this into
   summability and a bound (16/u)·B for ∑ 1/|s−ρ|² on |s−1| ≤ u/2. The differentiated formula
   gives |(L'/L)'(s,χ*)| ≤ (16/u)(1/u + 2C + ½ log K) + C ≪ U²/R.
2. `ratio_gronwall` proves the second-difference bound
   |L(0)L(z+w)/(L(z)L(w)) − 1| ≤ exp(D|z||w|) − 1 for a zero-free function with
   |(L'/L)'| ≤ D on the half-disk. It uses Grönwall's inequality along t ↦ tz. **No holomorphic
   logarithm of L(s,χ*) is constructed or assumed.** This replaces the paper's "integrating this
   second derivative twice".
3. `factor_eq` takes the exact factorization L(s,χ) = L(s,χ*)·∏_{p | N}(1 − χ*(p)p^{−s}) from
   Mathlib (`LFunction_changeLevel`, `factorsThrough_conductor`). `eprod_logData` gives the omitted
   factors exact principal logarithms, with second derivatives bounded by 4 log p.
   `sum_log_primeFactors` bounds their total by 4 log N ≤ 4 log K.
4. `ratio_bound` multiplies the two parts. `ratio_uniform` checks that
   (16/u)(1/u + 2C + ½ log K)(M/U)² and 4 log K (M/U)² tend to zero.

## Deviation from the manuscript (documented, not a weakening of (20.2))

The manuscript bounds the omitted Euler factors by O((1+log log K)²). The formalization proves
only O(log K), using (log p)²/p ≤ log p. Both are o(U²), which is all that (20.2) uses. The
sharper intermediate bound is **not** formalized. The conclusion (20.2) is proved in full
generality, and even on the closed half-plane.

## External input

`Hadamard C` (see `docs/External.md`) records standard facts for primitive nontrivial
characters (Davenport, *Multiplicative Number Theory*, Ch. 12): the real-part Hadamard identity
with digamma term bounded by C, the comparison with −ζ'/ζ, and the differentiated partial-fraction
formula with trigamma term bounded by C. Constructing an instance from Mathlib is open. That is
general analytic number theory, not a deduction of the paper.

## Uniformity over pairs (added 14 December 2026, review branch)

`ratio_all` proves the same limit uniformly at each stage. Eventually in k, the bound holds for
**every** nontrivial character of level N ≤ K_k whose primitive character is zero-free on
|s−1| ≤ R/U, and for all z, w as above. This is the paper's "uniformly" over nonexceptional
pairs. `ratio_uniform` is now its one-line corollary.

## The whole-line majorant (20.3)

Module `QuadraticTwists/RatioMajorant.lean`. Manuscript TeX 3724–3745.

`ratio_majorant`: eventually in k, for every nontrivial χ of level N ≤ K_k that is
nonexceptional, and all z, w with Re z = Re w = 1,

    |L(1,χ)L(1+(z+w)/U,χ) / (L(1+z/U,χ)L(1+w/U,χ))| ≤ 2e^{48}(1+|z|+|w|)^{96}.

The paper states ≪_θ (1+|z|+|w|)^C with an absolute C. Here both the constant and the
exponent are absolute.

Proof, following the manuscript's structure:
1. `LFunction_eq_exp`: on Re s > 1, L(s,χ) = exp(∑_p −log(1−χ(p)p^{−s})) (Mathlib's
   `LSeries_eulerProduct_exp_log` and `LFunction_eq_LSeries`).
2. `elog_diff`: at σ+iτ and σ = 1+δ the Euler logarithms differ by at most
   2∑_p p^{−1−δ}min(2,|τ| log p). This uses |log(1−x)−log(1−y)| ≤ 2|x−y| for |x|,|y| ≤ ½ and
   |p^{−iτ}−1| ≤ min(2,|τ| log p).
3. `prime_sum`: ∑_p p^{−1−δ}min(2,|τ| log p) ≤ 8(2 log(1+|τ|/δ)+1). **Deviation of method:**
   the paper splits log p at U/(1+|v|) and U and uses Mertens' estimates. Here primes are grouped
   in dyadic blocks [2^k, 2^{k+1}), where ∑ 1/p ≤ 4/k by Mathlib's `primorial_le_4_pow`
   (`pblock_recip`). The weighted harmonic sum ∑ min(1/k,a)e^{−λk} ≤ 2 log(1+a/λ)+1
   (`weighted_sum`) is telescoped. No Mertens premise is used.
4. `euler_compare` turns this into two-sided comparisons of |L|. With δ = b/U and τ = v/U,
   |τ|/δ = |v|/b. `ratio_majorant` writes R(z,w) as R(1,1) times three comparison factors,
   and bounds |R(1,1)| ≤ 2 by `ratio_all` at z = w = 1.

Step 4 is the only place the majorant uses the `Hadamard` input. Steps 1–3 are unconditional
and hold for every Dirichlet character.
