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

## Remaining for §20.2

The whole-line polynomial majorant (20.3) (`ratiosize`) is **open**. It needs the Euler-product
logarithm (`DirichletCharacter.LSeries_eulerProduct_exp_log`) and Mertens-type prime sums
(`Sieve.PrimeEstimates`).
