# A proof of the divisor estimate

The arguments in §§6–10 of R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, use the classical estimate τ(n) ≪ₜ nᵗ for t > 0. The theorem `Arithmetic.Cost.divisorBound` proves the existing `Cost.DivisorBound` interface in Lean.

Mathlib's `Nat.map_div_right_divisors` and `Nat.card_divisors` identify the ordered factorization count with the product of k+1 over pᵏ exactly dividing n. The proof of `exponent_bound` uses Bernoulli's inequality to get k+1 ≤ d xᵏ whenever x ≥ 1, d ≥ 1 and d(x−1) ≥ 1. Put x = pᵗ. For p ≥ M = ⌈2^(1/t)⌉ take d = 1. For p < M take d = 1 + 1/(2ᵗ−1). There are at most M small prime factors. Thus the constant (1+1/(2ᵗ−1))ᴹ works for every n ≥ 1, including n = 1 by the empty product convention.
