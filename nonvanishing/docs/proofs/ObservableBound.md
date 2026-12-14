# Uniform bounds for fixed square-index tests

In the alternative finite test used for §11, `Arithmetic.Transfer.observable F N` is a sum of λ_f(n²)/n for 1 ≤ n ≤ N. The theorem `local_square` verifies that each index n² is supported on the primes in `places N`, since any prime dividing n² divides n.

The input `Ramanujan` is Deligne's bound |λ_f(p)| ≤ 2 at primes for normalized Hecke eigenvalues. Together with `SecondStart.Hecke`, it suffices for the uniformity needed here. If n = pr, the Hecke relation expresses λ_f(n) as λ_f(p)λ_f(r) minus λ_f(r/p) when p divides r, with the correction zero otherwise. Strong induction starting at the normalized coefficient λ_f(1) = 1 gives |λ_f(n)| ≤ 3r² ≤ n² in the inductive step. Therefore a valid positive bound for the observable is 1 + ∑_{1 ≤ n ≤ N} n³. Only uniformity in the form and its weight at fixed N is claimed. The bound covers N = 0 as well.

For the local test of §10, `test_bound` uses |χ(p)/√p| ≤ 1 and Deligne's prime estimate to bound the product by 4 to the cardinality of the chosen prime set. This includes primes at which the character is zero.
