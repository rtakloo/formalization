# Exact harmonic second moment without local tests

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, “Evaluation of the two moments” and the displayed matrix entry preceding the squarefree diagonalization. Lean namespace `QuadraticTwists.Arithmetic.Sieve`.

`sharp_second_mean J ha H` takes an instance J, a positive length exponent a, and the standard Hecke relation `SecondStart.Hecke`. For B = box J ∅ a it gives an exact identity for the unnormalized Petersson sum of `B.value²`. Its three terms are the size ratio times Cq/log K, the logarithmic ratio, and the actual grouped trace correction divided by 4H². The constant `TraceError.Cq` retains its digamma, Euler and ramification contributions. The proof makes no asymptotic replacement.

- `empty_test_factor` evaluates the excluded-prime product using Mathlib's `Nat.totient_eq_mul_prod_factors`, including conductor one.
- `sharp_hecke_entry` applies the Hecke relation and rewrites the filter as divisors of the gcd. `sharp_atom_pair` converts both monomials to the corresponding eigenvalues and inserts the character factors.
- `sharp_second_expand` expands the square under the unnormalized finite weighted sum. `square_kernel` identifies its main matrix and `sharp_kernel_eval` applies the squarefree quadratic identity. The signed remainder is precisely `sharp_regroup` with the singleton test at one.
- Positivity of the normalizer follows from X ≥ 1. The cancellation of log K uses K > 1. No estimates for the correction or the total harmonic mass are assumed in this finite identity.
