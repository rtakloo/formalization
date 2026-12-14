# Finite Hecke tests in the second harmonic moment

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, “Evaluation of the two moments”, including the part of the logarithm supported on P. Lean theorem `QuadraticTwists.Arithmetic.Sieve.tested_second_mean`.

The theorem assumes the standard Hecke relation and an explicit finite expansion of λ(r) times the square of the local test factor into local Hecke eigenvalues λ(s) with real coefficients γ(s). Every active s is positive, supported at primes of P and at most L. No uniform size bound on the coefficients is needed for the equality.

1. `shifted_hecke_entry` applies the Hecke relation to m and n. Coprimality of s with both implies coprimality with each reduced index (m/b)(n/b), so the additional eigenvalue inserts s multiplicatively.
2. `shifted_atom_pair` uses `shifted_square_kernel` to identify the resulting main matrix with the tensor kernel at the shifted parameter Cq − log(s)/2. The other term is the exact signed square trace error.
3. `tested_second_expand` carries out the finite expansion under the unnormalized harmonic weights. `shifted_moment_eq` applies the quadratic identity for the sharp profile, and `shifted_moment_sum` collects the two linear functionals of γ.
4. The final equality uses `sharp_regroup_all` before dividing by 4H². With W(s) = γ(s)α(s)τ(s), the leading multiplier is c_q times the sum of W(s), and the local logarithmic contribution is exactly −c_q times the sum of W(s)log(s)/2 divided by H. The signed remainder is `Cost.rawCorrection` for the same S, γ, two sharp coefficient sequences, bound L and exponent a, divided by 4H².

This identity isolates the finite expansion and the estimates required to deduce a limit. It does not by itself assert those estimates.
