# The squared local multiplier

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, second-moment contribution of the local factors. Lean namespace `QuadraticTwists.Arithmetic.Sieve`.

`act` encodes one multiplication by 1 − a λ(p) + a² on Hecke indices, with a = χ(p)/√p. For p dividing n it includes the term at n/p. `actTwice_eigen` proves the resulting identity with the square of the polynomial for every positive n using only the Hecke relation. The argument includes the cases p = 2 and p dividing the conductor.

For n = p^k r with p coprime to r, `act_main_pow` proves that the action on α(n)τ(n) gives (1 − a²)α(n)τ(r). This uses the exact factor τ(p^k r) = (k+1)τ(r). Applying the operator a second time cancels every k ≥ 1 and leaves (1 − a²)α(n)τ(n) for k = 0, as stated in `actTwice_main`. The proof never divides by a. No Hecke assumption enters this arithmetic computation.

`factor_insert` identifies the surviving constant with the change in the Euler product. For a conductor prime the product already includes this prime and a = 0. The initial formula `empty_test_factor` is supplied by SharpSecond. The calculation concerns the coefficient without the logarithm. The separate shift −log(s)/2 in `shifted_square_kernel` accounts for a fixed local index s in the full diagonal.
