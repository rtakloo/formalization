# From the Chebyshev recurrence to the model Hecke relation

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, Chebyshev expansion and the model for the typical size of the smooth mollifier. Lean namespace `QuadraticTwists.Typical`.

The input is an arbitrary real assignment x(p). The normalized polynomials have U₀ = 1, U₁ = x and Uₖ₊₂ = xUₖ₊₁ − Uₖ. Moving one index in the recurrence proves

    Uₐ₊₁ Uᵦ₊₁ − Uₐ Uᵦ = Uₐ₊ᵦ₊₂.

Induction gives `U_product`, with one term of degree (a−k)+(b−k) for every k between 0 and min(a,b). The proof uses no trigonometric division and covers x = ±2.

`coefficient_hecke` works for all positive integer inputs r,t. Put both products on the union of their prime supports. The product of local sums is a sum indexed by the local choices k(p). The map k ↦ ∏ p^k(p) is proved to be a bijection onto the common divisors of r and t by natural-number factorization. For a common divisor b the resulting coefficient is evaluated at (r/b)(t/b). This includes repeated primes, unit inputs and the empty prime support. `coefficient_prime` recovers the original assignment. No hypothesis about the quadrature or actual cusp forms enters these model identities.
