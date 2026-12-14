# Approximating the positive part by a single local Hecke polynomial

This is part of the square-index alternative to the removal of harmonic weights in §11 of R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. Lean namespace `QuadraticTwists.Arithmetic.Transfer`.

`HeckeSpan P f` requires a finite list of positive indices supported on P and real coefficients valid simultaneously for every population and every form. Closure under addition uses extension by zero to the union of the supports. For multiplication, the full Hecke relation expands a pair of eigenvalues at m,n into terms at (m/b)(n/b) for common divisors b. Each resulting index is positive and has no prime factor outside P. This proves closure under products, powers and arbitrary real polynomial evaluation.

`observable_span` places the finite sum of square-index eigenvalues in this algebra for P the primes up to N. `continuous_approximation` uses the uniform compact interval in `ObservableBound` and mathlib's `exists_polynomial_near_of_continuousOn` (Weierstrass approximation, `Mathlib.Topology.ContinuousMap.Weierstrass`). Choosing the function x ↦ max(x,0) gives `approximation`. Both N and the precision are fixed before the choice of coefficients, and every population is quantified afterwards. The finite support of the polynomial need not be bounded independently of N or the precision.

The relative inputs are the normalized Hecke relation and Deligne's prime bound. The approximation polynomial is allowed to take negative values. Any argument using positivity must apply it to the actual positive part or account for the uniform error.
