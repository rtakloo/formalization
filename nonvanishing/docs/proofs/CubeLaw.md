# The two product laws for finitely many Hecke coordinates

[CubeLaw](../../QuadraticTwists/CubeLaw.lean) formalizes the moment comparison in §§10–11 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, used for Corollary 1.5. The declarations are in `QuadraticTwists.Arithmetic.Transfer`.

Let P be a finite set of primes and r a positive integer whose prime divisors all belong to P. Let μ be a probability measure on [−2,2]. The only hypothesis about its moments is one-coordinate Sato–Tate orthogonality, ∫ Uₘ Uₙ dμ = δₘₙ. The proof uses the product measure μᴾ, with no independence assumption on the original family of forms.

* `basis_integral` uses [CubeBasis](CubeBasis.md) to express the r-th basis function as a product indexed by P. Mathlib’s `MeasureTheory.integral_fintype_prod_eq_prod` separates the integral into factors. Taking n = 0 gives mass one at r = 1. For r > 1 a prime divisor has positive valuation, so its factor vanishes.
* `basis_density_integral` inserts the product `cubeDensity` of the local Euler densities from [CubeEuler](CubeEuler.md). At p the moment is zero for odd valuation and p^(−vₚ(r)/2) for even valuation. The proof of `local_square_iff` constructs a square root by halving every even valuation. The proof of `local_sqrt_product` uses nonnegativity and squares the product. Thus the integral is exactly the [ordinary trace target](VerticalTrace.md), equal to 1/√r on squares and zero otherwise.
* `density_pos` and `density_continuous` hold on the closed cube. Specializing the weighted moment to r = 1 gives `density_mass`, so the density integrates to one. All three statements include P empty.

These are exact identities for the candidate limiting measures. Convergence of the empirical measures is a separate step.
