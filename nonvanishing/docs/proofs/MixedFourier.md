# Davenport cancellation at rational frequencies

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12, the appeal to Green and Tao [GT], Example 3, equation (1.3) and §5, for Davenport's estimate. Lean namespace `QuadraticTwists.Arithmetic.MixedInput`.

`AdditiveDavenport` is the single analytic hypothesis of `additive_input`. It asks for a positive C valid simultaneously for all q ≥ 1, all j modulo q, and all integers n ≥ 0, with

    |∑_{1≤a≤n} μ(a) exp(2πi ja/q)| ≤ C n/(1+log(n+1))³.

The additive character is Mathlib's `ZMod.stdAddChar`. This is the exponent-three rational-frequency restriction of the estimate cited by the manuscript. For n≥1, 1+log(n+1) ≤ (1+1/log 2)log(2n), so the normalization only changes the constant. The zero sum at n=0 and finitely many small n cause no asymptotic restriction. Davenport's theorem itself remains external.

`finite_expansion` uses `ZMod.invDFT_apply` and discrete Fourier inversion to express any q-periodic real function v as a sum of those characters. `periodic_davenport` applies the triangle inequality with a new constant C times one plus the sum of the absolute Fourier coefficients. The dependence on q and v is allowed for the fixed pair of §12. The [mixed input theorem](MixedInput.md) now gives the harmonic bound and all signed and character estimates with one constant.
