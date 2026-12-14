### §5 • Uniform bounds for every logarithmic derivative

**[certain] Checked in `QuadraticTwists.Arithmetic.SmoothMellin`.** Theorem `estimates` proves both estimates following (5.1) in Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §5. For any fixed integer j≥0 and real A>0 one constant C≥1 and one threshold K₀ work for every arithmetic instance of weight K≥K₀, every conductor q and every real x>0. Writing E f(x) = x f′(x), the bounds are

- |Eʲ V(x)| ≤ C (1+x/(Kq))^(−A).
- |Eʲ (V−1)(x)| ≤ C (x/(Kq))^A.

**Exact identification.** `as_integral` gives equality in ℂ with the paper's inverse Mellin integral, including the 2π factor for the parameter dt. `weight_nat` identifies the positive integer samples with `Functional.V`. `smooth_weight` proves infinite differentiability on the positive axis. `derivative_integral` gives the precise multiplier (−s)^j. These four results need no external contour premise.

**External input and proof.** The sole additional premise in `estimates` is the general bounded-strip Gaussian residue shift already specified in `MellinBounds.Inputs`. First `move` shifts the undecorated profile. Differentiate the resulting identity on each fixed line, which avoids an invalid boundedness requirement for the polynomial multiplier on an infinite strip. In logarithmic coordinates u = log x the next integrand is dominated locally by its unscaled absolute value times exp(−a u+|a|), with a the real part of the contour. `moment_diff` verifies the hypotheses of Mathlib's differentiation-under-the-integral theorem, using integrability of every polynomially weighted Gaussian proved in `MellinBounds`. Conjugation and reflection prove that the resulting integrals are real. Shifting to lines ±m with integer m>A and K≥4m gives the uniform estimates by the two Gamma recurrences. The residue 1 disappears exactly for j>0.

**Application.** `exp_profile` and `exp_bound` control the jth ordinary derivative in z of V(x exp(bz)) uniformly for |b|≤1, x>0 and z real. This supplies the individual Mellin-weight estimates for the substitutions in §§5–6. It does not by itself prove all estimates on products of cutoffs or the complete stationary-phase analysis.
