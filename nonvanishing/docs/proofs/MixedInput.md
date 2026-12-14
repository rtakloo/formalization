# Positivity and a common constant for the mixed series

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. Lean namespace `QuadraticTwists.Arithmetic.MixedInput`.

For a fixed pair of distinct primitive real twists, [weighted partial summation](MixedPartial.md) gives the limiting signed mean V. [The finite hyperbola argument](MixedReciprocal.md) proves VL=1. To settle the sign, `mean_error` applies the harmonic estimate with remainder B/x to the divisor expansion of H. The [nonnegative coefficients](MixedCharacter.md) give H(x)≥0, while the signed estimates give H(x) ≤ V log x + B + 6C + 2C|γ|. A negative V contradicts this inequality for sufficiently large x. Since VL=1, it follows that L>0.

With C the periodic cancellation constant and Q the common period, `input` takes max(Q,4C) for both `MixedSeries.Input` and `MixedSeries.HarmonicBound`. The latter uses [the harmonic estimate](MixedHarmonic.md) with γ equal to Euler's constant and error at most 1/x. The only external premise is periodic cancellation, reduced in [MixedFourier](MixedFourier.md) to Davenport's additive estimate.
