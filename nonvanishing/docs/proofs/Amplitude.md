# Directional bounds in the logarithmic variables

Theorem `QuadraticTwists.Frequency.amplitudes` supplies the derivative input for the frequency truncation at the end of §5 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. Its only external input is the existing general Gaussian contour shift `MellinBounds.Inputs`.

**Uniformity.** One sequence D(n) works for every pair of instances of the same weight K ≥ 4, every positive integer u, and every dyadic box. The threshold is independent of n. The theorem controls all derivatives along (1,0), (0,1), and (1,−1), including the zeroth derivative.

Write b for the fixed dyadic bump. In the variables x = M exp(X) and y = N exp(Y) the normalized amplitude is the product of

    b(exp X) exp(X/2) V₁(u M exp X)
    b(exp Y) exp(Y/2) V₂(N exp Y).

The factor exp((X+Y)/2) accounts for the Jacobian after dividing by √(xy), up to the external factor √(MN). Each b(exp X) exp(X/2) is one fixed smooth compactly supported function. All its derivatives have compact support and finite uniform bounds, by Mathlib's support-of-derivative theorem and compactness.

At derivative order n use the two integer contours +1 and −1 of `SmoothMellin`, independently of n. On the side x ≥ Kq, the right contour bounds the nth Euler derivative of V by a constant times Kq/x. On the other side the left contour bounds the corresponding derivative of V−1 by a constant times x/(Kq). The difference between the derivatives of V and V−1 is at most one. Thus a single order-dependent bound applies to all positive arguments.

The chain rule identifies the nth directional derivative of V(a exp X) with its nth Euler derivative times the nth power of the coordinate of the direction. The recursive product rule combines the bounds for each factor and for the two coordinate profiles. The calculation yields the precise derivative sequences required in `Frequency.amplitude` for the actual complex-valued test. The separate logarithmic substitution in the integral and the general nonstationary estimate remain outside this module.
