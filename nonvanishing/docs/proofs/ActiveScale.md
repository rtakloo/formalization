# A single constant for the active angular estimates

Theorem `QuadraticTwists.Active.scale` in [ActiveScale](../../QuadraticTwists/ActiveScale.lean) verifies the numerical inequalities used to assemble the Fourier estimates of §6, Lemma 6.1 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. These inequalities require no external analytic premise.

Suppose K/32 ≤ d ≤ 32K, K/2 ≤ ν ≤ K, d ≤ C ≤ 4π K^(3/2) and 1 ≤ U ≤ C. Use the Fourier interval of radius R = K^(1/4). This fixed exponent is independent of the scale-window exponent ξ. Choose K large enough to have K ≥ 32 and R ≥ 24576π. Then 6CR ≤ d², as required for the inverse angular substitution. The larger Fourier interval still fits the positive-cosine branch throughout the active range.

For E > 0 the common constant B = 32 + 16E + 8(1+2π)E controls all the target estimates. The radial normalization √(πd/(Uν)) is at least 1/(8√U). The inequalities (1+R)^n ≥ K² for n ≥ 8 and √U ≤ K² let the two Fourier tails and E K^(−4) fit within the error B C/(d K²) times the radial normalization. The theorem also checks the moment and Gaussian constants. It supplies the numerical comparisons once the estimates with constant E are proved.

For the actual retained boxes, `Active.u_lower` proves U ≥ 1 for all sufficiently large K in the range 0 < ξ ≤ 1/20, 2ξ < η, Q²v ≤ K^(1−η). Each spacing is at least one by [Frequency](Frequency.md), and the two signed integer frequencies have positive integer product. The threshold is uniform in the instance, period, indices, triple and box.
