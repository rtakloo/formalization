# Small positive discriminant

The [SmallDelta](../../QuadraticTwists/SmallDelta.lean) calculation applies the angular and radial arguments of [Transition](../../QuadraticTwists/Transition.lean) to part of the candidate range in §6 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. It gives a direct alternative to the truncation of the radial Fourier transform in this range.

Let w = 2√(AB), where A and B are the two scaled frequencies. At a candidate, Δ² = C²−w². On the support of the angular cutoff we have |C cos t| ≥ K/16. If 0 < Δ < K/32 then Δ² ≤ (C cos t)²/4. The factor w replaces C in the arithmetic–geometric mean bound for the two exponential terms. Since C(C−w) ≤ Δ² and cos²t ≤ 2(1−|sin t|), one obtains

$$
2 C (w-C|\sin t|) \ge \tfrac12 (C\cos t)^2 .
$$

The normalized log-coordinate window has exp((X+Y)/2) ≥ 1/2. Thus the derivative along (1,1) has absolute value at least √K/(8192π) when C ≤ 4π K^(3/2). In this direction every positive order derivative of the phase equals its first derivative. The direct integration-by-parts estimate and the angular estimate for the complementary cutoff now give an arbitrary power saving for the normalized integral.

`SaddleGeometry.small_delta` takes exponent eight and restores the factor √(MN)/(2π), losing at most K³. The resulting bound on the actual `CandidateSum.piece` is T K^(−5) with one constant for all equal-weight pairs at K ≥ 6. The only external hypothesis is the existing Gaussian contour shift. This estimate concerns the small-Δ range. It does not supply the leading asymptotic on the central range.
