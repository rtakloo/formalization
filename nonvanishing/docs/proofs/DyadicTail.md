# Uniform truncation in §5

`QuadraticTwists.Arithmetic.DyadicTail.uniform` gives the arbitrary power saving for the discarded original lattice terms and the discarded quadrant integrals in §5 (TeX lines 1035–1070). It applies to both period choices. The only explicit standard analytic premise is the Gaussian contour formula from `MellinBounds.Inputs`.

For equal weights K, take T at least both Kqᵢ and at most K², u,v positive with v ≤ K. These conditions cover T = Kq∗ in the stated range q∗²uv ≤ K^(1−η). The estimate applies to any sequence of measurable cutoffs of modulus at most one. Their nonzero values in the positive quadrant must satisfy one of the three inequalities of `Discard`. The index k encodes the modulus c = k+1. For each fixed ξ and A positive, a single constant and starting weight work for all instances and cutoffs.

## Summing the moduli first

Write h = B√(vxy)/K with B = 4π exp(1). For each positive x,y, the Bessel majorant is a telescoping first difference in the modulus index. Its sum is at most 4h, with the additional factor 2^(−(K−3)) where c ≥ 2h. The factor √(xy) cancels the one in the denominator of the kernel. This gives a separable majorant for the discarded terms, without summing dyadic boxes by a geometric series.

With R = A+4, use the Mellin estimates at exponent 2+R/ξ. If 1+x/T or 1+y/T is at least K^ξ then the corresponding Mellin factor supplies K^(−R). Otherwise the modulus condition supplies this saving for sufficiently large K. At each point the resulting bound is a constant times K^(−R) times the product of two copies of the function (1+x/T)^(−2), extended by zero outside x > 0. Its integral is T by direct evaluation, and the sum over natural arguments is at most T by telescoping. The two-dimensional bound costs at most K⁴. Both infinite sums and the integral estimates are justified in Lean.

## Dyadic support

`guard_from_boxes` provides the conversion for weights supported in the union of discarded boxes [M/2,2M] × [N/2,2N]. Drop boxes for which M or N reaches T K^ξ, or for which 4B√(vMN) ≤ cK. The latter is equivalent to the angular parameter C ≤ πK/B. With this convention invoke `uniform` with ξ/2. The support and size hypotheses must be verified for the chosen weights. The lemma makes no assertion about the retained oscillatory integrals.
