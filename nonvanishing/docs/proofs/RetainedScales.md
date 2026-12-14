# Bounds on the retained boxes

The theorem `SaddleGeometry.scales` in [RetainedScales](../../QuadraticTwists/RetainedScales.lean) combines the geometric cutoffs of §5 with the candidate indexing of §6 in Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*.

For a candidate (c,a,b) the modulus index used by [FiniteWindow](FiniteWindow.md) is c−1. Positivity of c therefore recovers c when passing back to the angular phase. At every retained dyadic box and for 0 < ξ ≤ 1/20, 2ξ < η, Q²v ≤ K^(1−η), the theorem gives three estimates.

- The angular scale satisfies C ≤ 4π K^(3/2) by the upper window bound.
- The Jacobian factor satisfies √(MN) ≤ K³ since both M and N are at most K³.
- The second signed scaled frequency satisfies |B| ≤ 8C by the retained frequency condition.

These bounds have no additional analytic input or large-weight threshold.
