# The unequal-character diagonal in §9

**[certain] Endpoint.** In `QuadraticTwists.Arithmetic.MixedDiagonal`, `estimate` establishes the diagonal approximation in Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §9, TeX lines 1566–1578. For all K ≥ 8, positive integers u,v and any upper bound B for the absolute partial sums of ψ = Re(χ₁χ₂), the error in replacing the smoothed diagonal series by L(1,ψ) is at most C B (u+v)/K. The constant is independent of the characters and the Hecke parameters. Here L(1,ψ) is the limit of ordered partial sums prescribed by `TraceError.Lproduct`.

The theorem `pointwise` bounds |MixedTrace.error P r|/√r by C′ B τ(r)/K, with C′ = 8 C. The theorem `weighted` sums this over all r ≤ X, X ≥ 1, giving Cε B X^(1+ε)/K. These results apply to the actual diagonal term of [MixedTrace](../../QuadraticTwists/MixedTrace.lean).

## Method

1. `converges` applies Mathlib's Dirichlet test for antitone multipliers to 1/(n+1). This proves the limit needed for the unsmoothed series without assuming its absolute convergence. The smoothed series converges absolutely by the vertical-line bounds in MixedTrace.
2. With t = K/(u+v), the difference function f(x) = (V₁(ux)V₂(vx)−1)/x satisfies |f| ≤ D/t and |f′| ≤ D min(t⁻²,x⁻²). These bounds follow by expanding the numerator as minus the sum of the two complements 1−V₁ and V₁(1−V₂). [EulerZero](EulerZero.md) supplies their logarithmic derivative estimates. The theorem `derivative_l1` proves the L¹ bound 2D/t by integration with a break at t.
3. For the actual summation, the mean value theorem bounds the variation on [n+1,n+2] by 6D times 1/(t+n+1) − 1/(t+n+2). This telescopes. The finite identity `Finset.sum_range_by_parts` therefore bounds every partial error by 7DB/t, including the end term. Passing to the two proved limits yields the inner estimate.
4. The Hecke divisor sum costs at most τ(r) copies, using u + r/u ≤ 2r and the two factors 1/√r. The final sum uses the ordinary divisor bound.

The external inputs are the standard Mellin contour shift and a bound on the character partial sums, plus the divisor bound for the weighted estimate. There is no partial summation hypothesis. [MixedCharacter.prefix_bound](MixedCharacter.md) supplies `Prefix` for the actual pair with B equal to the common period. The off-diagonal analysis is outside this module.
