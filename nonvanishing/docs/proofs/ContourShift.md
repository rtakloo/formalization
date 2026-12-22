# The vertical contour shift of §5

`Arithmetic.MellinBounds.Contour` was a premise: the residue theorem for
`exp(z^2) F z / (2 π z)` between the lines `Re = 2` and `Re = a`, with
`F` differentiable and bounded on the strip between them. It is now a
theorem, `MellinBounds.contour_holds`, and `inputs_hold` discharges the
bundle `MellinBounds.Inputs` with it. Nothing about the statement
changed; the hypotheses and the normalization are those the §§5-6
estimates already used.

## The route

Mathlib supplies Cauchy-Goursat for a rectangle,
`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`.
`rect_zero` puts it on the rectangle whose vertical sides lie on the two
lines and whose horizontal sides are at height `±T`. Taking `T` to
infinity then needs two things of the integrand: that its vertical
integrals converge to the integrals over the whole lines, and that its
horizontal sides vanish.

Both come from the Gaussian factor, which is in the integrand for
exactly this purpose. `g_bound` of §6 already gives
`‖g (line a t)‖ ≤ cost a * damping t` with `damping t = exp (-t^2)`, so
`line_integrable_of_bounded` makes the integrand integrable on each line
of the strip and `MeasureTheory.intervalIntegral_tendsto_integral`
identifies the limit. On a horizontal side `gauss_side` bounds the
integrand by `exp ((max 2 |a|)^2)/(2π) · exp (-T^2)/T`, since the modulus
of a point at height `T` is at least `T`; `gauss_over_linear` sends that
to zero, so `horizontal_tendsto` kills both sides.

With `a > 0` the origin is outside the strip, the integrand is
differentiable throughout it, and `contour_pos` concludes that the two
vertical integrals agree.

With `a < 0` the origin is inside. Rather than compute a residue,
`polePart` removes the pole: with `gaussTimes F z = exp (z^2) * F z`, the
function `dslope (gaussTimes F) 0` extends across the origin, and
`Complex.differentiableOn_dslope` on a small ball inside the strip gives
`dslope_diff`. Off the origin `dslope_eq` reads

    dslope (gaussTimes F) 0 z / (2π) = integrand F z - (F 0/(2π)) * z⁻¹,

so the rectangle identity for `polePart` is the identity for the
integrand less an explicit simple pole. That pole integrates in closed
form: `pole_deriv` exhibits `arctan (y/c) - i log (c^2+y^2)/2` as an
antiderivative of `(line c y)⁻¹` along the line, whence
`pole_integral` gives `2 arctan (T/c)` over `[-T,T]`, the logarithm
cancelling because it is even. As `T` grows this tends to `π` on the
right line and to `-π` on the left, by `two_arctan_pos` and
`two_arctan_neg`, and the two contributions add to `F 0`. That is
`contour_neg`.

## What this does not cover

`DiffTrace.GaussianShift` and `DiffTrace.PolyShift` are the same theorem
for `e^(s^2) P(s^2) F(s)/s^(j+1)` with `deg P ≤ j/2`, where the pole has
order `j+1` and the residue is a Taylor coefficient. At `j = 0` the
kernel is constant and the statement reduces to `Contour`; for general
`j` it does not. Proving it asks for machinery this module does not
build: the Taylor polynomial of `exp (s^2) P(s^2) F s` subtracted to
order `j`, the holomorphic extension of the quotient, the integrals of
`(line c y)^(-m)` for `2 ≤ m ≤ j+1`, which vanish in the limit, and the
identification of the surviving coefficient with
`∑ n, gaussianCoeff p n * iteratedDeriv (j-2n) F 0 / (j-2n)!`, a Cauchy
product of three series. Both remain premises, recorded in
[External.md](../External.md).
