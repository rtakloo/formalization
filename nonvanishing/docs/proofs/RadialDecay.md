# Radial decay at the transition and beyond

In §6 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, the cosine cutoff isolates the region where angular integration by parts is unavailable. In the exterior range $ab\ge Q^2v$, an alternative to analyzing the Gaussian integral in that region is to integrate by parts directly along both logarithmic coordinates at once. The argument below uses the normalization of [LogCoordinates](LogCoordinates.md). It includes equality.

Let $w=\exp((X+Y)/2)$, so $1/2\le w\le 2$ on the box. When $C^2\le4AB$, squaring gives $|Ae^X+Be^Y|\ge Cw$ for either common sign of A and B. For the angular phase $\Phi$ and the derivative $D=\partial_X+\partial_Y$ we get

$$
|D\Phi|\ge Cw(1-|\sin t|)\ge \frac{(C\cos t)^2}{4C}.
$$

For $|C\cos t|\ge K/16$ and $C\le 4\pi K^{3/2}$ this is at least $\sqrt K/(4096\pi)$. All positive orders of differentiation in this direction give exactly $D\Phi$. The proof of `Frequency.radial_amplitudes` extends the [earlier estimates](Amplitude.md) to the direction (1,1) using the product derivative formula with both coordinate speeds equal to one.

The theorem `Frequency.radial_decay` uses the standard general integration-by-parts bound `RadialIBP` with exponent $2s$ and the ordinary Mellin contour shift. In `RadialIBP` the support is a fixed compact box, the test has uniform derivative bounds in one direction, and the phase derivative has magnitude at least $R>0$ with each higher derivative bounded by the first pointwise on the box. For $R<1$ the conclusion follows from the trivial integral bound. For $R\ge 1$ repeated integration by parts on the parallel lines gives arbitrary decay in R. This premise includes no specific phase or parameter of the paper. The resulting constant in the bound by $D_s K^{-s}$ is chosen before both forms, the Hecke parameters, the dyadic scales and the frequencies. Angular localization and summing errors over the finite boxes are separate steps.

## Direct integration by parts

[RadialDirect](../../QuadraticTwists/RadialDirect.lean) supplies `Frequency.Radial.direct : RadialIBP` from Mathlib alone. The proof shears the plane by $(x,b)\mapsto(x,x+b)$ and integrates first in x. The translated support lies in $[-1,1]\times[-2,2]$, so Fubini applies to the continuous compactly supported integrand. Put $G=i\partial_x\Phi$ on the line and write $w=e^{i\Phi}$. After j integrations by parts the integrand, up to sign, is $F_j w/G^{2j}$, where $F_0$ is the original test. The next numerator is

$$
 F_{j+1}=F_j'G-(2j+1)F_j G'.
$$

The product rule shows each fixed derivative of $F_j$ has norm at most a constant times $|G|^j$. On the closed slice of the band one has $|G|\ge R$. Outside the slice every numerator vanishes on a neighborhood, so the quotient extended by zero is differentiable there even at a zero of G. This verifies the classical integration-by-parts hypotheses with no endpoint contribution. Bounding the remaining integral after $\lceil s\rceil$ iterations for $R\ge1$ and after zero iterations for $R\le1$ proves the asserted estimate.
