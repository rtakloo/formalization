# First moment with a Hecke insertion

**Endpoint.** [FirstMoment.equation_2_2](../../QuadraticTwists/FirstMoment.lean) proves the complex norm estimate in Theorem 2.1, equation (2.2) of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. For every η,A > 0 it chooses C > 0 and a threshold before the instance and r. For every admissible instance at or above the threshold, every integer r ≥ 1 with qr ≤ K^(1−η) satisfies

$$
\left|\sum_i \omega_i\lambda_i(r)L_i-\frac{2\chi(r)}{\sqrt r}\right|
 \le C K^{-A}.
$$

The trace is unnormalized. The basis has positive dimension. The primitive quadratic character may have conductor one. The condition on the sign is explicit. The separate assertion (2.1) in the same theorem still requires the square trace construction.

## Data and accepted results

- [Arithmetic](../../QuadraticTwists/Arithmetic.lean) uses a basis of actual level-one cusp forms with first coefficient one and the Hecke recurrence, a primitive Dirichlet character of square one and an entire twist agreeing with the Dirichlet series on Re s > ℓ+1. Here K = 2ℓ and the variable for the unnormalized coefficients is s. The continued function is unique by `Continued.unique`. The article's central value at 1/2 is the value at ℓ in these coordinates. Construction of the basis and continuation from the weight and discriminant lies outside this theorem.
- `FirstMoment.External.real_form` is reality of all level-one normalized eigenform coefficients. `chi_real` proves character reality using the order condition and the zero convention. The proof also derives the character bound from Mathlib.
- `External.lau` supplies the positive-sign analytic completion. See [Yuk-Kam Lau, *Mean square estimate for twisted automorphic L-functions on weight aspect*](https://hkumath.hku.hk/~yklau/p/26.pdf), PDF pp. 1–2, (1.1)–(1.3). Remove the value of the archimedean and conductor factor at the center. The resulting multiplier is (q/(2π))^z Γ(ℓ+z)/Γ(ℓ). For primitive quadratic χ, τ(χ)² = qχ(−1), giving the required parity. The input includes boundedness of the completed function on |Re z| ≤ 2, the usual vertical-strip growth consequence of standard continuation and growth estimates. No constant uniform in the form or character is required here. This analytic input includes the boundedness assertion whether or not that estimate is stated separately in the cited display.
- `External.petersson` is the formula at level one as a limit, with the Bessel integral in [Petersson](Petersson.md). `External.contour` is the residue theorem for a Gaussian-weighted vertical integral of a holomorphic function bounded across the strip. See [MellinBounds](MellinBounds.md). All four facts are explicit parameters.

## Deductions

[Functional](../../QuadraticTwists/Functional.lean) reflects the two vertical lines, then expands on Re z = 2. Norm summability at ℓ+2 times an integrable Gaussian envelope licenses exchanging the sum and integral. It accounts for index zero in Lean's Dirichlet series and renormalizes each positive coefficient. The symmetric expression and the complex integral have the same sum. This proves central reality, including the case of a zero. The proof uses a continued completion on the left line and only requires agreement with the pointwise product for Re z ≥ 0.

The Mellin estimates use integer shifts and the Gamma recurrence. [SmoothMellin](SmoothMellin.md) also proves the full estimates for logarithmic derivatives on the positive real axis. The Petersson module bounds the angular integral by one and by its small argument estimate and sums a telescoping bound for the moduli. The §2 first-moment proof in [TraceError](../../QuadraticTwists/TraceError.lean) then splits at K^(1+η/2) q. The cutoff inequality and the summable tail hold uniformly. `construction` fills every field of `FirstData`. No asymptotic for the first moment occurs among the inputs of the endpoint.

## Second moment boundary

[SecondStart](../../QuadraticTwists/SecondStart.lean) additionally takes the classical Hecke multiplication formula. It truncates both original indices below N. After writing m′ = um it retains um < N. The limit in (5.2) and the finite diagonal split are proved with that convention. The [square trace](SquareTrace.md) and [mixed trace](MixedTrace.md) now prove the separate limiting evaluations and the double Poisson step. [StationaryPhase](StationaryPhase.md) proves the oscillatory estimate of §6. See [Complement](Complement.md) for the independent Bessel transform calculation.

## Correction to the older interface

The initial snapshot used a pointwise Gamma product in the functional equation for all z. At z = −ℓ, Lean assigns a value to Γ(0), and multiplying this value by an L-value does not compute the removable singularity. In the active project `Instance.FE` asks for symmetry only in |Re z| < ℓ. `strip_of_completion` proves it from a genuine completion. The negative-sign implication uses only z = 0. The entire function in `Functional.Completion` handles the positive-sign integral. The derivative calculations use the product in a neighborhood of zero, where both Gamma arguments have positive real part.
