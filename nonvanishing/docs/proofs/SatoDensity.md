# Sato–Tate density in the eigenvalue coordinate

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, the local law preceding the joint theorem in §1 and the angular substitution in §11.

`Arithmetic.Transfer.satoTate_semicircle` identifies the [angular construction](SatoTate.md) on every continuous real test g on ℝ. The resulting integral on [−2,2] has weight √(4−x²)/(2π). Mathlib's `intervalIntegral.integral_comp_mul_deriv` applies to x = 2 cos t on [0,π]. The derivative −2 sin t reverses the endpoints and √(4−4 cos² t) = 2 sin t since sin t is nonnegative on this interval. Neither endpoint requires division by the derivative.
