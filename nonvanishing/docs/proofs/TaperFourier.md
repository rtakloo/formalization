# Fourier transfer of the tapered moment

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, Lemma 10.1. Namespace `QuadraticTwists.Typical`.

Theorem `Fourier.expansion` expands each local binomial over the two divisor bits and then multiplies the rotations. The phase of the d term is u log d / log X, with no omitted 2π. For X > 1 the smooth taper already vanishes on terms with d > X. The identity `Squarefree.polynomial` turns this expansion after integration into the original polynomial in the variables l(p). Each term is integrable since the rotation has modulus one and the Fourier density g is integrable. Only finite sums are interchanged with the integral.

Theorem `transfer_for` applies to any smooth compactly supported real cutoff vanishing on [1,∞). The special case `transfer` uses the prescribed sequence of tapers. Both treat arbitrary finite probability weights and any nonnegative multiplier W. If the weighted mean square of the complex Euler product is at most M at every real frequency, the weighted mean square X₀ of the real tapered polynomial is bounded by (1 + ‖g‖₁²) M. The proof pairs the integral with the tapered polynomial and uses finite Cauchy–Schwarz at each frequency, yielding X₀ ≤ ‖g‖₁ √(X₀ M). The zero case is included. No independence or bounds on l are required for this step.
