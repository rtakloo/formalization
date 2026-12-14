# Fourier inversion in the angular convention

Theorem `QuadraticTwists.Typical.inversion` discharges the `Inversion` hypothesis in `TaperFourier` using Mathlib's `SchwartzMap.fourierTransformCLM` and `Continuous.fourier_inversion` from `Mathlib.Analysis.Distribution.FourierSchwartz` and `Mathlib.Analysis.Fourier.Inversion`.

For a smooth compactly supported real function w, set f(x) = w(2πx) in ℂ. The compact support of each derivative yields boundedness after multiplication by any power of the norm. This realizes f as a Schwartz function and gives integrability of f and its Fourier transform g. Evaluating the Mathlib inverse transform at t/(2π) leaves exactly exp(iut) in the integrand, giving the convention used by the paper's §10. The change of scale is made before taking the transform.
