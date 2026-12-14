# Partial summation on logarithmic prime windows

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14, the partial summation following the formula for c. Lean namespace `QuadraticTwists.Arithmetic.Joint`.

For X>1 and a<b≤2, `scaled_integrable` writes [the rescaled prefix](WindowScale.md) on [a,b] as a finite sum of signed multiples of monotone step functions. Write this prefix as A(t). If f has derivative g at every point of [a,b] and g is continuous there, `window_parts` proves

    ∑_{a<t(p)≤b} wt(D,E,p) t(p) f(t(p)) = f(b) A(b) − f(a) A(a) − ∫ₐᵇ g(t) A(t) dt.

`jump_parts` first proves this identity for a single jump at u. For u≤a the boundary terms cancel the integral by the fundamental theorem of calculus. For a<u≤b the integral below u vanishes because a singleton has Lebesgue measure zero, and the integral above u contributes the increment f(b)−f(u) times the jump size. For u>b every term vanishes. This accounts for both endpoints before any limiting process. Mathlib's finite-sum integral rule then gives the formula, including signed weights.
