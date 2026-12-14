# Harmonic numbers at real cutoffs

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. Lean namespace `QuadraticTwists.MixedSeries`.

For $x\ge 1$ write $n=\lfloor x\rfloor$. The lemma `harmonic_floor` identifies the finite sum with Mathlib's rational harmonic number $H_n$ cast to the reals. Mathlib's `Mathlib.NumberTheory.Harmonic.EulerMascheroni` by David Loeffler provides lower and upper bounds for Euler's constant. Applying the lower bound at $n$ and the upper bound at $n+1$ gives

$$
H_n-\log(n+1)<\gamma<H_{n+1}-\log(n+1).
$$

Thus $H_n-\log x-\gamma$ lies between $-1/(n+1)$ and $\log((n+1)/x)$. The first is at least $-1/x$ and the second is at most $(n+1-x)/x\le 1/x$. The theorem `harmonic_euler` supplies `HarmonicBound` with constant one. The theorem `harmonic_exists` packages this as the required existence statement.
