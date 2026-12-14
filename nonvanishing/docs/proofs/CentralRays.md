# Comparison with central logarithms from below

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, §17, especially (17.2) and the harmonic lower bound for [Theorem 1.2](../Claims.md#item-1-2). See the [inspection commands](../../verification/CentralRays_2026-12-14_11-17-13_CST.lean) and [elaborated statements and axiom audit](../../verification/central-rays.log).

## What is proved

[LogTilt.loglo](../../QuadraticTwists/LogLower.lean) proves for either fixed admissible twist, each fixed mollifier exponent $0<a<1/3$ and all fixed $\xi,b>0$ that the unnormalized Petersson harmonic mass of
$$
\{|V|\ge b\}\cap\{L=0\ \text{or}\ G<Z-\xi\}
$$
tends to zero. Here $G=(\log |L|+B/2)/\sqrt B$ for $L\ne0$, $B=\log\log K$, and $Z$ is the short sum of §16 divided by $\sqrt B$. The definition uses the complex norm. The proof passes from the real part by $|\Re L|\le |L|$, with a separate zero case. No nonnegativity theorem for the central value is needed in this direction.

[Intervals.harmonic_rays](../../QuadraticTwists/CentralRays.lean) proves for fixed real $l,r$ and nonnegative continuous local test $g$ that
$$
\liminf_{K\to\infty}
\mathbb E_K[g\,\mathbf1_{\{L_1L_2\ne0,\ G_1>l,\ G_2>r\}}]
\ \ge\ 10^{-16}\langle g\rangle_P\,\gamma((l,\infty))\,\gamma((r,\infty)).
$$
The mean on the right is the product Sato–Tate integral. The finite prime set contains both conductor supports. This is the harmonic case for two upper rays, along any compatible sequence in the hypotheses.

## Estimates checked in Lean

1. [Degree and support](../../QuadraticTwists/LogTiltLength.lean). With $Y=K^{\exp(-B^{1/4})}$ and $j=2\lceil B^2\rceil$, the product $j\exp(-B^{1/4})$ tends to zero. Eventually $X^2Y^{2j}\le K$ and the reciprocal prime sum beyond $Y$ costs at most $B^{1/4}+O(1)$.
2. [Harmonic moments](../../QuadraticTwists/LogTiltMoment.lean). The product quadrature, Fourier estimate and Petersson comparison of §10 apply at this varying cutoff. For each fixed smooth taper the second moment of its polynomial times $F_j(S)$ is at most $C\exp(3B+2B^{1/4})$. The second moment of $S$ is $O(B)$.
3. [Normalization](../../QuadraticTwists/LogTiltControl.lean) and [smoothing](../../QuadraticTwists/LogTiltSmooth.lean). The local factor divided by twice the sharp normalizer is $O(1/\log K)$ for fixed data. After squaring, the tilted moment is eventually bounded by $\exp(B+\varepsilon\sqrt B)$ for every fixed positive $\varepsilon$. The mean-square approximation uses the existing taper cost. A taper is chosen for each tolerance before passing to the weight limit.
4. [Probability comparison](../../QuadraticTwists/Gaussian.lean). The lower-tail argument now requires only growth, the even degree condition, variance control and smoothing. The former API for the stronger upper-tail assumptions is preserved. The proof uses Markov's inequality away from the exceptional set $4S^2>j$.
5. [Passage to the limit](../../QuadraticTwists/LogTransfer.lean). Shrink both short-sum rays by $\xi$ and use the [joint cutoff bound](JointCutoff.md). The two bad events have vanishing weighted mass since the test is bounded on the compact cube. Pass to the lower limit in the weight, let the positive cutoff decrease to zero and finally send $\xi$ down to zero by dominated convergence.

The relative inputs include the project's trace formulas, Fourier input, prime estimates, positive weights and Ramanujan bound. The joint argument also uses additive Davenport cancellation and the standard moment criterion. For finite upper endpoints [the two-sided argument](CentralWindows.md) uses (17.1) with a separate sign input to control $G>Z+\xi$. [CountingWindows](CountingWindows.md) handles arbitrary test prime sets and counting measure.
