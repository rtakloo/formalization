# Lemma 16.1 for arbitrary intervals

[Intervals.lemma_16_1](../../QuadraticTwists/AllIntervals.lean) is the combined relative proof of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Lemma 16.1, page 40, TeX lines 2895–2912. See the [statement and axiom audit](../../verification/all-intervals.log) and [inspection and endpoint tests](../../verification/Intervals_2026-12-14_10-19-21_CST.lean).

## What the theorem says

Fix distinct admissible twists, a finite prime set $P$ containing all conductor primes, a nonnegative continuous local test $G$ on the cube and $0<a<1/3$. Take a sequence of compatible weights tending to infinity. The manuscript's nonnegative polynomials on the cube are included. Let $m$ be the integral of $G$ against product Sato–Tate measure. The Lean row $\rho$ includes both the harmonic weight and the local test. For each of the six insertions the theorem gives

$$
\mathbb E_K[G F R(Z_1,Z_2)]\longrightarrow
m v(F)\int R\,d\gamma_2,\qquad
\mathbb E_K[G F\mathbf 1_{I\times J}(Z_1,Z_2)]\longrightarrow
m v(F)\gamma(I)\gamma(J).
$$

Here $v(F)=1+1/a$ for the two squares and $1$ otherwise. The first limit uses a finite coefficient table for a real polynomial and the standard normal moments from the Wick recursion. The second uses arbitrary fixed order-connected subsets of the real line. This formulation includes every endpoint convention, half-lines, the full line, empty sets and singletons. Each of the following projections of `SixLimits` provides both `.polynomial` and `.intervals`.

| Projection | Insertion | Arithmetic proof |
|---|---|---|
| plain | $1$ | [Short sums](ShortGaussian.md) |
| first, second | $V_1,V_2$ | [Linear](LinearGaussian.md) |
| firstSquare, secondSquare | $V_1^2,V_2^2$ | [Square](SquareGaussian.md) |
| mixed | $V_1V_2$ | [Mixed](CrossGaussian.md) |

## From bounded windows to all intervals

[NormalInterval](../../QuadraticTwists/NormalInterval.lean) defines $\gamma(I)$ by integrating $e^{-x^2/2}$ over the set and dividing by $\sqrt{2\pi}$. Mathlib's Gaussian integral gives total mass one. The interval integral identity gives the difference of the manuscript CDF values for finite open intervals. A nonempty bounded interval contains the open interval between its infimum and supremum and lies in the corresponding closed interval. Those two sets agree almost everywhere for Lebesgue measure. For a singleton the open interval is empty and the Gaussian mass is zero.

[IntervalTransfer](../../QuadraticTwists/IntervalTransfer.lean) first takes a nonnegative row. The inner open rectangle gives the lower bound. Enlarging both outer intervals by a positive amount and then letting it decrease to zero gives the upper bound by continuity of the CDF. This does not assert that any finite row gives the boundary zero mass.

For an unbounded rectangle, intersect each side with $(-r,r)$. The omitted mass is at most the total row mass minus the mass in $(-r,r)^2$. The total converges by the constant polynomial. Apply the bounded limits at fixed $r$ and then let $r$ tend to infinity. Dominated convergence gives the necessary limits of the Gaussian integrals.

[IntervalMoments](../../QuadraticTwists/IntervalMoments.lean) assembles the polynomial and bounded-window results. For a signed linear insertion $V$, add $1+V^2$ to get a nonnegative insertion. For $V_1V_2$, add $V_1^2+V_2^2$. In each case apply the positive result to the sum and to the added row, then subtract the two limits. This works even when $m=0$.

## Relative inputs and limits of scope

The combined theorem explicitly assumes the project's prime estimates, square-trace inputs, Fourier input, additive Davenport estimate, positivity of the harmonic weights, Ramanujan bounds and the method of moments. The probability premise still concerns only bounded open rectangles for probability laws. The extension to arbitrary intervals is proved in Lean. The theorem is pointwise for each fixed interval pair and does not give a uniform convergence rate. Lemma 16.2 concerns conditional projection estimates. Theorem 1.2 additionally involves the actual central logarithms.
