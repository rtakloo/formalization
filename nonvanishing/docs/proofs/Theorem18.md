# Theorem 18.1 for varying quadratic twists

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, [Theorem 18.1](../Claims.md#item-18-1), page 46. The combined [Lean theorem](../../QuadraticTwists/Theorem18.lean) uses the two comparisons in §17 and the short sums in §§16–18. The [inspection file](../../verification/Theorem18_2026-12-14_12-24-46_CST.lean) and [output](../../verification/theorem18.log) give its full hypotheses and the checks on zeros, endpoints, the direction of the second-moment correction and the constant for $\delta=0$.

For each fixed $0\le\delta<1/2$ and $M>0$, the implication holds along every sequence with $K\to\infty$, eventual positive sign and $q\le M K^\delta$ eventually. Each local test is a fixed continuous nonnegative function $G$ on a fixed finite prime cube. The conclusion uses its integral $m$ under the appropriate local law. For either normalized Petersson measure or counting probability and $l<u$ the interval assertion is

$$
\liminf_K \mathbb E[G\,\mathbf1_{\{L\ne0,\ l<G_L<u\}}]
\ge \frac{1-2\delta}{4+\delta}\,m\,(\Phi(u)-\Phi(l)).
$$

Here $G_L=(\log|L|+B/2)/\sqrt B$, $B=\log\log K$. The [upper tail and size argument](MovingSize.md) gives the other two conclusions. Uniformity in the twists is expressed sequentially. No effective rate is claimed.

## Moving moments

Write $a$ for the mollifier exponent, $0<a<(1-2\delta)/3$, $V$ for the sharp mollified statistic and $Z$ for the normalized short sum. The [balanced auxiliary row](../../QuadraticTwists/MovingWick.lean) has the same absolute coefficients as the row defining $Z$. This preserves both the Gaussian covariance calculation and the coefficient bounds needed for trace estimates.

1. [MovingBand](../../QuadraticTwists/MovingBand.lean) bounds the harmonic approximation error by the local factor times $\log Y$. [MovingLinear](../../QuadraticTwists/MovingLinear.lean) applies the moving-index first moment and the Hecke expansion. [MovingTest](../../QuadraticTwists/MovingTest.lean) extends the resulting mixed polynomial moments to continuous local tests using a uniform second-moment bound.
2. [MovingTrace](../../QuadraticTwists/MovingTrace.lean) takes $t=((1-2\delta)/3-a)/8$. After inserting the prime sums, the trace error has exponent $-1/3+2\delta/3+a+3t$. Regrouping costs $4t$, leaving $-t$. [MovingSquare](../../QuadraticTwists/MovingSquare.lean) identifies the remaining main term exactly.
3. [MovingRatio](../../QuadraticTwists/MovingRatio.lean) uses $\varphi(q)/q\le 2^{|P|}c$, where $c$ is the product over the excluded primes. Retaining this factor through the [logarithmic and constant terms](../../QuadraticTwists/MovingLoss.lean) controls the ratio to the moving normalizer. [MovingStability](../../QuadraticTwists/MovingStability.lean) compares each local index with its zero-degree value times the current Hecke return coefficient before taking limits.

## Handling an oscillating second moment

The second-moment main term $e_K$ need not converge. Its upper limit is at most $C=1+(1+\delta)/a$. [MovingDiagonal](../../QuadraticTwists/MovingDiagonal.lean) adds $p_K=\max(C-e_K,0)$, so $e_K+p_K\to C$. The corrected square $V^2+p_K$ dominates $V^2$. This avoids selecting a subsequence or imposing a limit on $\log q/\log K$.

[MovingTangent](../../QuadraticTwists/MovingTangent.lean) proves the mixed moments of $(1-rV)^2+r^2p_K$. Positivity permits the [interval limit](../../QuadraticTwists/MovingResidual.lean) from the standard moment criterion. Taking $r=-1,1,0$ and combining the limits gives [separate localized moments](../../QuadraticTwists/MovingLocalized.lean) for $V$ and $V^2+p_K$, with respective factors $1$ and $C$. The result for the uncorrected square is an upper bound.

## Passing to central values

[MovingWindow](../../QuadraticTwists/MovingWindow.lean) applies $2rV-r^2(V^2+p_K)\le1$ on the inner interval. Outside the two exceptional sets, $|V|\ge\xi$ forces nonvanishing and membership in the target interval. For $|V|<\xi$ the loss is at most $2r\xi$ times the full test mass. [MovingHarmonic](../../QuadraticTwists/MovingHarmonic.lean) chooses $r=1/C$, lets $\xi$ decrease to zero after the weight limit, then lets $a$ increase to $(1-2\delta)/3$. [MovingCounting](../../QuadraticTwists/MovingCounting.lean) transfers the comparison to counting probability and normalizes the harmonic law. Neither step divides by the limiting test mass.

The relative inputs include prime estimates, trace and Hecke formulas, Fourier analysis, Ramanujan bounds, positive weights, Eichler–Selberg and symmetric-square formulas, the Gaussian method of moments and the central-value sign consequence of Kohnen–Zagier used in §17. These are hypotheses of the Lean implication.
