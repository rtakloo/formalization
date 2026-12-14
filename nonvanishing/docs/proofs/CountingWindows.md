# Theorem 1.2 under counting probability

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, [Theorem 1.2](../Claims.md#item-1-2), §§11 and 17. See the [Lean checks](../../verification/CountingWindows_2026-12-14_11-41-00_CST.lean) and [elaborated hypotheses](../../verification/counting-windows.log).

[Intervals.theorem_1_2](../../QuadraticTwists/CountingWindows.lean) applies along every sequence of weights tending to infinity with a fixed pair of distinct admissible twists. For open real intervals $I,J$ and a nonnegative continuous test $G$ on the cube at any fixed finite set $P$ of primes, it gives

$$
\liminf_K\frac{1}{d_K}\sum_{f:L_1 L_2\ne 0,\ (G_1,G_2)\in I\times J}G(\mathbf t_f)
\ge \frac{\gamma(I)\gamma(J)}{10^{16}}\int G\,d\nu_P.
$$

Here $d_K$ is the full family size and $\nu_P$ has density [cubeDensity](../../QuadraticTwists/CubeLaw.lean) against product Sato–Tate. The verification examples check that the whole plane gives precisely simultaneous nonvanishing and that an empty side gives an empty event.

## Proof

Write $s$ for the event and $r=\gamma(I)\gamma(J)/10^{16}$. Compare the sum on $s$ with $r$ times the full sum, keeping the same test in both terms.

1. [WindowSurplus](../../QuadraticTwists/WindowSurplus.lean) adjoins both conductor supports and pulls the test back by projection. The [harmonic rectangle bound](CentralWindows.md) and the full harmonic limit use the same enlarged cube. Subtracting $r$ times the full sum cancels the limiting integral. Only the original coordinates occur in the evaluated test.
2. Fix $N$ and adjoin the primes up to $N$. The finite sum of Hecke basis functions at indices $n^2$, weighted by $1/n$ for $1\le n\le N$, is continuous. Its evaluation is exactly the transfer observable. Multiply the test by its positive part and apply step 1. Overlaps of prime sets require no independence assumption.
3. [natural_test](../../QuadraticTwists/LocalNatural.lean) bounds the errors for the event and the full family by the same uniform comparison times the original test bound. Send the weight to infinity for each fixed truncation, then send $N$ to infinity. [ordinary_vertical](../../QuadraticTwists/VerticalLaws.lean) restores the full-family limit on the original cube. Nonnegativity and the full-family bound justify the real liminf.
4. The companion result `window_laws` gives both measures and local interval boxes. If every local interval has nonempty interior, the lower bound within the box is $r$.

## Relative inputs

The [harmonic proof](CentralWindows.md) uses prime and trace estimates, Hecke and Ramanujan relations, Fourier and additive cancellation inputs, positive weights, the method of moments and the central-value nonnegativity consequence of Kohnen–Zagier for each twist. The counting argument derives the transfer estimates from the project's Eichler–Selberg and symmetric-square hypotheses via [from_formulas](../../QuadraticTwists/BothMeasures.lean). The conclusion concerns fixed twists. It gives no uniformity for moving conductors.
