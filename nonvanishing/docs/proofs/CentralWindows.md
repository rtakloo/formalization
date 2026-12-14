# Central logarithms in open rectangles

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, §17, equations (17.1) and (17.2). See the [Lean statements and zero test](../../verification/CentralWindows_2026-12-14_11-30-37_CST.lean) and [inspection output](../../verification/central-windows.log).

For a fixed admissible pair, let $P$ be a fixed finite set of primes containing both conductor supports and let $g$ be continuous and nonnegative on the local cube. For any open intervals $I,J$ in the real line, [harmonic_windows](../../QuadraticTwists/CentralWindows.lean) gives

$$
\liminf_K \sum_{f:L_1L_2\ne0,\ G_1\in I,\ G_2\in J}
\omega_f g(\mathbf t_f)
\ge 10^{-16}\langle g\rangle_{P}\,\gamma(I)\gamma(J).
$$

The weights are Petersson harmonic weights, the local integral is product Sato–Tate and $\gamma$ is standard Gaussian measure. Both central values must be nonzero even when the intervals are unbounded. [Theorem 1.2](../Claims.md#item-1-2) still requires counting measure and the corresponding local law for an arbitrary test prime set.

## Upper comparison

For each fixed $\xi>0$, [loghi](../../QuadraticTwists/LogUpper.lean) proves that the harmonic mass of $L\ne0, G>Z+\xi$ tends to zero. Here $G=(\log|L|+B/2)/\sqrt B$, $B=\log\log K$ and $Z$ is the normalized short sum. In addition to the [earlier inputs](CentralRays.md), the two-sided result takes CentralNonnegative for each twist. This is eventual nonnegativity of every real central value in the family, the consequence of Kohnen–Zagier cited in §17. It is a hypothesis. The proof uses reality from the first-moment framework to identify the complex norm.

1. For $a=\chi_D(p)/\sqrt p$, [FirstLaw](../../QuadraticTwists/FirstLaw.lean) proves that the positive local weight has Hecke moments $a^k$. [FirstLocal](../../QuadraticTwists/FirstLocal.lean) bounds the weighted exponential at either sign $h=\pm1$ by $\exp((h+1/2)/p+O(p^{-3/2}))$. [FirstCube](../../QuadraticTwists/FirstCube.lean) multiplies these bounds, retaining the second exponential with its factor $e^{-2j}$.
2. [FirstWalk](../../QuadraticTwists/FirstWalk.lean) bounds the error after $d$ polynomial steps by $Y^{3d}$ times the uniform basis error up to index $rY^d$. [FirstCompare](../../QuadraticTwists/FirstCompare.lean) and [FirstEstimate](../../QuadraticTwists/FirstEstimate.lean) verify the range for the growing degree and bound the total error by $1/K$ against twice the model integral.
3. The prime reciprocal sum is between $B-B^{1/4}-C$ and $B+C$. Thus the negative exponential has the required decay, and the degree penalty absorbs the positive exponential. The existing upper-tail criterion gives (17.1).

## Transfer to intervals

Apply the joint cutoff theorem on the sets where both $x-\xi$ and $x+\xi$ belong to the target interval. Outside the upper and [lower](CentralRays.md) exceptional sets, the cutoff forces nonvanishing and the central logarithm lies between these two points. The bounded test preserves negligible errors. First send the cutoff to zero, then send $\xi$ down to zero. [LogWindow](../../QuadraticTwists/LogWindow.lean) proves convergence of Gaussian masses by dominated convergence, including empty intervals and infinite endpoints.
