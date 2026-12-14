# The combined detector and conditional projection

Source: Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, Lemma 14.1 (p. 35) and Lemma 16.2 (p. 42). See the [exact statements](../Claims.md#item-14-1), [inspection commands](../../verification/Conditional_2026-12-14_10-28-27_CST.lean) and [checked output](../../verification/conditional.log). The detector exponent throughout this calculation is $3333/10000$.

## Equation (14.4)

[Joint.cubic_normalized](../../QuadraticTwists/CombinedDetector.lean) proves the eventual bound $1000$ for the unnormalized harmonic third absolute moment of $T=2+U_1+U_2$, with any fixed continuous nonnegative local test of Sato–Tate mass one. This implies the asserted cube-root bound. It uses the prime estimates, Petersson inputs, Hecke relation, Ramanujan bound and positive harmonic weights. There is no assumed detector moment in this theorem.

Write $U_i=P_i+S_i$ for prime and semiprime terms. [The finite inequality](../../QuadraticTwists/DetectorCubic.lean) is

$$
|T|^3 \le 25(10+|P_1|^4+|P_2|^4+|S_1|^3+|S_2|^3).
$$

Apply the tangent inequality for the cube at the mean of the five absolute values, then use $x^3\le 1+x^4$ for each prime magnitude. The [fourth](../../QuadraticTwists/PrimePowers.lean) and [third](../../QuadraticTwists/SemiPowers.lean) moment estimates give $25(10+6(0.91)^2+2(2.04)^3)=798.6982<800$. Each component gets one hundredth of the additive error allowance. Thus the upper bound is 800 times the harmonic mass of a fixed nonnegative Hecke polynomial test, up to a vanishing additive error. Uniform approximation within 0.01 followed by addition of 0.01 gives a polynomial majorant. Harmonic vertical equidistribution bounds its mass eventually by $1.1+0.02\cdot 2$. Even allowing additive error 1 gives less than 1000.

## Inputs to the conditioning proof in Lemma 16.2

For each fixed rectangle of positive limiting weighted mass, [WindowLaw](../../QuadraticTwists/WindowLaw.lean) divides the restricted raw sums by their actual mass. A fallback law on zero rows has no effect by eventual positivity. Applied to [Lemma 16.1](AllIntervals.md), this gives means 1, second moments $1+1/\theta$ and mixed moment 1 in the limit. These five limits require no detector hypothesis.

[DetectorRows](../../QuadraticTwists/WindowProjection.lean) specifies the additional arithmetic estimates independently of the rectangle. For each pair of nonnegative integers $a,b$, insert $Z_1^a Z_2^b$ into the following harmonic sums with the local test. The required limit is the listed coefficient times the test mass times the two standard Gaussian moments.

| Insertion | Coefficient |
|---|---|
| Each $U_i$ | 0 |
| Each $U_i^2$ | $c$ |
| $U_1U_2$ | 0 |
| Each $V_i U_j$ | $c$ for equal indices, 0 otherwise |

Four more moment families concern eventual pointwise majorants of $|P_i|^4$ and $|S_i|^3$, with coefficients strictly below $1.26^4$ and $2.29^3$ respectively. The proof clips negative values on exceptional initial rows. These majorants are sufficient conditions. The [five pure detector families](DetectorFive.md) are proved. The [four correlations involving mollified values](CorrelationWindow.md) are also proved. [Intervals.window_of_components](../../QuadraticTwists/CorrelationWindow.lean) removes all nine families from the hypotheses. [Intervals.component_rows](JointCutoff.md) proves the four majorants at the chosen exponent. The unconditioned estimates alone do not give independence from the short sums.

The standard moment criterion applies to positive rows. For a signed product, adding both squares makes it nonnegative. For a signed linear term add one and its square. Subtract the auxiliary limits after passage to arbitrary intervals. [Intervals.conditional_window](../../QuadraticTwists/ConditionalWindow.lean) then proves the projection estimates, the cubic bound and, eventually, simultaneous nonvanishing on more than $10^{-16}$ of the weighted rectangle mass. This is a statement about the two short sums. Transfer to rectangles of central logarithms in Theorem 1.2 still requires separate estimates.
