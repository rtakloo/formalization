# Conditional higher moments and the joint cutoff bound

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, §16, [Lemma 16.2](../Claims.md#item-16-2) and the display labelled AGjoint after it. See the [inspection file](../../verification/JointCutoff_2026-12-14_11-01-50_CST.lean) and [elaborated statements, numerical checks and axiom audit](../../verification/joint-cutoff.log).

## Scope

[Intervals.lemma_16_2_fixed](../../QuadraticTwists/ConditionalProjection.lean) proves the conditional projection conclusions at $\theta=3333/10000$. This is the exponent used in the intersection argument. The manuscript returns to that exponent after the lemma, so the register records partial coverage of the full lemma. The earlier [nine moment limits](CorrelationWindow.md) and all four component bounds are now deductions at this length.

For a fixed admissible pair, a finite set $P$ containing the conductor primes and a nonnegative continuous local test $G$, let $m$ be the product Sato–Tate integral of $G$. For intervals $I,J$, put $z=m\gamma(I)\gamma(J)$, using standard normal masses. If $z>0$, the actual restricted mass is eventually positive. Under the probability law obtained by dividing by this mass the two prime fourth moments are eventually at most $1.26^4$, the two semiprime third absolute moments at most $2.29^3$, and the third absolute moment of the combined polynomial at most $10^3$. Eventually more than $10^{-16}$ of the weighted rectangle mass has both central values nonzero.

[Intervals.joint_cutoff](../../QuadraticTwists/JointCutoff.lean) also proves existence of the outer limit and the inequality

$$
\lim_{a\downarrow0}\liminf_{K\to\infty}
\mathbb E_K[G\,\mathbf1_{(Z_1,Z_2)\in I\times J}
\mathbf1_{\min(|V_1|,|V_2|)\ge a}]\ \ge\ z/10^{16}.
$$

This holds along every sequence in the hypotheses, including when $z=0$. The two $Z_i$ are the short sums. [The lower comparison](CentralRays.md) gives the harmonic conclusion for a product of upper rays. [Both comparisons](CentralWindows.md) give all open rectangles under the additional sign input. [CountingWindows](CountingWindows.md) completes the measure transfer for Theorem 1.2.

## Proof details

1. [EvenTrace](../../QuadraticTwists/EvenTrace.lean) uses the Hecke recursion for a linear sum $L$. At even degree $d$, let $w_k$ be the return coefficient of the walk and $C$ a fixed upper bound for $|w_k|$. Use the majorant $L^d+C-w_k$. It dominates the even power eventually and has main term $C$ at index one. This avoids needing convergence of $w_k$. The proof tracks the error of the added constant as well as the error from the walk.
2. The largest exponent from the prime windows is $1.9998$, attained at orders 4, 6 and 12 with upper endpoints $3/2,1,1/2$ respectively in logarithmic coordinates. The extra Hecke index is below $K^{1/10000}$, giving total exponent at most $1.9999$. Every active prime exceeds the extra index. [DetectorWalk](../../QuadraticTwists/DetectorWalk.lean) propagates this estimate through arbitrary fixed short powers by bounding their index and the fixed local index each by $K^{1/100000}$ eventually.
3. [EvenWick](../../QuadraticTwists/EvenWick.lean) extends from local Hecke tests to continuous tests. For an eventually nonnegative majorant $f$ and short monomial $M$, the inequality $f|M|\le f(1+M^2)$ supplies the absolute bound from the zeroth and doubled orders. No further power of $f$ enters. Positive linear combinations preserve the required moment limits.
4. [PrimeMajorant](../../QuadraticTwists/PrimeMajorant.lean) bounds the fourth-moment coefficient by $3(0.91)^2<1.26^4$ using the return bound. [SemiMajorant](../../QuadraticTwists/SemiMajorant.lean) applies the [semiprime decomposition](../../QuadraticTwists/SemiPowers.lean) to the same positive majorants. The four product bounds and diagonal correction give $0.46+0.65+0.15+0.16+0.62=2.04<2.29$ in third norm. Strict inequalities allow passage to eventual bounds under the conditional law.
5. The intersection proof gives a fixed positive threshold on both absolute mollified values. Multiplying by the actual mass gives the lower bound for the inner limit inferior at that threshold. Monotonicity gives the right limit at zero. Nonnegative raw masses bounded above by the rectangle mass handle $z=0$ without normalization.

The combined proof uses the same explicit relative inputs as [Lemma 16.1](AllIntervals.md), including Petersson and other trace formulas, the Fourier input, prime estimates, additive Davenport cancellation, positivity, Ramanujan and the standard moment criterion. The component and projection estimates are proved within the project.
