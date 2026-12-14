# Theorem 1.1 for two fixed twists

[Joint.theorem_1_1](../../QuadraticTwists/SemiPowers.lean) proves the two conclusions of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Theorem 1.1, relative to the [external inputs](../External.md). See the [Lean statements and axiom checks](../../verification/fixed-pair.log).

## Scope

The sequence of pairs has weight tending to infinity. Its two characters are distinct, fixed along the sequence, and both signs are positive. The conclusion gives a lower limit of at least $10^{-16}$ for simultaneous nonvanishing and, for each fixed $\varepsilon>0$, the same bound for both central values having absolute value strictly above $(\log K)^{-1/2-\varepsilon}$. The lower limit applies to the minimum of the ordinary proportion and normalized harmonic probability.

The terminal theorem takes the prime estimates, square trace inputs, Fourier input, Ramanujan bound, positivity, Eichler–Selberg formula, symmetric-square norm and moment formulas, and additive Davenport cancellation as hypotheses. The arithmetic data include the populations and continued twists. The proof constructs the transfer estimates from those formulas and derives all detector estimates. The normalization of the external formulas remains a separate source check.

## Even moments

[PrimePowers.lean](../../QuadraticTwists/PrimePowers.lean) gives a recurrence proof of the upper bounds in §14. Multiplication by the eigenvalue at a prime $p$ moves an index $n$ to $pn$ and, when $p$ divides $n$, also to $n/p$. Write $W_j(n)$ for the weighted sum of walks from $n$ to 1 in $j$ steps, taking absolute values of the prime coefficients. For a marked prime the induction in PrimeMoment.insert_bound gives

$$
 W_{j+1}(pn)\le (j+1)|a_p| W_j(n).
$$

Commuting the mark past the first step leaves at most one extra contribution, when that step removes the marked prime. Thus the return coefficient in degree $2r$ has absolute value at most $(2r-1)!!(\sum_p a_p^2)^r$. This counts repeated primes as well. The constants for degrees 4, 6 and 12 are 3, 15 and 10395.

With primes bounded by $K^b$, degree $d$ and $bd<2$, all reached indices are at most $K^{bd}$. The support eventually avoids every fixed test index's prime divisors. For fixed $s$, take $\delta=(2-bd)/2$ and eventually $s\le K^\delta$. The Petersson error with exponent $2d+1$ absorbs the expansion cost $(2\sum_p|a_p|)^d\le K^{2d}$. PrimeMoment.tested obtains a discrepancy at most $2/K$ eventually. Finite linearity passes to fixed Hecke tests. For nonnegative tests the majorant can then be multiplied by the test mass, including zero mass.

The prime component has limiting variance $(1-10^{-4})/2+\log(3/2)<0.91$. Its fourth-moment coefficient is at most $3(0.91)^2<1.26^4$.

## Semiprime component

Put $t=\log p/\log X$ and use the five [windows](../../QuadraticTwists/DetectorWindow.lean) of §14. On a window $(l,u]$ or $[l,u]$ the weight $at+b$ has limiting variance

$$
 a^2(u^2-l^2)/2+2ab(u-l)+b^2\log(u/l).
$$

The following rational bounds are checked with strict slack. Each product row lists the factors in order, with the indicated moments and variance upper bounds. The last column bounds the cube root of the third absolute moment coefficient.

| Product | Affine factors | Orders | Variance bounds | Cost |
|---|---|---|---|---|
| $I_1,I_1$ | $t-1/2,1$ | 6, 6 | 0.0483, 0.6932 | 0.46 |
| $I_0,I_2$ | $t,1$ | 12, 4 | 0.125, 0.4055 | 0.65 |
| $I_3,I_4$ | $t-1/4,1$ | 6, 6 | 0.0121, 0.2877 | 0.15 |
| $I_3,I_4$ | $1,t-3/4$ | 6, 6 | 0.6932, 0.0056 | 0.16 |

Third.decompose uses the Hecke relation only for distinct primes in the original regions. The first product includes a diagonal that must be subtracted. The Ramanujan bound controls it by four times the weighted sum of $t-1/2$ against $\alpha_D(p)^2$, tending to $2-2\log 2<0.62$. The last rectangle uses the identity $t+u-1=(t-1/4)+(u-3/4)$. Evaluating the two shifted variances separately improves the numerical margin.

For nonnegative $x,y$ and $t>0$ the product estimates use $x^3y^3\le x^6/(2t)+ty^6/2$ and $x^3y^3\le x^{12}/(4t^3)+3ty^4/4$. Third.add_bound combines cube-root costs by a pointwise weighted convexity inequality. These operations preserve the arbitrarily small additive error for fixed nonnegative tests. The resulting coefficient is at most $(0.46+0.62+0.65+0.15+0.16)^3=2.04^3<2.29^3$.

## Assembly

For each fixed positive truncation take primes up to that truncation and all prime divisors of both conductors. The moment estimates hold for each twist and each such prime set. The starting weights may depend on the truncation. [Proposition 12.1](MixedLimit.md), [the pure detector moments](DetectorLimits.md), [the four correlations](UnitProfile.md) and the component bounds enter the same clipped law via [signed transfer](DetectorTransfer.md) and [positive upper approximation](DetectorHigh.md). The [joint deduction](../../QuadraticTwists/ProjectedPair.lean) and [normalization](../../QuadraticTwists/PairReduction.lean) finish the proof.

The argument uses $\theta=3333/10000$. Lemma 14.1 over its full range and the later varying-conductor statements are separate tasks.
