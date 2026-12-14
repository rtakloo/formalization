# Varying twists and the size bound in §18

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, [Theorem 18.1](../Claims.md#item-18-1), page 46. See the [Lean checks](../../verification/MovingSize_2026-12-14_11-51-22_CST.lean) and [statements and axiom report](../../verification/moving-size.log).

## Scope

For any sequence of instances with $K\to\infty$, eventual positive sign and $q\le M K^\delta$ eventually, where $M>0$ and $0\le\delta<1/2$ are fixed, let $B=\log\log K$. The twists may vary at every step. For any real sequence $h\to\infty$, [sharper_size](../../QuadraticTwists/SharpSizeLaw.lean) and its liminf formulation prove

$$
\liminf_K\mathbb E\!\left[G(\mathbf t_f)
\mathbf 1_{\{|L_f|\ge (\log K)^{-1/2}\exp(-h\sqrt B)\}}\right]
\ge \frac{1-2\delta}{4+\delta}\,\nu_P(G).
$$

Both normalized Petersson weights and counting probability are covered, each with its own local law. Here $P$ is an arbitrary fixed finite set of primes and $G$ is fixed, continuous and nonnegative. The argument is sequential, with no effective rate. The projections of the two LocalResult statements also cover local interval boxes and the relative lower bound inside boxes with nonempty interior in every coordinate.

## Conductor and comparison estimates

* [MovingExclusions](../../QuadraticTwists/MovingExclusions.lean) applies the earlier Mertens product estimate with logarithmic budget $O(\log K)$. Eventually the product of $1-1/p$ over excluded primes is at least $\exp(-B^{1/4})$. Comparing each factor with $\exp(-1/p)$ gives a reciprocal sum at most $B^{1/4}$.
* [MovingUpper](../../QuadraticTwists/MovingUpper.lean) uses $q\le K^{1/2}$ eventually. The Hecke index is at most $K^{1/4}$, so the [first moment](../../QuadraticTwists/FirstEstimate.lean) applies with margin $1/4$. The accumulated error is at most $1/K$. The reciprocal sum on the short support lies between $B-2B^{1/4}-C$ and $B+C$.
* [MovingLower](../../QuadraticTwists/MovingLower.lean) allows $0<a<(1-2\delta)/3$. The moving normalizer costs at most an extra $\exp(B^{1/4})$ before squaring. The resulting $4B^{1/4}$ in the exponent is absorbed by $\varepsilon\sqrt B$ for every fixed positive $\varepsilon$.
* Write $Z=S/\sqrt B$ for the short sum with the current twist and conductor exclusions, $G_L=(\log|L|+B/2)/\sqrt B$ for nonzero values, and $V$ for the mollified statistic. For fixed $b,\xi>0$, [moving_comparison](../../QuadraticTwists/MovingComparison.lean) gives negligible mass to the union of $L\ne0,\ G_L>Z+\xi$ and $|V|\ge b,\ (L=0\text{ or }G_L<Z-\xi)$. This holds against any uniformly bounded sequence of tests under both laws. Only the upper comparison needs central-value nonnegativity.

## A direct proof of the size bound

[MovingSize](../../QuadraticTwists/MovingSize.lean) avoids a Gaussian distribution hypothesis. For each fixed smoothing index take the ceiling $T=\exp(B/2+h\sqrt B/2)$. Its product with the target threshold tends to zero. The harmonic second moment of $S$ is $O(B)$, so $S<-h\sqrt B/4$ costs $O(h^{-2})$. Outside this set and the negligible polynomial approximation exception, the polynomial is at least $\exp(S-1)$. A smooth mollifier larger than $T$ in absolute value then has tilted square at least $\exp(B+\sqrt B-2)$ once $h\ge2$. Markov's inequality and the tilted second moment give vanishing probability.

The resulting smoothing estimate feeds the [local test argument](../../QuadraticTwists/LocalDensity.lean) at the new threshold. The full harmonic mass tends to one. Normalizing it preserves the lower bound. The ordinary count uses the existing truncated square-index comparison. Relative inputs include prime estimates, trace and Hecke formulas, Fourier estimates, Ramanujan, weight positivity, Eichler–Selberg and the symmetric-square input. The size argument needs neither central-value positivity nor a Gaussian moment criterion.

## Gaussian upper tail

[TailLaw](../../QuadraticTwists/TailLaw.lean) proves the upper bound in Theorem 18.1 for both normalized measures, the same conductor range and all fixed continuous nonnegative local tests. The event explicitly requires a nonzero central value. The threshold comparison is inclusive.

For the [short sum](../../QuadraticTwists/MovingGaussian.lean), the proof uses the bivariate moment criterion already used in §16. [MovingWick](../../QuadraticTwists/MovingWick.lean) supplies an auxiliary row by signing the current coefficients. Each new sign opposes the running covariance. Consequently the final absolute covariance is at most the largest squared coefficient, bounded by $1/B$. The two variances are equal and tend to one by the reciprocal estimates. The same length, cost and local coprimality bounds apply to both rows. After the joint Gaussian limit, take the auxiliary interval to be the whole real line. This auxiliary row construction uses no second discriminant or character cancellation premise.

[MovingTail](../../QuadraticTwists/MovingTail.lean) counts zeros together with values strictly below the threshold $l$. For every $\xi>0$, this set contains $Z\le l-2\xi$ outside the upper comparison exception. Its harmonic mass against the test is thus at least $\Phi(l)$ times the limiting full mass after taking $\xi$ down to zero. The exact finite sum for the transfer observable gives the same comparison against counting measure on the original cube. Taking complements proves the upper bound $\nu_P(G)(1-\Phi(l))$. This step uses the sign input and standard method of moments in addition to the relevant trace and transfer hypotheses.

## Still open

The Gaussian lower bound on bounded intervals needs the varying-twist short-sum law with mollified first and second moment insertions. The unweighted short-sum law alone provides no control of how the mollified moments are distributed across an interval.
