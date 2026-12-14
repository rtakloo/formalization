# Moving Hecke indices and equation (14.3)

[MovingCorrelations.lean](../../QuadraticTwists/MovingCorrelations.lean) treats §14 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. See the [elaborated hypotheses](../../verification/moving.log).

## Uniform first moment

Fix a finite set of primes $P$ and a positive $P$-supported index $s$. For $X=K^a$, $a>0$, $\delta+3a<1$, $q\le M K^\delta$, and positive sign, Sieve.moving_uniform replaces the harmonic mean of $\lambda_f(s)V\lambda_f(n)$ by the finite coefficient

$$
 C_s(n)=\frac{1}{2H}\sum_m w_X(m)\alpha_D(m)
 \sum_{b\mid(m,n)} T_{D,P}\bigl(s(m/b)(n/b)\bigr).
$$

Here the outer sum uses the box indices and sharp weights, $H$ is the box normalizer and $T$ is testedMain. The error is at most $C K^{-A}$ for any fixed $A>0$, uniformly for positive $n\le X^2$ coprime to $s$. The threshold and constant may depend on $P,s,M,a,\delta,A$. The Hecke relation gives the inner sum. Its trace indices are at most $sX^3$. The proof absorbs the crude insertion cost $X^5$ by requesting exponent $A+5a$ in the tested trace estimate.

## From the trace to the detector

For $s\ne1$ a prime of $P$ divides every argument of $T$, so Joint.coefficient_zero gives exact zero. At $\theta=3333/10000$, for a fixed twist of positive sign along the sequence, Joint.trace_profile bounds the remaining error uniformly by $o(1)/\sqrt n$ on the active indices. These eventually avoid the fixed primes. The reciprocal mass of those indices is eventually at most $300+300^2$ by the prime band estimate. Thus the sum of squared errors tends to zero. Joint.compare_square applies Cauchy–Schwarz to the detector, and Joint.nonconstant_correlation proves the zero limit for every fixed detector twist.

For $s=1$ [Joint.finite_profile](UnitProfile.md) now proves the following estimate. For every $\epsilon>0$, eventually for every active prime or semiprime label $u$ of index $n$,

$$
 |C_1(n)-\mathrm{factorAt}(X,D,u)|\le\epsilon/\sqrt n.
$$

This is Joint.FiniteProfile. It involves no family averages. A proof must control the truncated divisor sums uniformly, including primes above $X$ and the boundary of the box. [Detection.lean](../../QuadraticTwists/Detection.lean) supplies the finite coefficient transform. Alternatively Joint.correlations_of_energy needs only convergence of the summed squared discrepancy for the means.

Joint.pair_of_finite_profiles gives both conclusions of Theorem 1.1 under one such profile per twist for each fixed positive truncation and the [component moment bounds](PairReduction.md), with the existing external inputs. The four correlations follow from the two profiles and the proved detector products. [Theorem 1.1](PairReduction.md) now includes both profiles and both component bounds.
