# The four conditional correlations in Lemma 16.2

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, Lemma 16.2 (p. 42), applying (14.3) of Lemma 14.1 (p. 35). The [inspection file](../../verification/CorrelationWindow_2026-12-14_10-48-20_CST.lean) gives the [elaborated hypotheses and axiom reports](../../verification/correlation-window.log).

[Intervals.four_rows](../../QuadraticTwists/CorrelationWindow.lean) proves for each pair of fixed orders $a,b\ge 0$ and each continuous real local test $G$ that

$$
\mathbb E_K[G V_i U_j Z_1^a Z_2^b] \longrightarrow
\mathbf 1_{i=j} c\,\langle G\rangle_P\,\mathbb E[N_1^a]\mathbb E[N_2^b].
$$

Here $N_1,N_2$ are standard normals, $Z_1,Z_2$ are the two short sums, and $X=K^{3333/10000}$. The finite prime set contains the conductor supports of the fixed admissible pair. For nonnegative $G$ and a fixed interval rectangle of positive limiting weighted mass, Intervals.four_window proves eventual positivity of the denominator and the four normalized limits $c,0,0,c$. Both results are relative to the external inputs displayed in the inspection file. The raw polynomial result does not require a probability limit theorem.

## Proof

1. Fix a local basis index $s$. Write $n$ for the short index in the Hecke recursion, and $m$ for an active prime or semiprime detector index. At $n=1$ retain the **exact** local average of $V_i U_j$ at the current weight. Its convergence follows from [the unconditioned calculation](UnitProfile.md). This avoids multiplying an unspecified error by a growing power of the short prime mass.
2. For $n>1$, [one_short_mark](../../QuadraticTwists/MarkedDetector.lean) preserves one short prime dividing $n$ while removing all other marks. If a cutoff $x$ drops below that prime $p$, the sum at $x/p$ vanishes and the sum at $x$ is bounded by the harmonic sum at $Y$. Otherwise the difference costs at most $c_B\log Y+2E$, using the harmonic estimate with slope $c_B$ and error $E$. There are at most $a+b+2$ marks, even if $n$ has repeated prime factors. The [shifted coefficient bound](../../QuadraticTwists/DetectorPrincipal.lean) after normalization is $O_{a,b}(\mathrm{rate}(K)/\sqrt{nm})$ for fixed arithmetic data, where $\mathrm{rate}(K)=\exp(-(\log\log K)^{1/4})$.
3. [moving_large](../../QuadraticTwists/DetectorRadius.lean) separates the mollifier exponent from the larger exponent used to bound the trace indices. Eventually $n\le K^{1/100000}$, while every prime dividing $m$ is at least $X^{1/100}$. Hence the indices are coprime. Also $nm\le K^{2\cdot0.33331}$ and $3\cdot0.33331<1$. This gives a uniform $O(K^{-2})$ error without changing the mollifier. [mixed_base](../../QuadraticTwists/DetectorShift.lean) absorbs this error and [sums over the detector](../../QuadraticTwists/DetectorSum.lean) using $|b(m)|\le 1/\sqrt m$ for the full coefficient and $\sum_m 1/m\le 90300$ on the active support.
4. [shifted_test](../../QuadraticTwists/CorrelationWick.lean) propagates the resulting error through the short powers. The reciprocal prime loss at every fixed order is absorbed by the rate above. For continuous approximation, Cauchy–Schwarz uses the squared mollifier estimate at orders $2a,2b$ and the unconditioned detector second moment. The [signed interval argument](Conditional.md) then uses the two square measures and divides by the limiting rectangle mass.

## Remaining work

Intervals.window_of_components combines these four limits with [the five pure detector limits](DetectorFive.md). Only the four higher-moment majorants remain as additional arithmetic inputs in this deduction of simultaneous nonvanishing on short-sum rectangles. They are sufficient conditions for the cubic estimate. The full transfer to central logarithms in Theorem 1.2 is separate.
