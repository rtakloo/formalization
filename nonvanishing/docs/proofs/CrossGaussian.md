# Lemma 16.1 with the product of two distinct mollifiers

[CrossGaussian](../../QuadraticTwists/CrossGaussian.lean) proves the mixed polynomial and bounded open rectangle assertions in §16 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. The proof uses the signed rectangular sum of §12. See the [elaborated statements and axiom audit](../../verification/cross-gaussian.log).

## Scope

For a fixed admissible pair of distinct twists, a fixed finite prime set $P$ containing all primes dividing the conductors and $0<a<1/3$, the harmonic mean of $G V_1 V_2 R(Z_1,Z_2)$ tends to

$$
\langle G\rangle_P\int R\,d\gamma_2
$$

for every continuous real local test $G$ and fixed polynomial $R$. For nonnegative continuous $G$, the same formula holds with the indicator of any bounded open rectangle of positive side lengths, using the stated method of moments. The relative arithmetic inputs include the prime estimates, additive Davenport, trace and Fourier inputs, positivity of the harmonic weights and the Ramanujan bound. The signed unit comparison itself uses only the prime and Davenport inputs in addition to the family hypotheses and works for every fixed $a>0$.

## Local calculation

[CrossTensor](../../QuadraticTwists/CrossTensor.lean) puts both sharp mollifiers on the common support $S=\{p\le X\}\setminus P$, with $X=K^a$. At a prime $p$ write $x=\alpha_{D_1}(p)$ and $y=\alpha_{D_2}(p)$. A row $v$ initially has entries $(\alpha_{D_1}*\alpha_{D_2})(p^r)$, with Dirichlet convolution. A Hecke step sends $v(r)$ to $v(r+1)+\mathbf1_{r>0}v(r-1)$. Before the two coefficient transforms, the block is

$$
\begin{pmatrix}
v(0)&y v(1)\\
x v(1)&xy(v(2)+v(0))
\end{pmatrix}.
$$

The extra $v(0)$ comes from the common divisor $p$. For an untouched prime the transformed block is the signed block of §12. At a visited prime, [CrossCancel](../../QuadraticTwists/CrossCancel.lean) proves that its four entries sum to the local return coefficient divided by

$$
s_p=\frac{(1-1/p)^2}{1-xy}.
$$

Indeed, the two correction operators $(1+x^2)I-xT$ and $(1+y^2)I-yT$, where $T$ is the Hecke step, commute with $T$. Applied successively to the initial row, they give $(1-xy)\mathbf1_{r=0}$. This also handles repeated occurrences. The proof divides only by positive normalization factors.

## Uniform shifts and deletion

The visited set $T_0$ moves with the weight. A constant depending arbitrarily on this set would be insufficient. [CrossOmit](../../QuadraticTwists/CrossOmit.lean) proves that deleting one prime multiplies the error bound by at most 15000, uniformly for $p\ge2$. For errors at shifts $X/u,X/v$ the weight is $1+\log u+\log v$. Each difference operator with coefficient bounded by $1/p$ costs at most four, since $\log p\le p-1$. The existing two-variable inversion then bounds the deletion error. The main term is multiplied by $s_p$.

[CrossPlane](../../QuadraticTwists/CrossPlane.lean) and [CrossUniform](../../QuadraticTwists/CrossUniform.lean) first remove the visited primes and install the unchanged factors elsewhere. Restoring the visited blocks cancels the deletion factors exactly. For $|T_0|\le d$ and $p\le Y$ on $T_0$, the remaining error is bounded by the product of the local absolute entry sums times

$$
15000^d C(1+\log X)(1+2d\log Y),
$$

where $C$ depends on the fixed pair and $P$. This estimate retains the signs of the unvisited factors until the signed rectangular estimate has been applied.

## Summing and normalizing

[CrossRows](../../QuadraticTwists/CrossRows.lean), [CrossEstimate](../../QuadraticTwists/CrossEstimate.lean) and [CrossWalk](../../QuadraticTwists/CrossWalk.lean) bound the sum over all ordered walks of degree $d=i+j$. The first occurrence of a prime costs at most $768/p$ after weighting and each further visit costs at most three. The additional factor is bounded by

$$
\left[768\left(\sum_{p\le Y,\ p\notin P}\frac1p+d\right)\right]^d.
$$

[CrossScale](../../QuadraticTwists/CrossScale.lean) proves that the combined error divided by the square of the common normalizer tends to zero. Here $\log Y/\log K=\exp(-(\log\log K)^{1/4})$ dominates all fixed powers of $\log\log K$ in the error. The normalized main term is the finite return coefficient times a convergent scalar independent of the degrees. Comparing with degree zero needs only convergence of this scalar. The earlier mixed mean theorem supplies the final normalization.

The endpoint `Cross.mixed_unit` discharges the remaining premise of `Offset.comparisons_iff_mixed`. The [square estimates](SquareGaussian.md) provide the absolute moment bounds needed to extend to continuous tests and to use polarization for the signed product. [AllIntervals](AllIntervals.md) proves the general interval limit, including infinite endpoints. The later assertions about actual central logarithms are separate.
