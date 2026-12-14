# Lemma 16.1 with a square and signed linear windows

For Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §16, [SquareGaussian](../../QuadraticTwists/SquareGaussian.lean) proves the square case of the polynomial limit and the bounded open rectangle cases with $V_i^2$ and $V_i$. The [Lean statements and axiom audit](../../verification/square-gaussian.log) specify all assumptions.

## Scope

Take fixed distinct twists for the two short sums, a fixed admissible mollifier twist, $0<a<1/3$, $X=K^a$ and a fixed finite prime set $P$ containing all conductor primes. For continuous real local $G$ and any fixed real polynomial $R$, the harmonic limit for $G V_i^2 R(Z_1,Z_2)$ is

$$
(1+1/a)\langle G\rangle_P\int R\,d\gamma_2.
$$

For a nonnegative continuous $G$ and a bounded open rectangle of positive side lengths the square limit has the same factor times the Gaussian rectangle mass. The signed linear limit has factor $\langle G\rangle_P$ times that mass. These use the project's prime estimates, additive Davenport, trace and Fourier inputs, positive weights and Ramanujan bounds. The rectangle deductions also use the stated method of moments. The square stability calculation itself only needs $a>0$ and the arithmetic inputs. The upper restriction comes from the trace error.

## The logarithmic term

The [constant part](QuadraticWick.md) is already controlled. Put $f(n)=4c_q\alpha_D(n)\tau(n)$ and use the positive convention $f(n)\log(n)/2$, which is subtracted from $C_qf(n)$. Write $L_{ij}$ for the normalized scalar with this logarithmic trace and $r_{ij}$ for the mixed Hecke return coefficient of the short sums.

[LogRows](../../QuadraticTwists/LogRows.lean) expands the index logarithm on the prime-power coordinates. At one place $p$ the row $g_p(r)=(r+1)\alpha_D(p)^r$ is replaced by $r g_p(r)/2$, with exterior weight $\log p$. The decomposition survives each Hecke step, including division by a previously visited prime. The argument only requires equality on the multiplicative support of the divisor cube.

For a fixed walk of degree $d=i+j$ let $T$ be its visited primes and $W$ the product of its local bounds. Write $H=H_A$, $\Delta=H-H(X/Y^d)$ and assume $Y\ge1$, $Y^d\le X$.

* For a visited prime the derivative row costs at most four times the ordinary local bound. Together with the return model the discrepancy costs at most $6WH$ per prime before weighting. There are at most $d$ such primes, each with $\log p\le\log Y$.
* At an unvisited prime the transformed logarithmic block has off-diagonal entries $-1/(p-1)$, lower diagonal entry $-1/(p-1)^2$ and zero upper diagonal entry. Clearing the visited bits makes the actual and return tensors agree after summation. [LogBand](../../QuadraticTwists/LogBand.lean) bounds the error in restoring the two cutoffs by the band mass with an extra weight $2/p+2\mathbf1_{p\mid m}$. Summing with $\log p$ costs at most $4\log X+2M$ per divisor, since $\sum_{p\mid m}\log p\le\log X$ and $M$ bounds the prime Mertens error. [LogMass](../../QuadraticTwists/LogMass.lean) implements both cases.

[LogWalk](../../QuadraticTwists/LogWalk.lean) and [LogScale](../../QuadraticTwists/LogScale.lean) sum over ordered walks. For the short prime set $S$ and $B=\log\log K\ge1$, the resulting bound is

$$
|L_{ij}-r_{ij}L_{00}|\le
\left[768\left(\sum_{p\in S}1/p+d\right)\right]^d
\frac{6dH\log Y+4(4\log X+2M)\Delta}{H^2}.
$$

It tends to zero for fixed degree by the uniform harmonic estimate and $\log Y/\log K=\exp(-B^{1/4})$. [LogLimit](../../QuadraticTwists/LogLimit.lean) evaluates $L_{00}\to-c_q/\prod_{p\in P}(1-1/p)$. The sign comes from the transformed logarithmic block. Combining this with the Gaussian return limit proves LogComparison, hence square stability by the earlier equivalence.

## Remaining scope

The theorem `comparisons_iff_mixed` reduces the three arithmetic comparisons to `WalkTrace.mixedUnit` alone under the fixed-pair hypotheses. [CrossGaussian](CrossGaussian.md) proves that last arithmetic comparison. [AllIntervals](AllIntervals.md) treats general intervals, including infinite endpoints. No comparison with actual central logarithms follows from this step alone.
