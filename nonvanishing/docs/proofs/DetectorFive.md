# The conditional detector means and Gram matrix

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, Lemma 16.2, p. 42, applying (14.1) and (14.2) from p. 35. The [inspection file](../../verification/DetectorFive_2026-12-14_10-38-26_CST.lean) prints the [elaborated hypotheses and axiom audit](../../verification/detector-five.log).

## Results

[Intervals.pure_rows](../../QuadraticTwists/DetectorFive.lean) handles every pair of fixed natural exponents $a,b$, including zero. For $F=U_1,U_2,U_1^2,U_2^2,U_1U_2$ the corresponding coefficients $v$ are $0,0,c,c,0$. With a continuous real local test $G$ of product Sato–Tate integral $m$,

$$
\mathbb E_K[G F Z_1^a Z_2^b]\longrightarrow m v\, \mathbb E[N_1^a]\mathbb E[N_2^b]
$$

for independent standard normals. Here $Z_i$ are the short prime sums, the discriminants are fixed and distinct, the local prime set contains both conductor supports, and the detector exponent is $3333/10000$. This result uses the prime estimates, Petersson inputs, Hecke relation, additive Davenport estimate, positive weights and Ramanujan bound. There is no rectangle or moment criterion among the hypotheses of this polynomial result.

[Intervals.pure_window](../../QuadraticTwists/PureWindow.lean) additionally uses the standard method of moments for positive probability measures. For nonnegative $G$ and any fixed interval rectangle of positive limiting weighted mass it proves eventual positivity of the actual denominator and limits $0,0,c,c,0$ after division. The limiting covariance matrix is therefore $c$ times the identity. This conclusion does not assert that the detectors themselves are Gaussian.

## Uniformity and the diagonal

1. [Small traces](../../QuadraticTwists/DetectorSmall.lean). For every positive index below $X^{1/100}$, where $X=K^\theta$, the first detector trace is uniformly small. Each detector product has main term supported at index one. The index is coprime to every active detector index. The three-index Petersson calculation applies because $X^{4+1/100}\le K^{3/2}$. The summed Gram error is at most $K^{-8}$. Both estimates give the common eventual error $K^{-2}$.
2. [Propagation](../../QuadraticTwists/DetectorWalk.lean). Write $d=a+b$ and let $Y$ be the short cutoff. Eventually $Y^d\le K^{1/1000}$ and each fixed positive local Hecke index $s\le K^{1/1000}$. The recursion tests only $sm\le K^{2/1000}<X^{1/100}$. Here the auxiliary integer $m$ is coprime to $s$ because all short primes lie outside the local set. The cost per step is at most $Y^2$. Thus the total error is at most $K^{-2}Y^{2d}\le K^{-1}$. The scalar diagonal is kept at its finite-weight value until the walk is complete. Its convergence needs no rate.
3. [Continuous tests](../../QuadraticTwists/DetectorGaussian.lean). Applying the product calculation at index one and orders $2a,2b$ controls the squared norm of $U_i Z_1^a Z_2^b$. Together with the detector second moments this bounds the absolute first moments required for uniform polynomial approximation. This argument avoids assuming bounded detectors.
4. [Conditioning](Conditional.md). Add positive dominating rows for signed terms, apply the interval criterion and subtract. The [reduced theorem](../../QuadraticTwists/PureWindow.lean) retains four correlations $V_iU_j$ and four sufficient majorant hypotheses. The [subsequent proof](CorrelationWindow.md) supplies the four correlations. [The majorants](JointCutoff.md) are now proved. The central logarithm transfer is treated in [CentralWindows](CentralWindows.md).
