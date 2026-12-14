# Short prime sums in Lemma 16.1

This proof treats $F=1$ in Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §16, lines 2879–2940 of the registered source. [ShortGaussian.lean](../../QuadraticTwists/ShortGaussian.lean) proves the arithmetic result. [WickWalk.lean](../../QuadraticTwists/WickWalk.lean) supplies a recurrence proof that avoids enumerating pairings. See the [elaborated statements](../../verification/short-gaussian.log).

## Result

Let $P$ be a fixed finite prime set containing the prime divisors of both conductors. Put $B_0=\log\log K$, $Y=K^{\exp(-B_0^{1/4})}$, and

$$
 Z_i=\frac{1}{\sqrt{B_0}}\sum_{p\le Y,\ p\notin P}
 \frac{\chi_i(p)}{\sqrt p}\lambda_f(p).
$$

ShortGaussian.Z_formula identifies the Lean sums with these expressions. The pair of characters is fixed. The population may vary along any sequence with $K\to\infty$ satisfying the arithmetic inputs.

For any real continuous local test $G$ and any finite table of real coefficients $c_{ij}$, ShortGaussian.polynomial proves

$$
 \mathbb E_K\left[G\sum_{i,j} c_{ij} Z_1^i Z_2^j\right]
 \longrightarrow \langle G\rangle_P \sum_{i,j}c_{ij}m_i m_j,
 \qquad m_0=1,\quad m_1=0,\quad m_{i+2}=(i+1)m_i .
$$

The functional on the right is expressed by the standard normal moments. The mean on the left uses the original harmonic weights. For nonnegative $G$, ShortGaussian.rectangles gives the corresponding limit with the polynomial replaced by the indicator of a bounded open rectangle. This last step uses the existing MethodOfMoments assumption in [GaussTilt.lean](../../QuadraticTwists/GaussTilt.lean). A density against the uniform law retains the harmonic weights. The positive-tilt lemma covers zero limiting mass as well.

## Why the Gaussian recurrence appears

For one finite prime set write $T_a$ for the Hecke step with coefficients $a_p$ and $U_c f(n)=\sum_p c_p f(pn)$. PrimeMoment.commute gives

$$
 (U_cT_a-T_aU_c)f(n)
 =\left(\sum_p c_pa_p-\sum_{p\mid n}c_pa_p\right)f(n).
$$

Both sums use only primes in the set. Distinct prime steps commute. At the same prime the missing downward step occurs exactly when the current index is coprime to that prime.

Apply the identity successively to $T_x^iT_y^j\mathbf1_{\{1\}}$. The full covariance terms remove one of the $i$ or $j$ factors. A path from 1 reaches an index with at most one additional distinct prime divisor per step. If $|x_p|,|y_p|\le w_p$ and $w_p^2\le e$, the total absolute correction at index 1 is at most

$$
 (i+j)^2 e\, W_{i+j-1}(1)
$$

for $i+j>0$, with $W$ the positive walk of weights $w$. At degree zero the correction vanishes. The [even-moment argument](PairReduction.md) bounds the return coefficients uniformly in fixed degree when the sum of $w_p^2$ stays bounded. With $e\to0$ and covariance matrix tending to the identity, induction gives the product of the two normal moments.

## Arithmetic estimates

* Mertens' estimate and $\log\log Y=B_0-B_0^{1/4}$ give diagonal entries tending to one. The envelope is $1/\sqrt{pB_0}$, so $e=1/B_0$ suffices eventually.
* The off-diagonal estimate uses the repository's additive Davenport input, the resulting von Mangoldt bound, removal of higher powers and discrete partial summation. A bounded logarithmically weighted prefix gives a bounded unweighted prefix. Removing the fixed set $P$ changes this by a bounded amount.
* For total degree $d$ the Hecke indices are at most $Y^d$. For each fixed $d$, eventually $Y\le K^{1/(d+1)}$. The local Hecke test has fixed index supported in $P$, coprime to every live index. PrimeMoment.propagate_pair and pair_tested sum the Petersson errors with cost at most $K^{2d}$ against a saving of order $K^{-2d-1}$. Moments of twice the degree bound absolute first moments for passage to continuous tests.

## Remaining scope

For $F=V_i$ and $F=V_iV_j$ the base functional of the Hecke walk changes. The next step is to bound the contribution of nonunit indices for these mollified functionals. In particular the signed mixed quadratic form requires separate control. Unbounded endpoints and other interval conventions are still open here. Theorem 1.2 concerns the actual central logarithms and also requires the subsequent conditioning, comparison and change of measure.
