# Lemma 16.1 with one mollifier

For Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §16, [LinearWick.lean](../../QuadraticTwists/LinearWick.lean) proves the polynomial limit with one sharp mollified central value. See the [elaborated hypotheses](../../verification/linear-gaussian.log).

## Result and scope

Take $0<a<1/3$, $X=K^a$, and the [short sums](ShortGaussian.md) at the manuscript cutoff $Y$. For a continuous real local test $G$ on the cube at $P$ and a real polynomial $R$ in two variables, linear_polynomial proves

$$
 \mathbb E_K[G\,V\,R(Z_1,Z_2)]
 \longrightarrow \langle G\rangle_P \int R\,d\gamma_2.
$$

The polynomial is a finite table of coefficients, and the normal integral is evaluated by its moments. The two short-sum twists are fixed and distinct. The mollifier twist is fixed along the sequence, has positive sign, and may be either of these twists. The formal proof allows it to be a different twist as well. The finite prime set contains the prime factors of all conductors. The weights tend to infinity.

The local Hecke basis proof uses the first-moment trace, Hecke relations, prime estimates and additive Davenport input. The extension to continuous local tests also uses the established uninserted second moment under the external square trace, Fourier, positivity and Ramanujan inputs. It does not assume any Gaussian moment with two mollifiers.

## The marked divisor sum

[LinearGaussian.lean](../../QuadraticTwists/LinearGaussian.lean) handles all degrees, including products with repeated prime factors. For a fixed total degree $d$, a reachable positive index $n$ has all its prime factors in the short set $T$ and at most $d$ distinct factors. Eventually $Y^d\le X$. At the unit local test the main term is the [box coefficient](../../QuadraticTwists/UnitProfile.lean) with the places dividing $n$ marked. For a nonunit local test the main term is zero.

For $n>1$, remove one marked prime $p$ by toggling its Boolean coordinate. The marked factor $1-p\mathbf1_{p\mid m}$ changes the sum into a difference of sums excluding $p$, at cutoffs $x$ and $x/p$. Repeating this until one mark remains leaves a boundary interval bounded by $c_P\log Y+2E$, where $E$ bounds the error in the harmonic sum throughout $[1,X]$. The condition $Y^d\le X$ keeps every resulting cutoff at least one. The absolute bound for $r$ marks is $2^r(c_P\log Y+2E)$ before normalization. Each prime is marked only once regardless of multiplicity.

## Summing the errors

Put $B_0=\log\log K$ and $\rho=\exp(-B_0^{1/4})$. The normalizer is eventually at least $c_P a\log K/2$. Combining the boundary bound with the moving-index trace gives, uniformly on the reachable indices for each fixed local Hecke test $s$,

$$
 \left|\mathbb E_K[\lambda_f(s)V\lambda_f(n)]
 -\mathbf1_{s=1}\mathbf1_{n=1}\right|
 \le C\rho/\sqrt n .
$$

The constant and threshold can depend on the fixed data, $s$ and $d$. A step from $n$ to $pn$ costs at most $1/p$ after extracting $1/\sqrt n$. A step to $n/p$ costs at most one and is available only for a prime dividing $n$. Thus the total error is bounded by

$$
 C\rho\left(d+\sum_{p\in T}\frac1p\right)^d=o(1).
$$

The unit contribution has the same Wick limit as in the unweighted calculation. Cauchy–Schwarz, the uninserted second moment of $V$ and the unweighted short-sum moments of doubled degree supply the absolute bound needed for continuous approximation.

## Signed windows and the next step

[SignedWindow.lean](../../QuadraticTwists/SignedWindow.lean) gives a **conditional** bounded open rectangle theorem. Its outstanding arithmetic premise SquareTests asks for all monomial limits with $V^2$ on the local Hecke basis, with coefficient $1+1/a$ at the unit and zero otherwise. It suffices to check those limits on the basis. The square_continuous proof bounds absolute moments using the same premise at degree zero and twice the test degree. For a nonnegative continuous test, polarization and the existing method-of-moments assumption then give the signed rectangle limit, including zero limiting local mass.

[QuadraticWick](QuadraticWick.md) reduces SquareTests to the explicit square main-term comparison Stable. The distinct-twist quadratic insertion and the general intervals of Lemma 16.1 remain open, as do the subsequent comparisons with the actual central logarithms in Theorem 1.2.
