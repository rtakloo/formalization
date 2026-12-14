# Harmonic norm of the sharp mollifier

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, equation labeled `eq:Mnorm` in the TeX source. See [MollifierNorm.lean](../../QuadraticTwists/MollifierNorm.lean).

The theorem `Sieve.mollifier_norm` bounds the unnormalized harmonic second moment of the sharp mollifier alone by $C(\log K)^5$ with $P=\varnothing$ and $X=K^a$, $0<a<1/3$. The intermediate `sharp_mix_norm` works for $0<a\le 1/2$ and arbitrary excluded primes, before multiplication by the fixed local test $T_P$. Its constants are uniform in the conductor. This larger range applies only to the norm estimate.

* The exact Gram expansion `mollifier_gram` works for arbitrary real coefficients. By [Mono](Mono.md) a Boolean monomial is $\chi(m)\lambda_f(m)/\sqrt m$. [Injectivity of the integer index](../../QuadraticTwists/HarmonicBox.lean) identifies the diagonal. Since the index is prime to the conductor, its diagonal character weight is $1/m$.
* The [Petersson estimate](../../QuadraticTwists/Petersson.lean) with $\eta=2$ and $A=1$ bounds each trace error by $DK^{-5}$ for $mn\le X^2\le K$. The support and absolute sum bound in [SharpCost](SharpCost.md) make the total error at most $DX^6 K^{-5}\le DK^{-2}$.
* The [coefficient estimate](../../QuadraticTwists/SharpLog.lean) bounds the remaining diagonal $\sum_m x_m^2/m$ by $((1+M)(1+\log X))^5$. Here $M$ is from the Mertens product estimate. For $K\ge e$, $1+\log X\le 2\log K$.

The assumed inputs are the Petersson formula, the Hecke relation and the prime estimates. For $P\ne\varnothing$ [ClipLeakage](ClipLeakage.md) handles the additional local factor under the prime eigenvalue bound and positivity of harmonic weights, including the fixed clipped laws.
