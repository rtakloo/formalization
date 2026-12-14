# A weaker threshold from the sharp norm alone

The starting points are the sharp mollifier and the norm bound in §10 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. The consequence proved in [SharpLeakage.lean](../../QuadraticTwists/SharpLeakage.lean) requires no smoothing or exceptional-set input.

Write $x=\log K$, $b=x^{-3/2-\varepsilon}$, $M$ for the sharp mollifier with $P=\varnothing$, and $H$ for its normalizer. Under the normalized harmonic law $\mu$, the first moment of $V=\mathrm{Re}(L) M/(2H)$ missed by testing on $|L|\ge b$ satisfies
$$
\left|\mathbb E_\mu[\mathbf1_{|L|<b}V]\right|^2
\le (b/d)^2 \mathbb E_\mu[M^2], \qquad 0<d\le H.
$$
This is `sharp_leakage_bound`, by the pointwise bound outside the event, the triangle inequality and Cauchy–Schwarz. The bound uses the entire probability space, including when the complement is empty.

The [sharp norm estimate](MollifierNorm.md) gives the unnormalized bound $Cx^5$, and the Petersson mass tends to one. For mass at least $1/2$, `tilted_second_bound` gives $2Cx^5$ for the normalized norm squared. Take $d=x^{1-\varepsilon/2}$, justified eventually by [the lower bound for the normalizer](../../QuadraticTwists/NormalizerGrowth.lean). The square of the missed moment is then at most $2Cx^{-\varepsilon}$. This proves `Sieve.sharp_leakage` for every $\varepsilon>0$ and $0<a<1/3$ under the stated polynomial conductor bound and external inputs.

The article's larger threshold $x^{-1/2-\varepsilon}$ would lose a factor $x^2$ in this squared estimate. This argument alone therefore leaves the small-$\varepsilon$ range at that threshold open. The result concerns harmonic weights.
