# Carrying upper detector bounds to the clipped law

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, detector estimates and transfer. Lean namespace `QuadraticTwists.Arithmetic.Joint`.

Write $M$ for the unnormalized harmonic sum. For fixed $P$, `HighOn J P Y C` requires that for each globally nonnegative polynomial $f$ in the local Hecke span and each $\eta>0$, eventually $M(fY)\le C M(f)+\eta$. The threshold may depend on $f$ and $\eta$. The theorem `high_transfer` assumes $Y\ge0$ and $0\le C<B$.

Fix a positive truncation index $j$ whose primes belong to $P$. Let $W$ be the positive part of its observable, $T=M(W)$ and $m=M(1)$. Adding $\delta$ to a uniform Hecke approximation of accuracy $\delta$ gives $W\le f\le W+2\delta$ on every population. With $\eta=(B-C)/4$ and $\delta=\eta/(4(C+1))$, eventually $T>1/2$ and $m\le 2$. Therefore

$$
T\,\mathbb E_{\rm tilted}[Y]
\le M(fY)\le C M(f)+\eta
\le CT+4C\delta+\eta\le BT.
$$

Dividing by $T$ proves the desired bound. Nonnegativity permits the first comparison directly, so this step requires no separate moment assumption on $Y$. The local polynomial approximation and mass estimates come from [ClipPolynomial](../../QuadraticTwists/ClipPolynomial.lean) and [Transfer](../../QuadraticTwists/Transfer.lean).
