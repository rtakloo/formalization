# The positive-cosine cutoff in Lemma 6.1

Source. Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §6, after the substitution in the hyperbolic coordinate. The theorem `QuadraticTwists.Frequency.positive_decay` in [PositiveAngle](../../QuadraticTwists/PositiveAngle.lean) proves the complementary angular estimate directly. No integration-by-parts theorem is added as a premise.

Use $\kappa(x)=S(8x-1)$ with Mathlib’s smooth transition function $S$. This cutoff vanishes through $1/8$ and equals one from $1/4$ onwards. The cutoff keeps the whole positive tail. The argument therefore needs no second transition at the upper end. Only the lower threshold is needed for the inverse substitution in [ShortArc](ShortArc.md). The cutoff is smooth, globally Lipschitz, and equals one on $[1/2,2]$.

For $n\in\mathbb N$, $4\le K$, $K/2\le n\le K$, $0<C\le4\pi K^{3/2}$ and $1/2\le w\le2$ the theorem gives

$$
\left|\int_{-\pi}^{\pi}(1-\kappa(C\cos t/n))
\exp(i(w(C\sin t-T)-nt))\,dt\right|\le D_s K^{-s}
$$

for each $s>0$, uniformly in all the variables including the real offset $T$. On the closed support of the complementary cutoff,
$g=(w C\cos t-n)/K\le-1/4$. The smooth function $B(x)=S(-8x-1)/x$, extended by zero at the origin, agrees with $1/x$ on this range. Its derivatives are bounded globally by compactness on $[-1,1]$, the explicit reciprocal derivative on $x<-1$, and vanishing on $x>1$. The trigonometric derivative bounds give the common scale $8\pi\sqrt K$ for this multiplier and the cutoff. The general periodic integration-by-parts argument proved in [AngleDecay](AngleDecay.md) now gives the assertion.
