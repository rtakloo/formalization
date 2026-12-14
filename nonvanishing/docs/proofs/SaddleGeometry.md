# The exact candidate integral in Lemma 6.1

The reference is Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §6. The namespace is `QuadraticTwists.SaddleGeometry`. All the results here use the already defined candidate triples and the actual box integrals. There is no new external analytic hypothesis.

**Geometry.** For a candidate with $x=ab$ and $y=Q^2v-x$, put $L=4\pi\sqrt{MN}/(cQ)$, $U=\sqrt{AB}$ and $\Delta=L\sqrt y$. Theorems `geom` and `arguments` specialize the angular identities of [Saddle](Saddle.md). The evaluation at $w=\nu/\Delta$ and $z=z_0$ yields precisely the stationary weight of [SaddleCut](SaddleCut.md) times the two original Mellin weights. The support of the dyadic box implies $1/2<w<2$ by multiplying the two support inequalities. Thus `near` proves $K/4\le\Delta\le 2K$ for $K\ge2$ whenever that box is nonzero at the saddle.

**Normalization and substitution.** The log-coordinate integral carries the prefactor $\sqrt{MN}/(2\pi)$. The definition `normalized` takes half this integral before the prefactor, so the prefactor in `normalization` is $\sqrt{MN}/\pi$. Theorem `as_angular` identifies it with the integral from [Angular](Angular.md), including the order of the integrals. Substituting $z=z_0+2\operatorname{arsinh}(h/2)$ has derivative $(1+(h/2)^2)^{-1/2}$. The proof uses the inverse and derivative identities from [Mathlib 4.19.0, Arsinh](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/Analysis/SpecialFunctions/Arsinh.lean) and the real change-of-variables theorem. Theorem `as_quadratic` gives the exact integral with phase

$$
w(C\sin t-2\sigma U)-\nu t-\sigma Uwh^2.
$$

Theorem `profile_zero` verifies the transformed weight at $w=\nu/\Delta$, $h=0$. The order in this calculation is h outermost, w positive, t innermost.

**Local analytic step.** For $B\ge4$, `Active` means $K/B\le\Delta\le BK$. Theorem `local_of_estimates` needs `SaddleSum.FourierData` at the displayed parameters on active boxes and a fifth-power bound on the integral on inactive boxes. The inactive stationary weight vanishes by `off_support`. [ActiveLocal](../../QuadraticTwists/ActiveLocal.lean) and [CandidateTrace](../../QuadraticTwists/CandidateTrace.lean) provide those estimates with the fixed active threshold 32.
