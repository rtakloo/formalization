# Moment hypotheses in the exceptional-set argument

[UniformBoundsFor](../../QuadraticTwists/TiltBounds.lean) records the two estimates used in the proof of Lemma 10.1 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10. For fixed $0<t<1$, a fixed real profile $w$, fixed excluded primes and fixed length exponent, set $R=\log\log K$. The required Petersson bounds are
$$
\mathbb E_K s^2\le CR,\qquad
\mathbb E_K M_w^2(1+s/d)^{2d}\le C\exp((3+2t)R).
$$
Here $C$ and the starting weight are uniform along the sequence. The short sum $s$ and the integer $d\ge 4R$ can depend on the weight and conductor, but the two bounds must hold for the same pair. The definition `UniformBounds` specializes this condition to $w=\texttt{taper}\ j$. The passage from these moment estimates to exceptional probabilities appears in [TiltTail](TiltTail.md).
