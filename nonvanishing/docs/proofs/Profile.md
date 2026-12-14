# Uniform derivatives of the transformed amplitude

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §6, uses compact support and uniform mixed derivative estimates after the hyperbolic substitution. The theorem `QuadraticTwists.SaddleGeometry.profile_jets` establishes those properties on the actual transformed amplitude. It requires only the existing general contour shift `MellinBounds.Inputs`.

Let $z=z_0+2\operatorname{arsinh}(h/2)$ and $j(h)=(1+(h/2)^2)^{-1/2}$. For $w>0$, put $X=\log w+z$ and $Y=\log w-z$. The identity `Profile.formula` expresses the transformed function as

$$
H(w,h)=w^{-1}j(h)\,F(X)G(Y).
$$

Here $F$ and $G$ are the two single-coordinate factors of [WindowJets](WindowJets.md). Their two half-Jacobians multiply to $w$, explaining the compensating factor. At $w\le0$ the original dyadic cutoff vanishes.

To control mixed derivatives, `Profile.raw` allows a product $c(w)d(h)F^{(m)}(X)G^{(n)}(Y)$. The ordinary product and chain rules give three terms for each derivative. Differentiation in $w$ either differentiates $c$ or multiplies it by $w^{-1}$ and raises one of the two indices. Differentiation in $h$ either differentiates $d$ or multiplies it by $j$ and raises an index with respective signs plus and minus. The two recursions in `row` and `family` supply every mixed partial. Both derivative identities were verified directly, including the zero extension.

Every nonzero term requires $|X|,|Y|\le\log 2$. Thus $1/2\le w\le 2$ and $|z|\le\log 2$. For $|z_0|\le 2$, the inverse substitution gives $|h|\le 2\sinh((\log 2+2)/2)$. All coefficient functions can therefore be bounded on fixed compact intervals, with the $w$-interval avoiding zero. Combining those bounds with the single-coordinate estimates yields constants $D(i,j)$ independent of the arithmetic data, dyadic scales and center. The same family of constants works for every common weight at least four.
