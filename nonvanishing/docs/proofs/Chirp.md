# Uniform Fourier decay after the quadratic Gaussian substitution

In §6 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, the Fourier transform of the Gaussian-weighted integral in the positive radial variable must decay uniformly. The theorem `QuadraticTwists.Chirp.decay` proves the quantitative step for the transformed amplitude. The proof works by integrating by parts **before** taking the integral in the dual variable y.

Let $G_n(w,y)$ be the successive w derivatives of the input. They are jointly continuous, supported in $1/2\le w\le 2$ and satisfy the uniform estimates $|G_n(w,y)|(1+|y|)^m\le D(n,m)$ for all nonnegative n,m. For $|\beta|\le1$ the theorem gives

$$
\left|\int_0^\infty \sqrt{\pi/w}\int_{\mathbb R}
 G_0(w,y)e^{i\beta y^2/w}\,dy\ e^{iws}\,dw\right|
 \le E_j(1+|s|)^{-j}.
$$

The upper bound depends only on the family D and the order j. In particular one may substitute $\beta=\sigma/(4U)$ when $U\ge1$ and $\sigma=\pm1$.

## Proof

For fixed y set $a=\beta y^2$ and write $I_{n,p}$ for the Fourier integral of $\sqrt\pi\, w^{-1/2-p}G_n(w,y)e^{ia/w}$ at frequency s. Outside the closed radial strip the amplitude vanishes locally. It therefore extends differentiably by zero even at $w=0$. Integrating once by parts on the whole line gives the identity

$$
 is I_{n,p}=-I_{n+1,p}+(p+1/2)I_{n,p+1}+iaI_{n,p+2}.
$$

The theorem `Chirp.iterated` bounds $|I_{n,p}|(1+|y|)^m(1+|s|)^j$ by induction on j. The last term of the identity costs two extra powers in y, available from the hypotheses. Adding the unweighted bound at each step also handles $s=0$. The final step takes $n=p=0$, $m=2$ and integrates against the majorant $(1+y^2)^{-1}$ of mass $\pi$. The theorem `Chirp.Test.full_integrable` verifies Fubini with an integrable product majorant on the strip times the same majorant in y.

This calculation uses only Mathlib in addition to the definition of the phase and its unit modulus. It takes no Fourier-decay estimate or stationary-phase principle as input. Identifying the Gaussian transform and providing the amplitude derivative bounds for a specific family are separate steps.
