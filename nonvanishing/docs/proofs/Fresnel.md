# Fresnel pairing and inversion

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Lemma 6.1, the quadratic substitution and Fourier calculation in §6. [Fresnel](../../QuadraticTwists/Fresnel.lean) works with an arbitrary smooth family $f(w,h)$ in the namespace `QuadraticTwists.Active`. All mixed derivatives are continuous, supported where $1/2\le w\le 2$ and $|h|\le R$, and bounded by a fixed array $D_{ij}$.

## Conventions and external results

The radial transform is $W_1(w)=\int f(w,h)e^{-i\sigma Uwh^2}\,dh$. The two Fourier conventions are

$$
W(s)=\int W_1(w)e^{iws}\,dw,\qquad
\widehat{g}(y)=\frac1{2\pi}\int g(h)e^{-ihy}\,dh.
$$

The structure `Active.Fourier` contains two general inputs.

- `inverse` is ordinary inversion for continuous integrable functions with integrable transform. With the positive transform this gives $\int e^{-iws}W(s)\,ds=2\pi W_1(w)$. Theorem `invert_hat` checks integrability by reflection and derives $\int\widehat g(y)\,dy=g(0)$.
- `fresnel` is the classical Fourier transform of the oscillatory Gaussian paired against a smooth compactly supported test $g$. For $a>0$ and $\sigma=\pm1$, the identity is

$$
\int g(h)e^{-i\sigma a h^2}\,dh
=e^{-i\sigma\pi/4}\sqrt{\pi/a}\int\widehat g(y)e^{i\sigma y^2/(4a)}\,dy.
$$

The sign follows by completing the square in $-\sigma a h^2+hy$. Equivalently the damped Gaussian has factor $\sqrt{\pi/(\epsilon+i\sigma a)}$ on the principal branch and multiplier $\exp(-y^2/(4(\epsilon+i\sigma a)))$. As $\epsilon$ decreases to zero, the multiplier has modulus at most one and the limiting factor has argument $-\sigma\pi/4$. This explains the normalization of the external pairing. The Gaussian identity contains no stationary-phase error estimate.

## Verified deductions

The slice `SmoothFamily.smooth` identifies the iterated derivatives and `compact` gives compact support, so the pairing applies at $a=Uw$ for every $w>0$. The theorem `scale_chirp` checks that only the positive half-line contributes, extracts $e^{-i\sigma\pi/4}/\sqrt U$ and converts the remaining multiplier to $\exp(i\beta y^2/w)$ with $\beta=\sigma/(4U)$. Since $U\ge1$, one has $|\beta|\le1$. The [chirp estimate](../../QuadraticTwists/Chirp.lean) yields $|W(s)|\le E U^{-1/2}(1+|s|)^{-j}$ at any fixed natural order $j$. At order 18 this bound gives integrability and hence the inversion pair.

For $F(y)=\widehat{f(w,\cdot)}(y)$, the fourth decay bound implies $|F(y)|y^2\le |P_{04}|/(1+y^2)$, giving the second moment at most $\pi |P_{04}|$. The transform vanishes for $w<1/2$, so the second moment is also bounded by $4wE$ for any positive $w$ if $E\ge\pi|P_{04}|$. The endpoint `Active.fresnel` combines these facts at $w=\nu/d$ for all $\nu,d>0$, choosing the constant before $f,\sigma,U,\nu,d$. The [profile estimates](Profile.md) supply the derivative bounds for the particular amplitude. [PartialTransform](PartialTransform.md) proves uniform rapid decay in the transform variable for every parameter derivative.
