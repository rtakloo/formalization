# Radial transform and angular cutoff in §6

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Lemma 6.1, after the substitution $h=2\sinh((z-z_0)/2)$. The input is a continuous profile $f(w,h)$ supported on $[1/2,2]\times[-R,R]$ with $|f|\le D$.

[ActiveBasic](../../QuadraticTwists/ActiveBasic.lean) defines

$$
W_1(w)=\int_{\mathbb R} f(w,h)e^{-i\sigma Uw h^2}\,dh,
\qquad
\mathcal W(s)=\int_{\mathbb R} W_1(w)e^{iws}\,dw.
$$

The radial transform $W_1$ is continuous by integration over the compact interval in $h$, and its support is contained in $[1/2,2]$, so it is integrable. The Fourier transform $\mathcal W$ is continuous by dominated convergence with majorant $|W_1|$. Integrability of $\mathcal W$ on the whole line needs an additional decay estimate.

[ActiveIntegral](../../QuadraticTwists/ActiveIntegral.lean) gives the exact split and the estimate for the complementary angular integral. With $T=2\sigma U$ and any continuous $|\kappa|\le1$, the retained part is

$$
\int_{-\pi}^{\pi}
\kappa(C\cos r/n)e^{-inr}\mathcal W(C\sin r-T)\,dr.
$$

The proof first extends the $w$-integral to the whole line using the support. The absolute value of the weighted three-variable integrand is bounded by $|f(w,h)|$ on the angular interval. This gives Fubini in both orders, and the quadratic phase passes unchanged into $W_1$. The theorem `split` identifies the difference from the original integral as the integral with complementary multiplier $1-\kappa$.

With $\kappa$ from [PositiveAngle](../../QuadraticTwists/PositiveAngle.lean), `omission` bounds this difference by $E K^{-s}$ for each $s>0$, $K\ge4$, $K/2\le n\le K$ integral and $0<C\le4\pi K^{3/2}$. The constant depends only on $R,D,s$. It is uniform in both real parameters $\sigma,U$ because the removed quadratic factor is a unit complex number and the angular estimate is uniform in $T$. The theorem `Active.omit` specializes to $s=4$ for the local error calculation. No external analytic hypothesis is used here.
