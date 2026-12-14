# Angular integration by parts, including the transition

Source. Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Lemma 6.1, the angular cutoff argument of §6. The namespace is `QuadraticTwists.Frequency`. [AngleDecay](../../QuadraticTwists/AngleDecay.lean) proves the required repeated integration by parts directly, with no additional external theorem assumed.

## Cutoff and derivative scale

The logarithmic coordinates of [LogCoordinates](LogCoordinates.md) give a radial variable $w=\exp((p_1+p_2)/2)$ with $1/2\le w\le 2$ on the band. The angular phase has derivative $Cw\cos t-n$ for $K/2\le n\le K$, $n$ integral. The smooth function `angleCut` is zero for $|x|\le 1/16$ and one for $|x|\ge 1/8$. Here $x=C\cos t/K$. The use of an even cutoff keeps both signs of the cosine in the complementary region. The estimate proved here concerns the part weighted by $1-\operatorname{angleCut}(x)$.

On the closed support of this last amplitude the normalized phase derivative $g(t)=(Cw\cos t-n)/K$ lies in $[-2,-1/4]$. The fixed smooth compactly supported function `Periodic.profileB` agrees with the reciprocal there and vanishes near zero. The trigonometric inner functions for the amplitude and this reciprocal have derivatives of order $j\ge 1$ bounded by $X^j$ in absolute value for $X=8\pi\sqrt K$, using $C\le 4\pi K^{3/2}$. The composition estimate in `Periodic.profile` uses Mathlib's `norm_iteratedFDeriv_comp_le` and compact support. Thus the two functions have derivative bounds $D_j X^j$ and $E_j X^j$ with fixed sequences independent of all parameters.

## Repeated integration

Let $F$ be the exponential of the phase multiplied by $i$, so $F'=iKgF$. For the current amplitude $a$ and the regularized reciprocal $b$, integration by parts gives

$$
\left|\int_{-\pi}^{\pi}aF\right|
=\frac XK\left|\int_{-\pi}^{\pi}\frac{(ab)'}X F\right|.
$$

`Periodic.once` proves this identity using the interval integral formula and periodicity. The equality $F(t+2\pi)=F(t)$ follows in `wave_per` from the integrality of $n$. The next amplitude is smooth and periodic, and its closed support is contained in the old one. The product estimate in `Periodic.next` gives a new sequence of derivative constants independent of $X,K$. Induction in `Periodic.repeated` yields a constant times $(X/K)^m$. Choosing $m>2s$ proves `angle_decay` for any $s>0$, uniformly for $K\ge4$ and all real frequencies $A,B$. In particular no division by $Z-ab$ occurs in this step.
