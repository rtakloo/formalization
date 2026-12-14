# Theorem 1.4 at the stated size threshold

The argument is from Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§10–11. The [earlier calculation](SharpDensity.md) uses the sharp cutoff throughout. The proof here retains its two moments and estimates the contribution of forms below the larger threshold using a smooth approximation. The [external inputs](../External.md) include the trace and symmetric-square formulas used for ordinary counting.

## Precise conclusion

For any fixed $0\le\delta<1/2$, $M>0$ and $\varepsilon>0$ take any sequence with $K\to\infty$, eventually of positive root number and satisfying $q\le MK^\delta$ eventually. Define $A=\{f: |L_f|\ge(\log K)^{-1/2-\varepsilon}\}$. In [SingleDensity.lean](../../QuadraticTwists/SingleDensity.lean), `Sieve.density_from_formulas` proves

$$
\min\left\{\frac{\#A}{d},\sum_{f\in A}\omega_f\right\}
\ge\frac{1-2\delta}{4+\delta}-o(1).
$$

The same set occurs in both sums. The harmonic sum uses the paper's unnormalized weights. `Moments.Lower` asserts an eventual strict lower bound for every real number below the given constant. This is the sequential uniformity specified after Theorem 1.4. For $\log q/\log K\to0$, `Sieve.quarter` first fixes each positive $\delta<1/2$ and then takes $\delta\downarrow0$. The resulting constant is $1/4$.

## The smoothing comparison (10.8)

Fix any finite set $P$ of primes and $0<a<(1-2\delta)/3$. Put $X=K^a$. For $j\ge0$ set $\kappa=1/(j+1)$ and $Y=X^{1-\kappa}$. The difference between the sharp profile and the prescribed smooth taper is supported on $Y<d\le X$ and bounded in absolute value by one.

1. [ProfileSquare.lean](../../QuadraticTwists/ProfileSquare.lean) expresses the ordinary and logarithmic energies of an arbitrary profile. [BoundaryForm](BoundaryForm.md) bounds them by $\Delta H$ and $3\log X\,\Delta H$ in absolute value, with $\Delta H=H(X)-H(Y)$. In a marked logarithmic entry only one of the two divisors must be in the boundary layer.
2. [BoundaryMass](BoundaryMass.md) gives $\Delta H/H(X)\to\kappa$ for fixed $j$. The endpoint $j=0$ uses $Y=1$. [ProfileRegroup](ProfileRegroup.md) and [ProfileSecond](ProfileSecond.md) handle the new coefficients and the fixed local test in the second moment.
3. [BoundaryEstimate.lean](../../QuadraticTwists/BoundaryEstimate.lean) bounds the resulting main term and retains the trace remainder. In [TaperCost.lean](../../QuadraticTwists/TaperCost.lean), `taper_cost_raw` proves that for some $C>0$, for every $j$, eventually
   $$
   \sum_f\omega_f |V_f-L_f\,\mathrm{smooth}_j(f)|^2\le C/(j+1).
   $$
   Here the smooth factor already includes the local correction and division by $2H$. The constant precedes the choice of $j$. The starting weight may depend on $j$. Normalizing the harmonic mass gives `taper_cost`.

## The exceptional set in Lemma 10.1

[TypicalBase.lean](../../QuadraticTwists/TypicalBase.lean) defines the profile sum, short prime sum $S$, and $F_d(s)=(1+s/d)^d$. Fix $R=\log\log K$ and a sufficiently small **fixed** $0<t<1$. The [length choice](TiltLength.md) is $\log Y=(\log K)^{1-t}$ and $d=\lceil4R\rceil$ for this argument. This $Y$ is independent of the boundary comparison. For $0<a<1/3$ the Hecke indices satisfy $X^2Y^{2d}\le K$ eventually.

1. [Chebyshev quadrature](ChebyshevRule.md), [Hecke multiplication](ModelHecke.md) and [the finite product construction](ModelProduct.md) produce an independent model exact for the needed first moments. [TiltCompare](TiltCompare.md) compares the resulting weighted second moment to the Petersson sum. The Hecke recurrence controls the whole polynomial expansion.
2. [Fourier inversion](TaperInversion.md) and [TaperFourier](TaperFourier.md) reduce the model calculation to a bound uniform in the real Fourier frequency. [LocalTilt](LocalTilt.md) and [TiltProduct](TiltProduct.md) give local coefficients $3,5,11$ of $1/p$ for tilt $2,0,-2$ respectively, with summable errors.
3. [TiltWeight.lean](../../QuadraticTwists/TiltWeight.lean) uses $F_d(S)^2\le e^{2S}+e^{-4d-2S}$. The second term absorbs the larger coefficient for negative tilt. [TiltMoment.lean](../../QuadraticTwists/TiltMoment.lean) obtains the bound $C\exp((3+2t)R)$ and the short-sum bound $CR$ for its second moment. Here $C$ may depend on the profile and fixed parameters.
4. [TiltMarkov](TiltMarkov.md) and [TiltTail](TiltTail.md) give exceptional mass $O(1/(t^2 R)+e^{-2tR})$ at $\exp((3/2+4t)R)$ before the local correction. [TypicalLimit](TypicalLimit.md) absorbs the fixed local factor and rescales an arbitrary smooth compactly supported real profile vanishing on $[1,\infty)$. This proves `lemma_10_1` in the original harmonic convention. The fixed-$t$ argument leaves the finer varying scale after Lemma 10.1 unproved.

For the normalized taper use $H\ge(\log K)^{1-t}$ eventually and $5t<\varepsilon$. The typical upper bound times the success threshold tends to zero. `harmonic_smoothing` combines both estimates. [HarmonicSmoothing.lean](../../QuadraticTwists/HarmonicSmoothing.lean) passes them to each fixed clipped law by domination. The [transfer argument](Transfer.md) then yields the two counts. The companion [local result](LocalConditions.md) uses absolute first moments on the missed event.
