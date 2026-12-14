# Single-twist density from the sharp mollifier

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§10–12, especially Theorem 1.4 and Proposition 12.1. The [Lean endpoints](../../QuadraticTwists/SharpDensity.lean) keep the size threshold in the statement. All conclusions refer to sequences of compatible instances with $K\to\infty$. The estimates are relative to the [specified inputs](../External.md).

## What the sharp cutoff gives

Set $\rho_\delta=(1-2\delta)/(4+\delta)$ and suppose $0\le\delta<1/2$, $q\le M K^\delta$ eventually, with $M>0$. For every $\varepsilon>0$ let

$$
A_K=\{f\mid\ |L_f|\ge(\log K)^{-3/2-\varepsilon}\}.
$$

Then `Sieve.sharp_density_from_formulas` proves

$$
\min\left\{\frac{\#A_K}{d},\ \sum_{f\in A_K}\omega_f\right\}
\ \ge\ \rho_\delta-o(1).
$$

In Lean, `Moments.Lower` means that the quantity eventually exceeds every fixed real strictly below the right-hand constant. The harmonic sum in the minimum is unnormalized. `sharp_quarter` proves the quarter at this threshold whenever $\log q/\log K\to0$ by applying the result at each positive δ before taking δ down to zero. This includes fixed conductors. These statements do not require the smoothing estimates.

| Event | Measures | Lean theorem in `Arithmetic.Sieve` |
|---|---|---|
| Nonzero | Normalized harmonic | [harmonic_nonvanishing](../../QuadraticTwists/SharpLimits.lean) |
| Nonzero | Ordinary and harmonic | `both_nonzero` |
| Sharp cutoff above | Normalized harmonic | `harmonic_sharp` |
| Sharp cutoff above | Ordinary and harmonic | `sharp_density` and `sharp_density_from_formulas` |
| Paper's threshold $(\log K)^{-1/2-\varepsilon}$ | Ordinary and harmonic | [density_of_harmonic_smoothing](../../QuadraticTwists/HarmonicSmoothing.lean), conditional |

The proof of the sharp bound gives the paper's threshold when the paper's parameter is strictly greater than 1, by subtracting 1 from it. For $0<\varepsilon\le 1$ the paper asks for a stronger result. At a fixed ε the proved cutoff is smaller by a factor $\log K$.

## Arithmetic proof

1. Fix $X=K^a$, $0<a<(1-2\delta)/3$. Apply [TraceBounds](TraceBounds.md) on the full range of the squared mollifier. [SharpGrowth](SharpGrowth.md) controls the inverse-tensor coefficients by arbitrarily small powers. [SharpRegroup](SharpRegroup.md) includes the character in each coefficient and retains the common Hecke divisor. [SharpLimits](../../QuadraticTwists/SharpLimits.lean) applies the resulting insertion estimate to the exact trace error. This uses both restrictions of (2.1).
2. For the diagonal, [SharpDiagonal](SharpDiagonal.md) supplies the ordinary and logarithmic tensor entries for each pair of monomials. The extra local index $s$ introduces the scalar $\alpha(s)\tau(s)$ and shifts $C_q$ by $-\log(s)/2$. [SharpSecond](SharpSecond.md) is the calculation with no local test. [DiagonalConstant](DiagonalConstant.md) bounds $C_q-\log(Kq)$ using Gamma convexity and an elementary estimate for primes dividing the conductor.
3. [LocalSquare](LocalSquare.md) applies the prime Hecke recurrence twice. [LocalExpansion](LocalExpansion.md) gives a single finite index set and coefficients bounded uniformly in the twist. The arithmetic calculation replaces the local integral with its value on the Hecke basis. The log correction is included in [TestedSecond](TestedSecond.md), then bounded using [LocalLog](LocalLog.md) and [NormalizerGrowth](NormalizerGrowth.md). [LocalMoment](../../QuadraticTwists/LocalMoment.lean) yields, for each fixed local index $r$ and $V=L_f\mathcal M/(2H)$, the unnormalized second moment

$$
\mathbb E_K[\lambda_f(r)V^2]
= \mathbf1_{r=1}
\left( \mathrm{sizeRatio}\frac{\log(Kq)}{\log K}+\mathrm{logRatio}\right)+o(1).
$$

The two ratios tend to $1/a$ and 1. The comparison term can vary with $K$. [QuadraticTilt](QuadraticTilt.md) verifies the normalization for harmonic probability. [PairMoments](../../QuadraticTwists/PairMoments.lean) combines both moments for finite Hecke expansions in the subpower range, proving the individual limits in (12.2) in those coordinates. The mixed covariance and the projected estimates in `Joint.pair_of_cross_estimates` are still hypotheses.
4. [ObservableBound](ObservableBound.md) and [ClipPolynomial](ClipPolynomial.md) approximate the positive part of the fixed square-index test by a finite Hecke expansion. [CenterTest](CenterTest.md) bounds the first absolute moments of the centered statistics. [ClipLimit](ClipLimit.md) therefore passes the approximation through the averages. `clipped_moments` proves both fields of `Remainder` at every fixed positive truncation. [Transfer](Transfer.md) takes the truncation limit after the weight limit. The ordinary-counting result uses the stated prime eigenvalue bound, trace comparison and symmetric-square normalization. No numerical experiment or assumption on the proportion of successful forms enters.
5. [SharpLog](SharpLog.md) and [MollifierNorm](MollifierNorm.md) bound the second moment of the mollifier alone by $O((\log K)^5)$. [SharpLeakage](SharpLeakage.md) and [ClipLeakage](ClipLeakage.md) bound the missed first moment by Cauchy–Schwarz. For threshold $b$ the bound is $O(b(\log K)^{5/2}/H)$ with $H\ge(\log K)^{1-t}$ eventually for each $t>0$. Choosing $t=\varepsilon/2$ gives $O((\log K)^{-\varepsilon/2})$. Optimizing over the strictly interior lengths yields the claimed density.

## Remaining implication for Theorem 1.4

[HarmonicSmoothing](../../QuadraticTwists/HarmonicSmoothing.lean) proves eventual domination of each fixed clipped probability law by a constant times harmonic probability. Consequently it suffices to prove the following for harmonic probability at each fixed prime set of the form `Transfer.places N` and each permitted length.

- Bound the squared difference between the sharp statistic and the prescribed tapered statistic by a quantity tending to zero as the taper approaches the sharp cutoff. See (10.8).
- For each fixed taper show that the exceptional mass tends to zero at a level whose product with the target threshold tends to zero. See Lemma 10.1. Lean's `Box.smooth` includes division by $2H$.

The full claim remains open in this development. The weaker result gives no counterexample to it.
