# Finite trace formulas for squares and pairs

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, end of §5 and common-period calculation in §9. The theorems are in [FiniteTrace](../../QuadraticTwists/FiniteTrace.lean) under `QuadraticTwists.Arithmetic`.

Fix $A,\eta>0$ and $0<\xi\le 1/20$ with $2\xi<\eta$. For $r\ge1$ with $Q^2r\le K^{1-\eta}$, both approximations have error at most $C K^{-A}$, with the same order of quantifiers. The constants C and the lower threshold on K precede all the instances, conductors and insertion indices.

- `square_uniform` gives the [square moment](SquareTrace.md) as its explicit main term plus `FiniteTrace.square` up to this error. It requires positive sign and uses Q = q.
- `mixed_uniform` gives the [mixed moment](MixedTrace.md) as its exact smoothed diagonal plus `FiniteTrace.mixed` up to this error, with $q_1>q_2$ and $Q=\operatorname{lcm}(q_1,q_2)$. In the code `mixedError` and `MixedTrace.error` have both had the same main term subtracted. Replacing the smoothed diagonal by that main term costs the separate [mixed diagonal error](MixedDiagonal.md). No arbitrary saving is claimed for this replacement.

Both finite sums include the outer Hecke divisor sum, the finite ranges of [moduli and scales](FiniteWindow.md), and for each box the finite set `Frequency.kept` of frequency pairs. The integrals themselves are exact. [Directions](Directions.md) proves the intermediate hypothesis `Frequency.Nonstationary` directly. These general hypotheses are printed in [inspection.log](../../verification/inspection.log). No assumption on the main term or the stationary-phase asymptotic enters these formulas.

## Frequency restriction

[LogCoordinates](LogCoordinates.md) verifies the logarithmic integral including its Jacobian and angular interchange. [Amplitude](Amplitude.md) supplies one sequence of derivative bounds for all the relevant weights, conductors and scales. [Frequency](Frequency.md) proves the phase estimates and sums the discarded frequencies absolutely using these data. `restrict_sum` spends one further power of K to cover the divisor sum. The auxiliary extension off the admissible range agrees with the original function there, making the auxiliary error exactly zero.

Write $X=2\pi M/(cQ)$, $Y=2\pi N/(cQ)$, $C=4\pi\sqrt{vMN}/c$, $Z=Q^2v$. On the retained set $Xa\,Yb>0$ and $\max(|Xa|,|Yb|)<8C$. Since $(8C)^2=256XYZ$, `product_range` gives $0<ab<256Z$. If a packet is nonzero, the [Poisson coefficient](Poisson.md) forces $c\mid Z-ab$. Thus `dichotomy` puts each term either among the [candidates](SaddleSum.md) or in the range $Z\le ab<256Z$.

## Use in §6

[Transition](Transition.md) bounds the entire exterior region uniformly, including equality. [StationaryPhase](StationaryPhase.md) evaluates the candidate sum using only the retained dyadic integrals. The whole-quadrant variant in [Localization](../../QuadraticTwists/Localization.lean) remains an alternative route.
