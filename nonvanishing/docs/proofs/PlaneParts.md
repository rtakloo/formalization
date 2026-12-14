# Integration by parts in one logarithmic coordinate

[Frequency.parts](../../QuadraticTwists/PlaneParts.lean) checks the coordinate identity for the logarithmic phase in Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§5–6. With the phase $\phi$ from [Frequency](Frequency.md), either coordinate direction $d$, a continuous compactly supported amplitude $W$, and continuous compactly supported derivative $W'=\partial_d W$, the formula is

$$
\int_{\mathbb R^2} W' e^{i\phi}
=-i\int_{\mathbb R^2} W\,\partial_d\phi\,e^{i\phi}.
$$

The proof uses Mathlib 4.19.0, [IntegralEqImproper](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean), theorem `MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable`. Taking one factor constant gives zero integral for the derivative of an integrable function with integrable derivative. The lemma `axis_zero` applies this on almost every parallel line by Fubini. Translating the parameter of each directional derivative from zero to the variable point on the line preserves the derivative. For $W e^{i\phi}$ and its differentiated terms, continuity and the two compact supports provide the three planar integrability checks. The derivative of the phase is the project's `dphase`.

This argument uses no external analytical premise and concerns a single integration by parts.
