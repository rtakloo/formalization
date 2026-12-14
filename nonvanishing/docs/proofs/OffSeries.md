# Absolute convergence before double Poisson summation

The two modules OffSeries and Original prove the modulus expansion underlying (5.2) and (5.4) of R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §5. The namespace is `QuadraticTwists.Arithmetic.OffSeries`.

## Triple series

For fixed J of weight K ≥ 6, `scales` proves absolute summability of m times the m-th twisted weight sampled at um. It uses the Mellin estimate on the line 3. The Petersson term is bounded by

    (2π B² v / K²) m n / c²,    B = 4π exp(1).

This follows by combining the previously proved unit Bessel bound with the power bound at order at least two. The two weighted sequences and the reciprocal square in c give a summable product. The term at either zero index vanishes. Constants in this argument may depend on the individual arithmetic data. Only convergence is used here.

`absolute` proves summability on the entire product. `per_indices` then identifies the sum over c with the actual off-diagonal trace by Petersson. `reordered` and `box_limit` justify changing to modulus-first order and taking the original expanding rectangles um < N and n < N. `limit` gives the limit of `SecondStart.offSum` itself, preserving the exterior multiplier and the divisor sum. The only fields of `FirstMoment.External` used in this deduction are the standard Petersson and Mellin contour formulas.

## Matching the two lattice expressions

`Original.lean` proves `kernel_original`, matching each modulus sum with `DoublePoisson.original` evaluated at `Kernel.F`. The exterior complex factor is 2π (−1)^(K/2). The hypotheses identify the supplied primitive Gauss character's natural samples with the given quadratic Dirichlet character. Theorems `original_absolute` and `mixed_absolute` give absolute convergence of these sums on the full product, including the case of two different weights and characters. In that generalization the Bessel order is taken from the first instance. The mixed identity concerns the original lattice kernel. [MixedTrace](MixedTrace.md) supplies the initial mixed trace expansion.
