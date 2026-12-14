# Truncation to candidate packets

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §6 through the reduction to $0<ab<Z$ with $c\mid Z-ab$, and §9 on mixed periods. Namespace `QuadraticTwists.Arithmetic.InteriorTrace` in [InteriorTrace.lean](../../QuadraticTwists/InteriorTrace.lean).

## One divisor pair

The theorem `truncate` compares `Window.full`, in the original order of Fourier pairs within each dyadic box and then positive moduli, to `Frequency.interior`, a finite sum over stationary candidates. It uses the actual primitive characters from `Gauss.data` and allows every common period $Q$ for two instances of the same weight $K$. For $A>0$, $0<\xi\le 1/20$ and $2\xi<\eta$, the error is at most $C K^{-A}$ for positive $u,v$ with $Q^2v\le K^{1-\eta}$. Both $C$ and the threshold for $K$ precede both instances, $Q$ and $u,v$.

The three successive bounds are [the modulus and scale truncation](FiniteWindow.md), [the frequency estimate](Frequency.md) with the proved [logarithmic integral](LogCoordinates.md) and [amplitude derivatives](Amplitude.md), and [the exterior summation](ExteriorSum.md). The inputs in this module are translated planar Poisson summation, the Gaussian contour shift, directional nonstationary integration by parts and `Frequency.ExteriorBound`. [Directions](Directions.md) and [Transition](Transition.md) supply the last two inputs.

Theorems `square_truncate` and `mixed_truncate` specialize the result to `Hyperbola.raw` with $Q=q$ and `MixedReduction.raw` with $Q=\operatorname{lcm}(q_1,q_2)$. Neither requires an ordering of the conductors.

## Moments with insertion

Theorems `square_uniform` and `mixed_uniform` restore the outer divisor sum and Petersson and character factors. The condition now reads $Q^2r\le K^{1-\eta}$. Using the bound at exponent $A+1$ absorbs $\tau(r)\le r\le K$ through `FiniteTrace.restrict_sum`. In the positive-sign square case the result is the complex harmonic moment minus the explicit main term and the finite candidate sum, with error $O(K^{-A})$.

In the mixed case the result retains the exact smoothed diagonal. The proof subtracts `MixedTrace.error` from `mixedError` before estimating the difference with the finite candidate sum. Approximating the smoothed diagonal by the mixed main term has a [separate error](MixedDiagonal.md). For the larger conductor first this uses the exact mixed trace. The theorem `both_orders` uses the additional classical quadratic classification hypothesis to select the order once before all inserted indices and gives the formula for the original complex mixed moment.

[StationaryPhase](StationaryPhase.md) evaluates the resulting candidate sum and supplies the uniform error in Lemma 6.1.
