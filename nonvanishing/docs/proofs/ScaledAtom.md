# One divisor and sign in the dual sum

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §8 from the dual weight through the cancellation after `eq:newxy`, also used for §9. Lean namespace `QuadraticTwists.Scaled`.

* `normalized_eq` absorbs the full complex weight γ(u,v) into a coefficient of modulus at most one by multiplying by u√v/(8π). Clipping gives a bounded function on all indices. It agrees on the hyperbola, where both indices are positive.
* `signed_wave` and `weighted_leading` split off the constant oscillation exp(−iσπ/4) and the factor 8π/√(2π(K−1)). The lattice parameter is 2−K for σ = +1 and K for σ = −1. The remaining kernel contains the full product of fourth roots and 1/√v.
* `scaled_divide` proves the complementary divisor equals gD′. Consequently the two Mellin factors at (gA,gB) and (gC,gD′) multiply the corresponding bounded pair factors in `scaled_row`. The only arithmetic input here is `Factors` on the free primitive domain.
* `transpose_atoms` exchanges finite sums before taking any absolute value. `MobiusBox.dual_bound` applies once per separated tensor, with the entire hyperbola inside. The factor 1/g in its bound cancels the g in the total factor cost via `price_cancel`.

The conclusion `atom_bound` is valid for any two periods and any common upper scale l ≥ Q/g satisfying the two lattice length restrictions. Its analytic inputs are the two universal oscillatory estimates and the divisor bound at 2K. The scalar, the separation cost B and the dyadic and summation costs are explicit.
