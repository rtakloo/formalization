# Summation of the saddle error

Source. Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Lemma 6.1 and its proof (TeX lines 1126–1320), followed by the normalization in §8. Namespace `QuadraticTwists.SaddleSum`. Here cQ is the period, Z = Q²v, x = ab, y = Z−x, d denotes Δ, and A = Q/√(qᵢqⱼ).

## Finite summation

- `candidates` is the finite set of all triples (c,a,b) with c positive, 0 < ab < Z and c dividing Z−ab. The frequencies are signed integers. `mem_candidates` verifies completeness, even for Z = 1. `forced_candidate` derives divisibility from the Poisson coefficient.
- For g dividing Q, T = Z/g² is an integer. When g divides both frequencies, n = x/g² lies in [1,T). `recover` and `multiplicity` prove the bound 2τ(n)τ(Z−g²n) by encoding the sign and the two positive divisor pairs (|a|/g,|b|/g) and (c,y/c). `scale` gives g/(xy)^(1/4) = 1/(n(T−n))^(1/4). A nonzero coefficient has these divisibilities for g = gcd(c,Q) by `Poisson.five_seven`.
- With U bounding τ through Z, `weighted` gives ∑ |cQ P|/(xy)^(1/4) ≤ 4 A U³ √Z on any subset of candidates, using `Saddle.endpoint_sum`. `uniform_weighted` inserts the classical `Arithmetic.Cost.DivisorBound`. In `uniform_difference` the per-tuple allowance spends ε/2 and the three divisor estimates each spend ε/6.
- `main_bound` proves C A K^(−1/2+ε) √Z for the finite main term using the primitive character data, divisor estimate and classical Mellin contour shift. It does not require the dyadic hypotheses.

## Fourier deductions and open obligations

`internal` combines the short angular error, inversion at ν/Δ, radial Gaussian replacement and the two tails. `angular_cost` uses K ≤ BΔ, K/2 ≤ ν ≤ K and a Lipschitz bound B to estimate the angular cost by (12B² + 6B³) C/(Δ K²). `principal_error` combines the signs, phase, geometric prefactor and relative cost. `assembled` sums over the retained scales of each tuple, absorbing H(1+log K)²+2 into a constant times K^(ε/2).

`summed_remainder` gives the difference from the finite main term, including both Mellin weights and 1/√(2πν). `entry_bound` restores 4χ(u)/√u, the 2π phase and the divisor √(uv), giving the shape of `Aggregate.Estimates.error`. The extra factor A equals one for the individual period.

The existence of `Expansion` for the original integral remains open. The dyadic partition and the initial modulus and scale truncation are proved in [Dyadic](Dyadic.md) and [FiniteWindow](FiniteWindow.md). [Reduction](Reduction.md) records the remaining exterior bound, costs of extending candidates, and local Fourier and inversion estimates.
