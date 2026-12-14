# Uniform absorption in the leading dual estimate

In §§8–9 of R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, the lattice estimate is summed over divisors and signs and then transferred through the Mellin factors. The theorem `Scaled.absorb` gives the final power of K in (2.1) and (2.4), uniformly in positive period parameter l and length R.

Set t = ε/16. The divisor input, now proved in `Arithmetic.Cost.divisorBound`, yields a single T = d·2ᵗ Kᵗ controlling τ(n) for n ≤ 2K. This also covers n = 0 by Lean's convention. The sum over g and the two multiplicity estimates cost T³. Each of the two Mellin logarithms, the two factors from `MobiusBox.dyadic_count`, and √log(2K) costs at most a constant times Kᵗ by `Real.log_le_rpow_div`. These eight factors give K^(ε/2). The separation cost B has a separate allowance A K^(ε/2). The denominator √(2π(K−1)) is at least √K for K ≥ 2, which converts K^(1/6) to K^(−1/3).

The final constant depends only on ε, the multiplicity and separation constants and the constant in the first derivative inequality. The threshold max(2, exp 2) works independently of all those data. The powers l^(2/3) and √R are unchanged.
