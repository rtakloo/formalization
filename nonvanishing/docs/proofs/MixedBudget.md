# Uniform cost of the local corrections

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. Lean namespace `QuadraticTwists.MixedSeries`.

For $p\ge 1$ the local factor $1+144(1000/p^2)(1+\log p)$ is at least one. Applying $\log u\le u-1$ at $u=\sqrt p$ gives $1+\log p\le 2\sqrt p$. The theorem `charge_le_exp` bounds the factor by $\exp(288000 p^{-3/2})$.

The theorem `budget_bound` bounds every finite product over distinct primes by $\exp(288000\sum_{n\ge 1} n^{-3/2})$. This includes the empty product. Mathlib's `Real.summable_one_div_nat_rpow` gives convergence of the majorant, whose Lean term at zero is zero. The constant is deliberately coarse and independent of both the primes and the cutoff.
