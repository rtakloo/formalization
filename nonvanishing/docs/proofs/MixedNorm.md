# The common normalization for two fixed twists

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. Lean namespace `QuadraticTwists.Arithmetic.Sieve`.

The lemma `fixed_subpower` shows that a fixed twist has $\log q/\log K\to 0$ along every sequence with $K\to\infty$.

Let $P$ be a fixed finite prime set containing all conductor prime divisors. Then the excluded Euler product is $c=\prod_{p\in P}(1-1/p)>0$, including $c=1$ for the empty product. For $X=K^a$ with $a>0$, the theorem `normalizers` from [Residuals](../../QuadraticTwists/Residuals.lean) gives $c\log K/H\to 1/a$ under `PrimeEstimates` and a power bound on the conductor. Multiplication by $a$ and division into $c$ give $H/\log X\to c$. The proof of `fixed_factor_normalizer` uses positivity of $H$, $c$ and $\log K$ to justify the cancellation. This argument permits a varying conductor with the same excluded prime set.

For the first twist of a fixed pair, `common_normalizer` uses the constant conductor itself as the upper bound, with exponent zero. Equality of the two normalizers is a separate finite identity when the second conductor also has all its prime factors in $P$.
