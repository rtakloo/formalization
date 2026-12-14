# From fixed Hecke tests to normalized clipped harmonic averages

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§10–12. This is the finite square-index variant of the measure comparison from `Transfer.lean`. Lean namespace `QuadraticTwists.Arithmetic.Transfer`.

`clip_limit` fixes a positive N. Suppose the unnormalized Petersson averages of |Y| are eventually bounded by A, and the averages against Y of every finite Hecke expansion supported on the primes in `places N` tend to zero. The theorem concludes that the average of Y for the probability law `tilted` also tends to zero.

The argument uses the exact scaling identity for the current total mass of the positive part. By `clip_deviation`, a uniform error δ in replacing that positive part by a fixed polynomial costs at most δ times the unnormalized average of |Y|. Given ε > 0, `clip_limit_of_approx` uses δ = ε/(4(|A|+1)). The polynomial contribution is eventually smaller than ε/4 in absolute value. Hence the numerator is eventually smaller than ε/2. By `total_adequate` the actual normalizing denominator eventually exceeds 1/2. The proof needs neither convergence of this denominator nor a pointwise bound on Y.

The approximation used in `clip_limit` comes from `ClipPolynomial.lean` with the Hecke and Ramanujan inputs. The finite support and coefficients are chosen before passing to the limit in the population. No uniformity in N is asserted.
