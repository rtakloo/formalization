# The short prime variance and product estimate for Lemma 10.1

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, the independent calculation after Fourier inversion. Lean namespace `QuadraticTwists.Typical`.

For a box B with X ≤ K, `support_model` verifies that all primes retained in B have size at most K. Their exclusion from the conductor gives α(p)² = 1/p in `support_alpha`. In a finite quadrature model, `Model.cross` applies independence to the pair of distinct primes. Thus `prime_variance_eq` obtains the exact variance ∑ 1/p over the retained primes p ≤ Y, with no restriction on Y². `prime_variance` enlarges this to the entire support.

`product_factor` factors the product of exp(hS) and the squared norm of the Fourier integrand, placing tilt h at p ≤ Y and zero elsewhere. Applying `local_estimate` and 1 + x ≤ exp(x), `factor_bound` uses the exact maximum of the coefficient of 1/p over the phase circle. For |h| ≤ 2 this is 5 + h²/2 − 2h. In particular it equals 3, 5 and 11 at h = 2, 0 and −2 respectively. The term containing the phase vanishes at h = 2.

In `product_bound_precise`, independence multiplies these bounds. The cubic errors cost at most exp(tiltConstant × ζ(3/2)) by the convergent real p-series, uniformly in the model, conductor, cutoff and frequency. The retained primes above Y have coefficient 5 for every h. `product_bound` gives the simpler bound with coefficient 3 for h = 2 or 11 otherwise on the whole support, and an extra 2 on the primes above Y. This step concerns the model. Its transfer to the harmonic average and the estimates for the sums of reciprocal primes are separate.
