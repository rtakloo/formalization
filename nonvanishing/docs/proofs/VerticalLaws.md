# Harmonic and ordinary vertical laws

For Corollary 1.5 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, these results establish the two full-family continuous test limits used by [the continuity set argument](ContinuitySet.md). The finite set $P$ of primes and continuous real test $G$ on $[-2,2]^P$ are fixed throughout. The one-coordinate input is a probability law $\mu$ on $[-2,2]$ with the orthogonality relations for the normalized Sato–Tate polynomials.

* `Arithmetic.Transfer.harmonic_vertical` uses Petersson at indices $1,r$ and $\lambda_f(1)=1$. For the product law $\mu^P$ the integral of the corresponding basis function equals the same limit $\mathbf{1}_{r=1}$. The harmonic weights need no further normalization.
* `Arithmetic.Transfer.ordinary_vertical` uses the [ordinary trace](VerticalTrace.md) at every positive supported index. The [product of Euler densities](CubeLaw.md) gives exactly the same moments, namely $1/\sqrt r$ at squares and zero otherwise. Each form has weight $1/d$.

Both proofs use the [continuous extension](VerticalLimit.md) after matching these moments. They need no hypothesis on the conductor or root number. The estimates on the forms satisfying the central value threshold enter separately.
