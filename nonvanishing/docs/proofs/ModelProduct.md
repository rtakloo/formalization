### The finite independent model for Lemma 10.1

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, comparison of the tilted harmonic and independent expectations.

`Typical.quadrature` proves the existence of `Model K` for every real K ≥ 2. It uses the exact one-coordinate rule from `ChebyshevRule.lean` through degree ⌊K⌋ and the Hecke identities of `ModelHecke.lean`. There is no remaining quadrature hypothesis.

Use an independent copy of the rule at each prime up to K. Transport the Cartesian product to a finite ordinal by an equivalence. Finite distributivity proves normalization and factorization for every product of coordinate functions. Extending a product by factors equal to one proves the same for every subset, including the empty set. Taking a singleton proves the marginal formula.

For a positive integer r ≤ K every prime divisor participates, and each nonzero valuation k is at most r because r ≤ p^r. If r > 1 at least one factor therefore integrates to zero. At r = 1 the empty product has average one. The identity U₂(x/2) = x² − 1 gives variance one at every participating prime, even if its square exceeds K. Setting prime coordinates beyond K to zero preserves the bound two on the full sequence. Extending by the recurrence gives the Hecke relation at all positive indices, including products larger than K.

This finite model reproduces the particular orthogonality and independence data needed for the comparison. No equality of the whole discrete law with the continuous Sato–Tate measure is required.
