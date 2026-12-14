### Coefficients on the signed lattice in §§7 and 9

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, equations (7.1)–(7.3), Lemma 7.1 and the common period in §9. The Lean namespace is `QuadraticTwists.Scaled`.

`signedDatum` and `signed_coeff` convert a free, primitive positive row into the integer data for either simultaneous sign. Negating both A and B preserves AB and the coprimality of B and C. The normalized coefficient uses exactly the common period Q and modulus gC. The factorization works simultaneously for all cutoffs N, including rows on which the complete sum vanishes.

In `mixed_factors`, the residue expansion of `CommonPeriod.Datum.separated` has at most Q³ terms and a scalar Q². Thus Q⁵ is an admissible uniform cost for any pair of periods. In `square_factors`, `Poisson.full_separation` and pullback of the three independent variables give a scalar one and a bound of 4096 times 4 to the power ⌈4^(1/ε)⌉ times g Q^ε, for every ε > 0. The hypothesis `Primary` concerns only the local character data. `Scaled.primary` in `Primary.lean` proves it for every twist used by the paper.
