### Uniform convergence for the finite Euler products in Lemma 11.1

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §11, comparison with ordinary counting.

`Transfer.local_product` applies a common summable bound b(j) = (2j+1)/2ʲ to the normalized even prime-power terms. Its series input at p is supplied by `Transfer.local_series` under the Hecke relation and the Ramanujan bound. For a truncation at exponents below j, `Majorant.estimate` bounds the absolute error by the corresponding tail of b, by first subtracting two finite sums and then passing to the limit. Both the full factor and its truncation have absolute value at most B = ∑ b(j).

`Majorant.products` multiplies one prime at a time. If C bounds the old products and e(j) bounds their difference, the new bound is BC and the new error is C times the tail of b plus B e(j). This tends to zero independently of the population and eigenform, for every fixed finite set P. The empty set has products one and error zero. No uniformity as P grows is claimed.

`Transfer.local_geometric` proves convergence of the corresponding scalar geometric products to `localZ P`. Reindexing the finite products as square-index tests is a separate finite identity.
