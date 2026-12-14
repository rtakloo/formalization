# Exact grouping of the sharp second-moment error

This module supplies the finite regrouping before the estimate labeled `eq:cost` in §10 of R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. The namespace is `Arithmetic.Sieve`.

* `sharpSeq` assigns the real character times the sharp coefficient to its positive integer index. Injectivity of `HarmonicBox.ix` prevents any multiplicity loss. The sequence is zero outside the exact length cutoff and inherits every pointwise bound for the original sharp coefficients.
* `sharpSeq_two` applies the one-variable pushforward twice to an arbitrary real kernel. The factors from the two square roots combine to 1/√(mn).
* `hecke_regroup` matches each ordered pair m,n ≤ X and common divisor b to its output r = s(m/b)(n/b) ≤ FX², retaining ((m,n),b) in the fibre. This is a bijection of finite index sets for any positive s ≤ F. It does not require the coefficients to be squarefree.
* `sharp_regroup_all` sums these identities over a finite set of multipliers with arbitrary real weights. `sharp_regroup` is the specialization s = F = 1. Both results give the exact `Cost.rawCorrection` after Hecke expansion. The separate identification of the Hecke expansion and the analytic bound on the grouped trace error are outside this module.
