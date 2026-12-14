# Finite van der Corput differencing

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §3, especially the two shift averages at lines 609–635 of the TeX source. The theorem `QuadraticTwists.Lattice.differencing` proves `Lattice.Differencing` with no external inputs.

Write S for the original weighted sum and extend f by zero off its finite support. The rectangle T of integer points in [0,X] × [0,Y] has at most N points. Each translate by −td for 0 ≤ t < H lies in T. The identity `Difference.average` expresses HS as a sum on T with w(p) outside the inner sum of translates. This is the only step requiring invariance of w. Cauchy–Schwarz and the modulus bound on w leave N times the sum of squares of the inner sums.

The expansion `cross_sum` takes absolute values only after the sum over points. Each pair of translates contributes the correlation at their difference, up to conjugation. For fixed t, the maps u ↦ t−u on u ≤ t and u ↦ u−t on u > t are separately injective into the range from 0 to H−1. Thus `row_bound` charges each absolute correlation at most twice in each row. The zero shift contributes at most N. Dividing by H²N² proves the claimed 2/H bound, also when H = 1, the support is empty, or d = 0.
