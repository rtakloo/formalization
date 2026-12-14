# Reindexing the Poisson sum

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§7–9. Theorem `QuadraticTwists.Scaled.reindex` proves an exact finite identity for the scaled equation in Lemma 7.1, with any two periods of the same length Q. It accepts every complex weight F(v,c,a,b) and every natural upper cutoff N, including zero.

Each row consists of a divisor g of Q, a common sign, two positive pairs (A,B), (C,D′), and 1 ≤ v ≤ N. The constraints are AB + CD′ = (Q/g)²v, gcd(C,Q/g) = 1 and gcd(B,C) = 1. The map `restore` sends a row to v and (gC,±gA,±gB). The proof `index_inverse` recovers g from gcd(gC,Q) and D′ as (Q²v−ab)/(g·gC). Thus the parametrization has no extra multiplicity even for Q = 1 or C = 1.

For the converse, `covered` uses `Poisson.five_seven` to extract both multiples of g. Positive ab forces a common sign. The scaled support theorem gives the primitive condition and divisibility by C, and strict ab < Q²v gives D′ > 0 in `row_exists`. The map need only cover the nonzero Poisson coefficients. Mathlib's `Finset.sum_of_injOn` therefore proves the identity without any assumption of nonvanishing on the scaled domain.
