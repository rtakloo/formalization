# The first derivative estimate on consecutive integers

For the lattice argument of §3 in R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, `Lattice.firstDerivative` proves the universal input `∃ C, 1 ≤ C ∧ FirstDerivative C` with C = 11. The phase is in radians.

Write e(x) = exp(ix), u(x) = 1/(e(x)−1). For 0 ≤ x ≤ 1/8, Mathlib's exponential remainder estimate gives x/2 ≤ |e(x)−1| ≤ 2x. In particular |u(x)| ≤ 2/x for positive x. For 0 < x ≤ y ≤ 1/8,
`reciprocal_diff` bounds |u(y)−u(x)| by 2(y−x)/((x/2)(y/2)) = 8/x − 8/y. The bound telescopes directly.

For a nonempty interval [a,b], let f(m) = e(g(m)), δ(m) = g(m+1)−g(m) for m < b and δ(b) = λ. Mathlib's mean value theorem applied on each closed unit interval shows that the increments lie in [λ,1/8] and decrease weakly, including at the last step. With S(m) the sum of f over [a,m), the quantity S(m)−u(δ(m))f(m) changes by (u(δ(m))−u(δ(m+1)))f(m+1). Thus its modulus stays at most 8/δ(m). At m = b the correction and final term cost at most 2/λ + 1, giving the stated 11/λ bound. This includes the singleton case. The empty interval is handled directly.
