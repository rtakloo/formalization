# Continuous local tests and the finite transfer observable

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Corollary 1.5 and the passages to continuous tests in §§10–11. Lean namespace `QuadraticTwists.Arithmetic.Transfer`.

`Approximable P g` places the support and coefficients of a finite Hecke expansion after the tolerance and before every population and basis index. Hence one expansion approximates all the evaluations of g simultaneously. The local coordinate map `coords` has values in the compact cube by the supplied normalized prime bound.

`testAlgebra` consists of continuous real functions on a compact parameter space whose pullbacks admit exact Hecke expansions supported at P. The full Hecke product law proves multiplicative closure, including repeated primes. The real Stone–Weierstrass theorem in Mathlib, `ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints`, now proves `approximate_pullback` whenever the algebra separates points. The coordinate projections meet this criterion on the local cube. Thus `approximate_cube` also handles the empty set of primes and real tests of either sign.

For `approximate_joint`, enlarge the compact space by a closed interval containing the transfer observable at a fixed length N. The local coordinates and this extra coordinate all have finite expansions supported on the union of P and the primes up to N. They separate points of the product space, even if the sets of primes overlap. Specializing to G(x) times the positive part of the last coordinate gives `approximate_clip`. No limiting measure or equidistribution assertion enters these uniform approximation statements.
