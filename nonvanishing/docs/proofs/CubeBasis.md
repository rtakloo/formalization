# Uniform Hecke expansions on the local cube

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Corollary 1.5 and §11. [CubeBasis.lean](../../QuadraticTwists/CubeBasis.lean) extends the approximation argument in [TestApprox](TestApprox.md) to every point of the compact cube, so the same coefficients can be integrated against a candidate limiting measure.

For a finite set $P$ of primes and an integer $r>0$ supported on $P$, `basis_product` gives

$$
B_r(x)=\prod_{p\in P} U_{v_p(r)}(x_p/2),
$$

where $U_j$ denotes the classical Chebyshev polynomial of the second kind. In Lean, `Typical.U j x` already incorporates the factor of $1/2$ in this formula. The recurrence proves continuity, including at both endpoints. At an eigenform's coordinates, `basis_coords` identifies $B_r$ with its normalized Hecke eigenvalue. Strong induction uses the Hecke relation at $(p,m)$ to recover the value at $pm$ from the values at $p,m$ and, when $p$ divides $m$, at $m/p$. The normalized prime bound puts these coordinates in the cube.

The [model Hecke relation](ModelHecke.md) holds for arbitrary prime assignments. It makes finite expansions a real subalgebra, since every contracted index remains supported on $P$. The constant $B_1=1$ and the coordinate functions $B_p=x_p$ belong to it. By Mathlib's real Stone–Weierstrass theorem `ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints`, the subalgebra is uniformly dense. Thus `basis_approx` supplies a single finite expansion for each continuous test and positive tolerance, including for the empty set of primes. This step uses no arithmetic input or assumption on a limiting distribution.
