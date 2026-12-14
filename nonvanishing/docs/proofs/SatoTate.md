# Explicit Sato–Tate measure

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§10–11 and Corollary 1.5. Lean namespace `QuadraticTwists.Arithmetic.Transfer`.

`satoTate` pushes (2/π) sin²(t) dt on (0,π] forward under t ↦ 2 cos t. The omitted endpoint has Lebesgue measure zero. `satoTate_integral` gives this change of variables for every continuous real function on [−2,2].

`st_product` uses [the Chebyshev recurrence](ChebyshevRule.md) in the form sin(t) Uₘ(2 cos t) = sin((m+1)t). Thus the weighted product of Uₘ and Uₙ is the difference of cosines of frequencies m−n and m+n+2 divided by π. This identity includes both endpoints. Mathlib's interval substitution and cosine integral give zero for every nonzero integer frequency and π for frequency zero. Consequently `satoTate_ortho` proves orthonormality, and m=n=0 gives `satoTate_probability`.

`satoTate_density` and `satoTate_density_mass` specialize the [local moment calculation](CubeEuler.md) to this explicit base measure. The weighted moments and total mass one require no external orthogonality hypothesis.
