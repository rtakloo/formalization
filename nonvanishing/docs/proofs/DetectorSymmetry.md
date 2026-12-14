# The strict triangle in the detector's second moment

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14, equation (14.2), region $R_1$. Lean namespace `QuadraticTwists.Arithmetic.Joint`.

For $X>1$, logarithmic time $t(p)=\log p/\log X$ is injective on primes. The lemma `ordered_half` splits a symmetric double sum into two equal strict triangles and its diagonal. Applied to the first window $1/2<t(p)\le 1$, `tri_symmetry` gives exactly half the full square sum minus half its diagonal.

Mathlib's Dirichlet character norm bound gives $|w(p)|\le 1/p$ for the product of the two normalized character values. Since $0<2t(p)-1\le 1$ on the window, `triDiag_bound` bounds the absolute diagonal by the sum of $p^{-2}$ over its primes. They all exceed $\sqrt X$, so eventually avoid every fixed finite set. The Cauchy criterion applied to $\sum_{n\ge 1} n^{-2}$ proves `triDiag_limit`. Hence `tri_limit` removes the strict ordering at a cost tending to zero, with no assumption on cancellation between the two characters.
