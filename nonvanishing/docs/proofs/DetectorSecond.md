# Second detector moment at a fixed Hecke test

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14, reduction of equation (14.2) to scalar prime sums. Lean namespace `QuadraticTwists.Arithmetic.Joint`.

For any fixed positive Hecke index s, `detector_second_bound` gives a threshold above which the harmonic mean of λ(s) U_D U_E differs from the indicator of s=1 times `scalar J D E` by at most K⁻⁸. The same threshold works for all twists D and E. Here `scalar` adds the prime and ordered semiprime sums of α_D(n) α_E(n) times the square of b₁ or b₂ on the corresponding region.

The [Gram estimate](DetectorGram.md) costs K⁻¹² per pair of labels. By [the support calculation](DetectorIndex.md), each coefficient has absolute value at most one and the number of label pairs is at most X⁴ ≤ K⁴. Equality of the two integer indices forces equal labels. Thus the diagonal collapses exactly to the stated scalar sums. `detector_second` gives the vanishing error along every sequence of weights tending to infinity, allowing the two twists to vary with the weight.

The hypotheses are the Petersson inputs and Hecke relations. Identifying the scalar limits with c for equal twists and zero for distinct fixed twists requires the separate prime-distribution argument of §14.
