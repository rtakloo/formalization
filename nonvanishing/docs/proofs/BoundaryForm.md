# The tensor boundary estimate for smoothing

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, the diagonal estimate in the proof of (10.8). Lean namespace `QuadraticTwists.Squarefree`.

For any finite set of coordinates with real weights p ≥ 2, suppose |w| is bounded by the difference of the cutoffs at X and Y, where 1 ≤ Y ≤ X. Write ΔH = H(X) − H(Y).

* `energy_le` bounds the ordinary energy by ΔH, using |w|² ≤ |w|. This part only needs the pointwise bound.
* `marked_form` gives an exact identity for a single logarithmic coordinate. By sparsity the second divisor either equals the first or differs only at the marked bit. Flip symmetry pairs the two cross terms at the divisor m containing that bit. With weight W(m) = ∏_{p|m} 1/(p−1), the contribution is −W(m)w(m)(w(m)/(p−1) + 2 w(m/p)).
* `marked_form_le` bounds its absolute value by 3W(m)|w(m)|. The smaller divisor need not belong to the boundary. Only its unit bound is used.
* `logEnergy_le` sums first over primes dividing m. The logarithms add to log(index(m)), at most log X on the support. This gives the uniform bound 3 log X · ΔH.

The estimates allow signed profiles and include X = Y, p = 2 and the empty coordinate set. They concern only the finite tensor terms. The arithmetic remainder, the test primes and the asymptotic size of ΔH enter separately.
