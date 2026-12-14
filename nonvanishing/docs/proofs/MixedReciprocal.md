# Reciprocal identity at one

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. Lean namespace `QuadraticTwists.Arithmetic.MixedInput`.

Write m=μψ and S(x)=∑_{a≤x}m(a)/a. The finite sum of m(a)ψ(b)/(ab) over ab≤x is one for x≥1. Indeed ψ is completely multiplicative, and the Möbius divisor sum is zero away from one. The proof uses Mathlib's `ArithmeticFunction.coe_moebius_mul_coe_zeta` and `MixedSeries.divisor_sum`.

For fixed 1≤y≤x, sum first over b when a≤x/y. Replacing the inner sum by L costs at most Q/y, since the error in each term is at most Q/x by [the translated interval bound](MixedCharacter.md). The remaining portion equals

    ∑_{b≤y} ψ(b)/b · (S(x/b)−S(x/y)).

If S converges to V, this finite sum goes to zero as x grows. Thus |1−VL| ≤ Q/y for every y≥1. Letting y grow gives `inverse_limit`, including nonvanishing. All rearrangements involve finite sums.
