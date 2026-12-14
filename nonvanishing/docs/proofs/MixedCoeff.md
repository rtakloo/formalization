# Dirichlet convolution for the mixed diagonal

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§9 and 12. [MixedCoeff.lean](../../QuadraticTwists/MixedCoeff.lean) isolates the coefficient of the ordered value at one from the [mixed trace](MixedTrace.md).

For twists $X,Y$ put $\alpha_D(n)=\chi_D(n)/\sqrt n$ at positive integers. The finite sum
$$
C(n)=\sum_{u\mid n}\alpha_X(u)\alpha_Y(n/u)
$$
satisfies `mixedMain R n = 4 * Lproduct R * crossCoeff R.D₁ R.D₂ n` when $R$ has these twists. The equality follows by factoring the scalar out of the divisor sum. It requires no exchange of limits and sums.

Mathlib's `ArithmeticFunction.IsMultiplicative.mul` proves multiplicativity of $C$ from complete multiplicativity of each normalized character. At a prime $p$, split the divisor sum for $p^{k+1}$ into the term at $1$ and the terms with a factor $p$. Cancelling $p$ in the quotient yields
$$
C(p^{k+1})=\alpha_X(p) C(p^k)+\alpha_Y(p^{k+1}).
$$
Thus $C(1)=1$, $C(p)=a+b$ and $C(p^2)=a^2+ab+b^2$ for $a=\alpha_X(p)$ and $b=\alpha_Y(p)$. The formulas cover ramified primes and coincident local values.
