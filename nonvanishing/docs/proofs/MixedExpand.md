# Expanding the local replacements

This is the finite two-variable product expansion in the mixed moment argument of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. A Boolean function on $S$ records the factors in one squarefree divisor. Its product of selected factors is `vol S m`. The operator `evolve` sums the local matrix coefficients over two such functions, evaluating the original function at the two divided arguments.

* `evolve_empty` is the identity. Each variable has only the empty selection and each empty product equals one.
* For $p\notin S$, `splitBits` gives an explicit bijection from a selection on $S\cup\{p\}$ to one bit and a selection on $S$. The product over the enlarged set splits at the same coordinate by the Mathlib equivalence `Finset.subtypeInsertEquivOption`.
* In `evolve_insert`, the two new bits give four terms. Neither bit selected leaves the arguments unchanged. Selecting exactly one divides its argument by $p$ and contributes $(1-\psi(p))/(p-1)$. Selecting both divides both arguments and contributes $((p-2)\psi(p)+1)/(p-1)^2$. This is precisely the action of `patch` on the previous sum.

The identities hold for arbitrary real-valued functions of the two arguments. The argument is finite and uses no analytic convergence or multiplicativity assumption.
