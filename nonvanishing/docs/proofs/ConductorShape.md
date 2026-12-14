# Odd and dyadic exponents of the conductor

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §7, decomposition of the primitive quadratic character in the proof of Lemma 7.1. Lean namespace `QuadraticTwists.Scaled`.

`no_half_step` takes a proper divisor d of the conductor q. Suppose e is a residue modulo q with 2e = d and e² = 0. Every element of the kernel of reduction on units from q to d has the form 1+dk and hence is (1+ek)². This is a square of a unit because the square is itself a unit. The defining identity χ² = 1 now trivializes χ on that kernel. Mathlib's `DirichletCharacter.factorsThrough_iff_ker_unitsMap` and the definition of the conductor as the least level through which χ factors give q ≤ d, a contradiction.

For `no_odd_square`, write q = p²r with p = 2m+1 an odd prime. Take d = pr and e = (m+1)pr. For `no_sixteen`, write q = 16r and take d = 8r and e = 4r. Each construction satisfies both identities exactly modulo q. This proves the needed bounds directly from the primitivity and order assumptions of `Arithmetic.Twist`, including the conductor-one case.
