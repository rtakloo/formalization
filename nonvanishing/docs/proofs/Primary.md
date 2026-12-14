### Character decomposition for §7

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Lemma 7.1. The theorem `QuadraticTwists.Scaled.primary` supplies the inputs of `Scaled.square_factors` for any primitive Dirichlet character of order dividing two.

For g dividing Q, write g = 2^α m and Q/g = 2^β n by `conductor_split`. The odd factors m, n are coprime and m is squarefree. Mathlib's `ZMod.chineseRemainder` and `ZMod.prodEquivPi` supply compatible presentations of g and Q as products of residue rings. For the full conductor the three groups of factors correspond to n, 2^(α+β), and the individual primes of m. Ring equivalences preserve integral casts, so the decompositions used in the lift calculation agree on the generating residue classes.

The component characters are restrictions with all other coordinates set to one. They have norm at most one and square to one on units. `Local.prime_zero` proves vanishing on the zero residue in each field by projecting a hypothetical global unit back to that coordinate. `Local.reassemble` and `Local.decompose` prove the product formula by multiplying the coordinate inclusions. This also treats m = 1 by the empty product and Q = 1 without a separate nontriviality assumption. The module uses no external hypothesis on character factorization or on the shape of the conductor.
