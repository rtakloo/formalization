# The diagonal for squarefree monomials

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, evaluation of the second moment from the Hecke expansion to the matrices A and D. Lean namespace `QuadraticTwists.Arithmetic.Sieve`.

`SharpDiagonal.diag_eq_kernel` identifies the actual gcd-divisor sum, after multiplication by both character weights and removal of 4c_q, with the tensor kernel for **every** real logarithmic offset C. This identity uses no size restriction on the two support divisors.

* For a new eligible prime p, the character weight has square 1/p by conductor exclusion. The divisor-count factor of a coprime prime power p^k is k+1.
* A prime in just one monomial multiplies the remaining sum by 2/p and shifts C by −log(p)/2. A prime in both monomials splits the divisors of the gcd into those divisible by p and the rest. The first part contributes 1/p with no shift and the second contributes 3/p² with shift −log(p). This gives the diagonal entry (p+3)/p² of A and the coefficient 3/p² of D.
* `product_insert` accounts for a logarithm at the new prime and every possible previous prime. `expansion` matches the four bit pairs at each insertion by induction on the set of primes. The empty support contributes C.

`square_kernel` reinstates 4c_q and takes C = C_q. More generally, `shifted_square_kernel` inserts any positive index s coprime to both monomial indices, keeps the multiplier α(s)τ(s), and shifts C_q by −log(s)/2. Here α(s) denotes the Lean function `Sieve.alpha`, namely χ(s)/√s. This includes indices divisible by a prime of the conductor. The theorem for a fixed s does not itself combine the coefficients of a local test polynomial. No trace estimate or analytic hypothesis is needed for these identities.
