### Uniform expansion and cancellation for the squared test in §10

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, “Evaluation of the two moments”, from the expansion of the local polynomial times T² through the replacement of c_q by c_Q.

The module works in the Hecke basis and uses the exact prime operators in `LocalSquare.lean`. In `Correction.Represented`, the finite set of indices and the coefficient bound are chosen before the instance or the input sequence. On addition, supports are united and coefficients at overlapping indices are added. Multiplication by a uniformly bounded scalar and both branches of the prime operator preserve the representation. The downward transition appears only when the prime divides the index. This keeps every index positive and supported at the permitted primes.

`Correction.act_transport` moves a scalar depending on an index through a prime operator when it is unchanged by multiplication by that prime. For a prime outside the previously inserted set, divisibility by any previously inserted prime is unchanged. Thus the surviving main factor passes through the next two prime operators. `Correction.simultaneous` constructs a single functional for each stage whose eigenvalue evaluation and whose evaluation on the sequence α(n)τ(n) are both verified.

`Sieve.local_expansion` applies both evaluations to the same coefficients. For a positive index supported at the test primes, the resulting main factor is zero unless the index is one. At one the factor is the density c_Q, including when test primes divide the conductor. The argument uses the Hecke relation and bypasses the local integral calculation. The logarithmic contribution at the test primes is a separate estimate.
