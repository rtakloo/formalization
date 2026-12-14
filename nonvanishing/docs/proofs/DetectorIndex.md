# Prime and ordered semiprime support

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14, equation (14.6). Lean namespace `QuadraticTwists.Arithmetic.Joint.DetectorIndex`.

`Joint.UAt J D` evaluates the detector at twist D on the family of J. Taking D = J.D gives `Joint.U J` by definition. The active labels are the disjoint union of primes on the prescribed interval and ordered pairs of primes in the three specified regions. Their indices are p and pr. The expansions `detector_expansion` and `scalar_expansion` preserve every endpoint of the two original sums.

Unique factorization separates the primes from products of two primes, and the strict inequality of logarithmic times excludes the reversed order of a pair. Thus `injective` preserves multiplicity one. Every index is a positive integer at most X², giving the cardinality bound X² without estimating the number of primes. Each individual prime is at least X^(1/100), so every active index is coprime to s once 0 < s < X^(1/100). The character norm bound and the interval bounds on b₁ and b₂ bound all coefficients by one in absolute value.
