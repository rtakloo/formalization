# A choice of parameters in the proof of Lemma 10.1

In R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, the proof takes log Y = log K / R⁴ and degree ⌈R²⌉ with R = log log K. For the fixed positive excess in Lemma 10.1 the formal proof uses log Y = (log K)^(1−t) and d = ⌈4R⌉ for any fixed 0 < t < 1.

* `Typical.tilt_margin` uses log x = o(xᵗ) to bound 2d log Y by (1−2a)log K, including the rounding error. Thus `lengths` gives X²Y^(2d) ≤ K for X = Kᵃ with 0 < a < 1/3. This implies Y² ≤ K and permits a single orthogonality length. The threshold is independent of the conductor and excluded primes.
* `Typical.reciprocals` derives the reciprocal prime estimate from the two Mertens inputs in `Sieve.PrimeEstimates`. For A(x) = ∑_{p≤x} (log p)/p with |A(x)−log x| ≤ M, adding p raises log(A+M+1) by at most 1/p because the previous denominator is at least log p. Summation gives the lower bound. The upper bound uses 1/p ≤ −log(1−1/p) and the product estimate. Restricting to permitted primes gives a bound R+C for the whole sum and tR+2C for the tail beyond Y.
* The constants need only be uniform for fixed t and a. This choice by itself does not prove the finer statement following Lemma 10.1 for all arbitrarily slowly growing auxiliary functions.
