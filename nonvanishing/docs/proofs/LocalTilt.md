### Local second-order expansion for Lemma 10.1

R. Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, single-prime integral in the proof of Lemma 10.1 (TeX near line 2006).

`Typical.local_estimate` proves the absolute remainder estimate for every finite probability law supported on [−2,2] with mean zero and second moment one, all real p ≥ 2 and a with a² = 1/p, all unit complex phases z, and every real h with |h| ≤ 2. `Typical.local_bound` extracts the one-sided form for multiplication over primes.

Write b = Re z and v = p(2a−x)/(p−1). The real part of the local perturbation before inserting z is av. The identities |v| ≤ 8 and v+x = a(2+av) give an error of at most 116 |a|³ in the quadratic approximation to the squared modulus. For the exponential the proof uses Mathlib's `Real.exp_bound` up to argument one in absolute value and a direct bound up to four. The two expansions together give an absolute error at most (948 exp(4) + 10944) |a|³. The retained polynomial is
\[
1 + 4a^2 b + a(h-2b)x + a^2(h^2/2-2hb+1)x^2 .
\]
Averaging and substituting a² = 1/p yields the stated coefficient, including exact phase cancellation for h = 2. The calculation covers p = 2 and both signs of a. It is uniform in the finite law, as required for the discrete independent model. The pointwise proof precedes averaging and uses no distributional assumptions.
