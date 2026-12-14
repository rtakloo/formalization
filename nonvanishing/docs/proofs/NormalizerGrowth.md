# Lower growth of the sharp normalizer

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§10–12. Namespace `QuadraticTwists.Arithmetic.Sieve`.

For a fixed finite set P of primes, `lower_normalizer_excluding` proves the eventual bound

    H ≥ (log K)^(1−t)

for every fixed t > 0, every fixed a > 0 in X = K^a and any sequence K → ∞ with q ≤ M K^δ eventually, M > 0 and δ ≥ 0. Theorem `lower_normalizer` specializes to P empty while retaining all exclusions from q.

The only number theoretic input is `PrimeEstimates`, the two classical Mertens estimates used by the normalizer argument. The limit `normalizers` implies c log K/H ≤ 1/a+1 eventually. The reciprocal density bound in `HarmonicBox.estimate` gives 1/c ≤ D(1+log u), where u is the fixed exclusion budget plus log q. Theorem `budget_growth` bounds u by a constant times log K. The helper `absorb_moving_log` applies Mathlib's `isLittleO_log_rpow_atTop` to absorb (1/a+1)D(1+log u) into (log K)^t. The proof uses only positivity of the normalizer, with no assumption that q or u tends to infinity.
