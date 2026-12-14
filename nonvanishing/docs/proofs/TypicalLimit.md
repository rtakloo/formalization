# Typical size of the smooth polynomial

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, Lemma 10.1. Namespace `QuadraticTwists.Arithmetic.Sieve`.

The input `Typical.UniformBoundsFor` supplies the two moments of the short prime sum and the polynomial tilt for each fixed cutoff and each auxiliary exponent 0 < t < 1. Theorem `typical_raw_aux` uses `Typical.tail_limit_for` and the local test bound 4^|P|. For any fixed ε > 0, setting t = min(ε/10, 1/2) allows this fixed local cost to be absorbed by (log K)^(ε−4t). The resulting exceptional mass tends to zero for the full locally tested polynomial at the threshold (log K)^(3/2+ε), before any division by the sharp normalizer.

Theorem `typical_raw_for` allows every fixed smooth compactly supported real cutoff w vanishing for arguments at least 1. A constant C ≥ 1 dominating its absolute value exists by compactness. The exact identity `raw_rescale` applies linearity to w/C and the factor C costs at most (log K)^(ε/2) eventually. Thus only cutoffs bounded by one occur in the input estimates.

For the sequence of tapers used in the smoothing argument, `typical_limit` takes T = 4^|P| (log K)^(1/2+5t). The normalizer bound H ≥ (log K)^(1−t) implies that violating the normalized threshold requires a raw violation with exponent 3/2+4t. Because 5t < ε, the product of T with (log K)^(−1/2−ε) tends to zero. This proves the typical-size condition in `Smoothing` for the normalized harmonic law. Its separate cost condition concerns the second moment of the difference.
