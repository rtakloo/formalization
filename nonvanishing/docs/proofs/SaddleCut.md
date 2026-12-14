# Recovery of the partition at the stationary point

The final dyadic argument of Lemma 6.1 in Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, uses the stationary values M★, N★ of the two original variables. The Lean namespace is `QuadraticTwists.SaddleCut`. No additional external theorem enters here.

Fix a candidate (c,a,b) with 0 < ab < Z = Q²v and c dividing Z−ab. `positive`, `balance` and `product` prove positivity, M★|a| = N★|b|, and M★N★ = (νcQ/(4π√(Z−ab)))². The proof uses the absolute ratio identities of [SaddleMellin](SaddleMellin.md), so both signs occur.

Suppose the explicit [dyadic box](Dyadic.md) of scales M,N is nonzero at (M★,N★). Then M★/2 < M < 2M★ with the analogous bounds on N. Consequently

- `lower` gives 2C ≥ K−1, with C = 4π√(vMN)/c. This suffices for the strict lower angular cutoff.
- `frequencies` proves that the absolute scaled frequencies |A|,|B| have ratio between 1/4 and 4. They have positive product and 4AB ≤ C². In particular their maximum is less than 8C. Also |a|, |b| ≤ Z ≤ K ≤ 8C if K ≥ 6, so even the finite integer square in [Frequency](Frequency.md) contains the pair.
- `retain` puts the modulus, box, and frequency pair in their respective finite windows whenever M,N < K Q K^ξ, K ≥ 6, Z ≤ K and ξ ≤ 1/20.

The sum of the dyadic weights over `CandidateSum.boxes` is in [0,1] by nonnegativity and the full partition of unity. Theorem `recover` proves it is exactly 1 if both M★, N★ are at most K Q K^ξ/2. Equality at this threshold is allowed by the strict support of a nonzero cutoff. The argument for larger coordinates requires a separate decay estimate on the Mellin weights.
