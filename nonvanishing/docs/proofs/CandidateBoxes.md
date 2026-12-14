# Reassembling the candidate boxes of Lemma 6.1

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §6, especially the angular cutoff and the final recovery of the stationary weights.

[CandidateBoxes.build](../../QuadraticTwists/CandidateBoxes.lean) gives `SaddleSum.Boxes` for the [finite sum of cut transforms](CandidateSum.md) at a fixed triple with two hypotheses.

- On each retained dyadic pair, `Local` accepts either a `SaddleSum.Piece` whose integral and stationary weight equal the prescribed values, or a vanishing stationary weight and an integral of modulus at most $E/(1+n)$. Here $n$ counts all retained scale pairs at the tuple and $E$ is the tuple allowance with constant `unitCost B`.
- The error in replacing the full stationary weight by the sum of the prescribed dyadic weights, after applying the principal factor, must be at most $E$.

The general theorem `assemble` enumerates the active subset using a bijection with a finite ordinal. The complementary sum has norm at most $nE/(1+n)\le E$, including $n=0$. Its stationary weights vanish, so the principal term in the partition estimate is unchanged. The active count is bounded by the full count.

A fixed power saving suffices for the inactive alternative. For $x=ab$ and $y=Z-ab$ both positive, $(xy)^{1/4}\le\sqrt Z$. Consequently `allowance_lower` gives $E\ge U/K^2$, where $U$ is `unitCost B`. With $H$ equal to `CandidateSum.bound`, $1+n\le(1+H)K^2$. Thus `inactive` verifies the required inequality from $|I|\le C K^{-5}$ as soon as $K\ge C(1+H)/U$.

These deductions do not assume that every retained scale pair supports a saddle. The local Fourier data and decay bounds must still be proved for the actual pieces.
