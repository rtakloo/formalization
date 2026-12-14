# Exact transport of the mixed moment

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§9 and 12. [MixedTransport.lean](../../QuadraticTwists/MixedTransport.lean) connects the local expansion with the two different sharp mollifier sequences.

Assume both forbidden sets equal $P$. At any common positive length exponent the two boxes $A,B$ have the same prime support, cutoff and normalizer $H$. Lean proves equality of normalizers by expressing them as a function of that support and the common cutoff. The character values stay attached to their respective twists.

Let $\lambda(r)T_XT_Y=\sum_{s\in S}\gamma_s\lambda(s)$ with $s$ supported on $P$ and $s\le L$. For box indices $m,n$, the Hecke relation contracts each common divisor $b$ to $t=(m/b)(n/b)$. The index $s$ is coprime to $t$ because the box primes avoid $P$. Consequently the trace at $st$ has main term $4L_{XY} C(s)C(t)$ by [multiplicativity](MixedCoeff.md). Here $L_{XY}$ denotes the ordered value at one. The signed error at $st$ is kept exactly.

The main sum can now be indexed on $A$ in both variables. Its resulting double sum is `crossRaw R A`. For the error, `MixedTransport.sharp_two` pushes the two separate sharp sequences to positive integers, and `hecke_regroup` collects all terms at each output index. The result is
$$
\operatorname{mean}(\lambda(r)V_XV_Y)
=\frac{4L_{XY}\bigl(\sum_{s\in S}\gamma_s C(s)\bigr)\operatorname{crossRaw}
 +\operatorname{mixedCorrection}}{4H^2}.
$$
This is `mixed_transport`, a finite identity under the Hecke relation. [Local cancellation](MixedLocal.md) determines the scalar for a fixed pair of twists. [MixedCost](MixedCost.md) treats the error estimate separately.
