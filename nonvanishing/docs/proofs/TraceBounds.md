# From the signed lattice to the trace bounds

The reference is Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, 13 December 2026, Theorem 2.1, Lemmas 2.2, 3.1, 6.1 and 7.1. See [TraceBounds.lean](../../QuadraticTwists/TraceBounds.lean) for the endpoint statements and [Inspect.lean](../../Inspect.lean) for the types of their inputs.

## What is proved

| Result | Lean theorem in `Arithmetic.TraceBounds` | Ranges and constants |
|---|---|---|
| (2.1) | `equation_2_1` | For each η, ε positive, uniformly for positive sign, $R\ge 1$, $q^2R\le K^{1-\eta}$ and $q^{4/3}R\le K^{2/3}$. The absolute error summed with $1/\sqrt r$ is $O_{\eta,\varepsilon}(K^{-1/3+\varepsilon}q^{2/3}\sqrt R)$. |
| (2.2) | `equation_2_2` | For $qr\le K^{1-\eta}$ the [first moment](FirstMoment.md) has main term $2\chi(r)/\sqrt r$ with arbitrary power saving. |
| (2.3) | `equation_2_3` | For $q^2r\le K^{1-\eta}$ the [pointwise estimate](StationaryPhase.md) is $O_{\eta,\varepsilon}(K^{-1/2+\varepsilon}q\sqrt r)$. |
| (2.4) | `equation_2_4` and `equation_2_4_square` | For each fixed pair and $1\le R\le Q^{-4/3}K^{2/3}$, with $Q$ the least common multiple, the bound is $O_{D_1,D_2,\varepsilon}(K^{-1/3+\varepsilon}\sqrt R)$. The second version works for any larger period as well. |

[TraceError.lean](../../QuadraticTwists/TraceError.lean) defines the diagonal subtractions and the two ranges. The quantifier on the starting weight precedes the population and insertion length. For the mixed bound it follows the choice of the two twists. Only the general inputs listed in [External](../External.md) enter the trace endpoints. The classical divisor estimate, both exponential sum estimates and the arithmetic of the characters are proved inside the project.

## Proof of the leading estimate

1. [Scaled](../../QuadraticTwists/Scaled.lean) represents the signs with a Boolean and puts $c=gC$, $a=\pm gA$, $b=\pm gB$. [Support](ScaledSupport.md) uses both Poisson congruences. [ScaledIndex](ScaledIndex.md) proves a bijection onto the contributing frequencies up to terms of coefficient zero. In particular $y=Q^2v-ab=g^2CD'$ and $d=y/c=gD'$, with $(B,C)=(C,Q/g)=1$. The proof never cancels $g$ modulo $C$.
2. The [conductor restrictions](ConductorShape.md), [factorization](ConductorSplit.md) and [CRT construction](Primary.md) specialize the finite character calculation to the actual twist. [FiniteBounds](../../QuadraticTwists/FiniteBounds.lean) states Lemma 7.1 on the full signed integer domain. [ScaledCoeff](ScaledCoeff.md) gives simultaneous bounded tensors for all positive cutoffs. In the square case the sum of coefficient norms costs at most $4096\cdot4^{\lceil4^{1/t}\rceil}gQ^t$ for any $t>0$. In the fixed mixed case the cost is at most $Q^5$. The case $Q=1$ includes empty products.
3. [ScaledTransfer](../../QuadraticTwists/ScaledTransfer.lean) moves the whole hyperbola sum through the [Mellin integral](SaddleMellin.md) at a common weight. It retains the phases and permits any complex test bounded by $8\pi/(u\sqrt v)$. There is no separability requirement on that test. [ScaledBound](../../QuadraticTwists/ScaledBound.lean) interchanges the finite sums before estimating them.
4. [ScaledAtom](ScaledAtom.md) identifies the two phases with the parameters $K$ and $2-K$ and removes a unit complex factor. [MobiusBox](MobiusBox.md) supplies the factor $1/g$ cancelling the cost from step 2. The [lattice estimate](Lattice.md) uses the proved [differencing inequality](Differencing.md) and [first derivative estimate](FirstDerivative.md). All divisor bounds follow from [DivisorGrowth](DivisorGrowth.md).
5. [ScaledCost](ScaledCost.md) absorbs the two signs, the divisor count, the two pair multiplicities and all logarithms. The factor $K^{1/6}/\sqrt{2\pi(K-1)}$ gives the power $K^{-1/3}$. [LeadingSums](../../QuadraticTwists/LeadingSums.lean) spends $t=\varepsilon/2$ on the square character cost and uses $Q\le K$. For a fixed pair it waits until $Q^2\le K^{1/12}$.
6. [DualFinal](DualFinal.md) adds the diagonal and stationary errors to the tested leading sum and applies duality to recover the sum of absolute values. [CharacterUnique](CharacterUnique.md) uses [UnitGeneration](UnitGeneration.md) to justify the conductor ordering. The older `Separated` and `Packets` interfaces are sufficient conditions for a different proof. The new proof bypasses them, without asserting those representations.

The estimates involving two different coordinate periods in §20 do not follow from this fixed-pair argument.
