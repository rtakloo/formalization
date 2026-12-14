# The two pure detector identities in Lemma 14.1

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14. [DetectorLimits.lean](../../QuadraticTwists/DetectorLimits.lean) proves (14.1) and (14.2) at the value $\theta=3333/10000$ used in the joint argument, with the full variance constant from (14.5). For a fixed compatible pair and every fixed continuous real local test $G$,

$$
\mathbb E_K[G U_i]\to0,\qquad
\mathbb E_K[G U_i U_j]\to\mathbf1_{i=j} c\int G\,d\mu_{\rm ST}^{P}.
$$

Here $\mathbb E_K$ is the unnormalized harmonic sum. The same $U_i$ occur in the remaining detector estimates. The full lemma varies $\theta$ and also concerns $V_iU_j$ and a third absolute moment.

## Petersson calculation

[DetectorMean](DetectorMean.md) gives a uniform $O(K^{-3})$ bound against Hecke indices $1\le s<X^{1/100}$. The primes in either statistic are eventually larger than any fixed test index. [DetectorIndex](DetectorIndex.md) gives the ordered support with no repeated representation of a semiprime. [DetectorGram](DetectorGram.md) extracts the Petersson diagonal, while [DetectorSecond](DetectorSecond.md) shows that the difference from the indicated scalar diagonal is at most $K^{-8}$ for each fixed positive $s$ and all sufficiently large weights. No independence premise is needed.

## Prime prefixes

The argument uses a logarithmically weighted prefix divided by $\log x$. At equal twists, [DetectorDiagonal.lean](../../QuadraticTwists/DetectorDiagonal.lean) subtracts the fixed primes of the conductor from the Mertens sum, giving limit one. At distinct twists, write $\psi=\chi_1\chi_2$. The [logarithmic character sum](CharacterLog.md) is bounded. The [divisor identity](CharacterMangoldt.md) replaces it by $L(1,\psi)\sum_{n\le x}\psi(n)\Lambda(n)/n$ with bounded error. This uses the ordered-series tail $Q/y$ and a proved bound $\sum_{n\le x}\Lambda(n)\le3x$. [CharacterPowers](CharacterPowers.md) removes higher prime powers at bounded cost. Positivity of $L(1,\psi)$ follows from the same [Davenport input](MixedFourier.md) as Proposition 12.1. The distinct-twist prefix is therefore bounded before division by $\log x$.

## From prefixes to the variance

[WindowScale](WindowScale.md) rescales at $X^t$ uniformly on $0<a\le t\le b\le2$. [WindowParts](WindowParts.md) gives exact partial summation including the upper endpoint. [WindowIntegral](WindowIntegral.md) and [WindowEdge](WindowEdge.md) yield, for either choice at the lower endpoint and $k=0,1,2$,

$$
\sum_{t(p)\in J}\frac{\chi_i(p)\chi_j(p)}p\, t(p)^k
\longrightarrow \mathbf1_{i=j} \int_a^b t^{k-1}\,dt .
$$

The specific windows are in [DetectorWindow.lean](../../QuadraticTwists/DetectorWindow.lean) and the three limits in [WindowLimits.lean](../../QuadraticTwists/WindowLimits.lean). [DetectorSplit](DetectorSplit.md) separates the prime term and the three regions. [DetectorSymmetry](DetectorSymmetry.md) removes the repeated-prime diagonal before halving the square, with error bounded by a convergent series tail. [DetectorFactor](DetectorFactor.md) factors the remaining rectangles. In [DetectorVariance.lean](../../QuadraticTwists/DetectorVariance.lean), `scalar_limit` evaluates the expression at the exact endpoints and proves equality with `Projection.c`. [DetectorBound](DetectorBound.md) supplies the absolute first moment controls for passage to [continuous tests](DetectorTransfer.md).
