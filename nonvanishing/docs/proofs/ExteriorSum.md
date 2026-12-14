# Summation of the exterior modes

The setting is Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §6, proof of Lemma 6.1. The argument uses the [finite truncation](FiniteTrace.md) of §5. In the namespace `QuadraticTwists.Frequency`, [Interior](../../QuadraticTwists/Interior.lean) defines the finite sum retaining only the triples $(c,a,b)$ with $0<ab<Q^2v$ and $c\mid Q^2v-ab$. It preserves the original modulus and scale cutoffs, the frequency filters and the complex packet at every retained index.

## Counting

Put $Z=Q^2v\le K$. The theorem `FiniteTrace.product_range` gives $0<ab<256Z$ for every retained frequency. The coordinates are integers, so each absolute value is at least one and at most $256K$. Theorem `kept_count` therefore bounds the number of frequencies in one box by $(515K)^2$. Multiplying the modulus and dyadic box counts from [Frequency](Frequency.md) proves `retained_count`, an upper bound of

$$
(\kappa+1)\,\text{boxConstant}^2\,515^2 K^6
$$

for the total number of packet evaluations at fixed $u,v$. The polynomial exponent here is deliberately coarse.

## Summation

The theorem `finite_to_interior` uses `FiniteTrace.dichotomy`. Every nonzero packet outside the candidate set has $ab\ge Z$, including equality, since a nonzero Poisson coefficient forces $c\mid Z-ab$. Thus a uniform bound $F$ for the exterior packets can be multiplied by the preceding count. No bound on the candidate packets enters this difference.

In [ExteriorSum](../../QuadraticTwists/ExteriorSum.lean), `ExteriorBound` is the internal single-packet estimate. Theorem `exterior_tail` invokes it at exponent $A+6$ to obtain $O(K^{-A})$ for the difference between `finite` and `interior` for any $A>0$, $0<\xi\le 1/20$, $2\xi<\eta$, and $Q^2v\le K^{1-\eta}$. The proof checks the scale hypotheses $0<C\le 4\pi K^{3/2}$ and $\sqrt{MN}\le K^3$ on every retained box. The constants are uniform over the two instances at the same weight, the periods, and positive $u,v$ in this range. [Transition.exterior_bound](Transition.md) proves the single-packet estimate.
