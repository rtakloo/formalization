# Bounded von Mangoldt sums for the product character

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14, equation (14.2). See [CharacterMangoldt.lean](../../QuadraticTwists/CharacterMangoldt.lean). The argument uses the classical binomial coefficient proof of Chebyshev's bound and the divisor identity for the von Mangoldt function supplied by Mathlib's `ArithmeticFunction.vonMangoldt_sum`.

For a fixed pair of distinct twists write $\psi=\chi_1\chi_2$, let $Q$ be the common period, and put $S(y)=\sum_{n\le y}\psi(n)/n$. Complete multiplicativity and the exact finite reindexing `MixedSeries.divisor_sum` prove
$$
\sum_{n\le x}\frac{\psi(n)\log n}{n}
 = \sum_{d\le x}\frac{\psi(d)\Lambda(d)}d S(x/d).
$$
All sums use integer indices starting at one and retain the upper endpoint.

The auxiliary `chebyshev_bound` proves $\sum_{d\le x}\Lambda(d)\le3x$ for $x\ge1$. Write $n=a+b$ with $a=\lfloor n/2\rfloor$. The identity $\log(m!)=\sum_{d\le n}\Lambda(d)\lfloor m/d\rfloor$ holds for $m\le n$. Subtract the identities at $a,b$ from that at $n$. The floor differences are nonnegative and equal one for $b<d\le n$. The difference of the three logarithms is $\log\binom nb\le n\log2\le n$. Induction closes because $3b\le2n$ for $n\ge2$.

The [periodic tail estimate](MixedCharacter.md) gives $|S(x/d)-L(1,\psi)|\le Qd/x$. By the proved Chebyshev bound the total error in replacing $S$ by its limit is at most $3Q$. Combine the [bounded logarithmic sum](CharacterLog.md) with positivity of $L(1,\psi)$ from [the additive Davenport input](MixedFourier.md) to obtain a bound uniform over $x\ge1$. The constant may depend on the pair. The result includes prime powers.
