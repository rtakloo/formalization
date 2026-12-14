# Direct summation of the two trace errors

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§8–9, TeX lines 1474–1495 and 1677–1725. See [DualFinal.lean](../../QuadraticTwists/DualFinal.lean).

For either trace, [Hyperbola](../../QuadraticTwists/Hyperbola.lean) and [MixedReduction](MixedReduction.md) express the dual sum as the diagonal test plus a sum of stationary remainders and a sum of stationary main terms. The latter two have the common test $\beta_{uv}$ on $uv\le R$. Only real tests are needed since the errors are real.

The lemma `sum_bound` accepts a bound $T$ on the tested main sum. If the diagonal summands are bounded by $AK^\varepsilon/K$ and the remainders by $BK^{-3/2+\varepsilon}q^2\sqrt v/u$, their total absolute cost is at most
$$
(A+BZ)K^{-1/3+\varepsilon}q^{2/3}\sqrt R,
\qquad Z=\sum_{u\ge1}u^{-3/2}.
$$
Indeed $\sum_{uv\le R}\sqrt v/u\le R^{3/2}Z$ and $q^{4/3}R\le K^{2/3}$ give an extra $K^{-1/2}$ in the second term. The diagonal uses $R/K\le K^{-1/3}q^{2/3}\sqrt R$. Testing against the actual signs by `Aggregate.duality` gives the weighted absolute sum after adding $T$.

* `equation_2_1` uses the uniform bounds in [Reduction](Reduction.md) and a `SquareMain` estimate for the exact [stationary sum](SaddleSum.md). The threshold and constant precede the twist, the weight, $R$ and the test. Both conditions in `TraceError.InRange` remain in force.
* `equation_2_4` uses `MixedMain` and [MixedCharacter](MixedCharacter.md) for an ordered fixed pair with $q_2<q_1$. Here $q=\mathrm{lcm}(q_1,q_2)$ enters the implied constant. The threshold includes $q^2\le K^{1/12}$, so that $q^2uv\le K^{3/4}$ for all pairs on the hyperbola. The diagonal uses the prefix bound with cost $q$ and the divisor estimate. The stationary remainder uses $q/\sqrt{q_1q_2}\le q$.
* `both_orders` invokes the primitive quadratic character classification at equal conductor and parity, then uses `MixedTrace.swap_conclusion` if needed. Equal twists are covered by `MixedReduction.square_fixed` applied to (2.1).

These deductions use the trace inputs, divisor bound and stationary expansion specified by their signatures. The two main sum estimates are separate arguments. There is no assumption of a packet representation in these deductions.
