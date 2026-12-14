# The mixed sharp insertion error

This is the error estimate for the two distinct twists in the mixed moment of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. It uses the mixed trace estimate (2.4) through `TraceBounds.equation_2_4`. The two twists are fixed as the weight $K$ tends to infinity. The trace constant and the starting weight may depend on both twists.

Take $0<a<1/3$, $X=K^a$ and a fixed $L\ge 1$. The correction sums the mixed trace error at indices $1\le r\le LX^2$, with the Hecke coefficients of two different sharp sequences and the given local insertion. The estimate applies to the indicated truncated sum. Checking that this range contains every Hecke output in an application, for instance by bounding the local indices by $L$, is a separate step.

* `mixedCorrection_eq` commutes the two finite sums and uses the [Hecke regrouping](Cost.md). Each sharp sequence has its own twist and the same support bound $X$.
* `mixed_insertion_bound` bounds the grouped coefficient at $r$ by a constant times $K^{4t}/\sqrt r$ for $t>0$. The two [sharp coefficient estimates](SharpGrowth.md) cost $K^{2t}$ together. The divisor bound and the harmonic sum account for the two remaining powers of $K^t$.
* `mixed_insertion_uniform` applies (2.4) once $LX^2\le Q^{-4/3}K^{2/3}$, which eventually holds for the fixed period $Q$. The weighted trace estimate contributes $K^{-1/3+t}\sqrt{LX^2}$. Choosing $t=(1/3-a)/6$ leaves $O(K^{-t})$ for the whole correction. Local insertion coefficients may vary provided $\sum_s |\gamma_s|\sqrt s$ is eventually bounded.
* `mixed_insertion` specializes to fixed local coefficients. In `mixed_insertion_normalized` the absolute error can only decrease on dividing by four times the product of the two normalizers, since each normalizer is at least one.

This controls the error term. Evaluating the mixed main term remains separate from this estimate.
