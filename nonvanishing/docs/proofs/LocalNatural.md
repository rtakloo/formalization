# Local tests under ordinary counting

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Corollary 1.5 and §11. [LocalNatural.lean](../../QuadraticTwists/LocalNatural.lean) uses the finite square-index approximation described in [Transfer](Transfer.md).

For a fixed truncation N, let $a_i$ be the Petersson weight multiplied by the positive part of the square-index observable. The absolute error in replacing the weighted sum of a test on any subfamily by the ordinary sum divided by the dimension is at most

$$
C\left(\sum_i|a_i-c|+|cd-1|\right)
\le C\left(\delta(F,N)+|cd-1|\right),
$$

where $|g_i|\le C$, $d$ is the dimension and $c=12/(K-1)$. The first inequality follows from the triangle inequality and $d>0$. The second follows from `raw_L1`. This is `raw_test` and it holds even for a varying subfamily or a zero test.

Theorem `natural_test` applies this estimate to the success set and to the full population. For a fixed real $\rho$, the cost in the difference between the first sum and $\rho$ times the second is eventually bounded by $(1+|\rho|)C$ times `Transfer.error N`. The error tends to zero as N tends to infinity, after taking the lower limit in weight at each N. The resulting bound compares the successful and full ordinary means. The local limiting law is a separate identification.
