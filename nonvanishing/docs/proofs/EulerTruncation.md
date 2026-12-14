# The local comparison in Lemma 11.1

For every fixed finite set $P$ of primes, [EulerTruncation.lean](../../QuadraticTwists/EulerTruncation.lean) proves `Transfer.lemma_11_1` of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §11. With $W=12/((K-1)\omega_f)$ and $W_P$ the product of the local densities,

$$
\sum_f \omega_f(W(f)-W_P(\mathbf t_f))^2
\ \longrightarrow\ \zeta(2)-\prod_{p\in P}(1-p^{-2})^{-1}.
$$

The series `Z` is $\sum_{m\ge0}1/(m+1)^2$. The [one-prime Hecke recurrence](LocalGeometric.md) and [product bound](LocalProduct.md) give uniform convergence of the Euler expansion in $f$ and $K$ with $P$ fixed. For each $j$ take the finite set of exponent vectors $0\le e_p<j$. The map to $\prod p^{e_p}-1$ is injective and its successor is the intended positive integer, including the empty product. Finite distributivity and coprime Hecke multiplication identify the product of the truncated factors with the square-index sum on this image. The squared coefficients sum to the corresponding truncated product of geometric series.

Thus `eulerExpansion` supplies the approximation premise of `lemma11_1`, including the common bound and the scalar limit. The remaining inputs are Hecke multiplication, Deligne's prime bound and the [transfer inputs](Transfer.md) for the full family. The ordinary counting proof of [Theorem 1.4](SingleDensity.md) also works with the initial segment of all squares. This separate calculation recovers the paper's particular finite-prime formula.
