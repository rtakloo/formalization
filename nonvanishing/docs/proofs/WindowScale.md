# Uniform logarithmic prime sums on a detector window

[WindowScale](../../QuadraticTwists/WindowScale.lean) verifies a step in the partial summation for the prime windows in §14 of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*. The weights in [DetectorWindow](../../QuadraticTwists/DetectorWindow.lean) are $w(p)=\alpha_D(p)\alpha_E(p)$. They may change sign.

Write $L(x)=\sum_{p\le x}w(p)\log p$ with the sum over primes. Given the scalar limit $L(x)/\log x\to c$, `scaled_uniform` proves

$$
\frac{L(X^t)}{\log X}\longrightarrow ct
\quad\text{uniformly for }a\le t\le b,\qquad 0<a<b.
$$

Indeed $X^t\ge X^a\to\infty$, and the error is $t$ times the original error at $X^t$. It suffices to impose the scalar tolerance $\varepsilon/b$ throughout the tail. The scalar prime asymptotic remains a hypothesis of this theorem.

For $X>1$ and any $t\le2$, `scaled_eq` expresses the numerator divided by $\log X$ as the sum of $w(p)t(p)$ over primes $p\le X^2$ satisfying $t(p)\le t$, where $t(p)=\log p/\log X$. The proof checks both cutoff inequalities, including equality at the upper endpoint, directly from the natural number floor in `Sieve.primes`.
