# First moment of the prime and semiprime detector

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §14, (14.1) and (14.6). See [DetectorMean.lean](../../QuadraticTwists/DetectorMean.lean).

Let $X=K^{3333/10000}$. Theorem `Joint.detector_mean_uniform` gives, for all sufficiently large weights and uniformly for positive test indices $s<X^{1/100}$,
$$
\left|\sum_i\omega_i\lambda_i(s)U_i\right|\le C K^{-3}.
$$
The input is the [Petersson identity](Petersson.md) in the project's normalization. The constant and the lower bound on the weight are independent of the twist. Since $X^{1/100}$ tends to infinity, `Joint.detector_mean` gives the limit zero for every fixed positive $s$.

The finite sum `detectorSum` applies the coefficients of $U$ to any sequence. Interchanging it with the harmonic mean produces precisely the trace at $(s,n)$. On each semiprime region, the logarithmic times $t,u$ satisfy $t+u\le2$ and $t\ge1/100$. Together with the prime cutoff this puts every contributing index in $[X^{1/100},X^2]$. Thus $n>s$ and $sn\le X^{2+1/100}\le K$. The diagonal vanishes. The uniform short trace estimate at $\eta=2$, $A=1$ bounds each remaining trace by a constant times $K^{-5}$.

Both coefficient profiles and the normalized characters are bounded by one in absolute value on the support. There are at most $2K$ prime candidates and $(2K)^2$ ordered pairs, so summing absolute errors costs at most $6K^2$. This establishes the first harmonic mean. The projected covariances and higher moment estimates are separate assertions.
