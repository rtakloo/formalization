# Normalization of the second mollified moment

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, second moment of the sharp mollifier. [QuadraticTilt.lean](../../QuadraticTwists/QuadraticTilt.lean) handles the change from a Petersson sum to the probability law used by [Mollifier](Mollifier.md).

Write $T$ for the sum of the harmonic weights, $W$ for the unnormalized harmonic second moment of the central value multiplied by the sharp mollifier and divided by $2H$, and $L$ for the moving main term
$$
L=\texttt{sizeRatio}\,\frac{\log(Kq)}{\log K}+\texttt{logRatio}.
$$
By [the fixed Gram estimate](../../QuadraticTwists/BothMeasures.lean) at indices $(1,1)$, $T\to1$. By [normalizers](../../QuadraticTwists/Residuals.lean), the two ratios tend to $1/a$ and $1$ for $X=K^a$. Under $q\le M K^\delta$, the middle factor is nonnegative and eventually bounded above by a sequence tending to $1+\delta$ by [conductor](../../QuadraticTwists/Density.lean). Thus $rL\to0$ for every $r\to0$ by squeezing the absolute values. This is `quadratic_main_vanish`. It allows $\log q/\log K$ to oscillate.

The identity in `Box.second_identity` gives, eventually,
$$
\texttt{errorTwo}=\frac{(W-L)-(T-1)L}{T}.
$$
Hence `quadratic_limit` deduces the normalized discrepancy tends to zero from $W-L\to0$. The hypotheses include the Petersson inputs, prime estimates, and positivity of weights. The asymptotic for $W$ is a separate input to this step. This argument concerns the harmonic law (`Transfer.tilted` at index 1).
