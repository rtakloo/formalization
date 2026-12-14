# Strict size detection at the projection length

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§10–11 and the two-twist argument of §§12–14. See [ClippedMiss.lean](../../QuadraticTwists/ClippedMiss.lean).

Theorem `Sieve.clipped_miss` fixes a positive truncation $j$ and $\varepsilon>0$. For a sequence with eventual positive root number and $\log q/\log K\to0$, it gives

$$
\mathbb E_{\mu_j}\left[|V|\,\mathbf 1_{\{|L|\le(\log K)^{-1/2-\varepsilon}\}}\right]\longrightarrow0.
$$

Here $V$ uses the projection length exponent $3333/10000$ and the primes up to $j$, and $\mu_j$ is the normalized clipped law at that truncation. The result is conditional on the same analytic inputs as [projection_remainder](../../QuadraticTwists/PairMoments.lean).

The subpower hypothesis permits a fixed conductor exponent compatible with the projection length. The individual moment estimates give a convergent upper bound on the sharp second moment. Domination by the harmonic probability transfers both smoothing bounds to $\mu_j$, with a constant that may depend on $j$. Apply [the absolute first moment estimate](AbsoluteLeakage.md) with margin $\varepsilon/2$. Once $\log K>1$,

$$
(\log K)^{-1/2-\varepsilon} < (\log K)^{-1/2-\varepsilon/2}.
$$

The failed event including its boundary therefore lies inside the event controlled by that estimate. This proves the strict detection statement without an assumption on atoms. The weight limit is taken at each fixed truncation. The claim does not estimate the mixed covariance of two twists.
