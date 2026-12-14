# The exceptional probability tends to zero

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, end of the proof of Lemma 10.1. See [TiltTail.lean](../../QuadraticTwists/TiltTail.lean).

Let $R=\log\log K$ and fix $0<t<1$. The event is $|M_w|>\exp((3/2+4t)R)$, before multiplication by the local factor. For the harmonic law, the total unnormalized mass tends to one by the Petersson Gram estimate at $(1,1)$, hence eventually exceeds $1/2$. Every nonnegative normalized expectation is then at most twice its Petersson sum. This is applied to the [two moment bounds](TiltBounds.md).

The [finite Markov estimate](../../QuadraticTwists/TiltMarkov.lean) with cutoff $tR$ on the prime sum gives the probability bound
$$
\frac{2CR}{(tR)^2}+\frac{2C\exp((3+2t)R)}{\exp((3+4t)R)}
=\frac{2C}{t^2R}+2C\exp(-2tR).
$$
Both terms vanish as $K\to\infty$. The theorem `tail_limit_for` uses the fixed tolerance $t$ and allows the polynomial degree and prime sum to vary as in `UniformBoundsFor`. The profile can be any function satisfying the moment estimates. The specialization `tail_limit` handles the tapers used in smoothing. The argument here does not yield a bound uniform as $t\downarrow0$.
