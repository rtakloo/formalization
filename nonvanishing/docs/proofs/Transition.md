# Removing the transition and the exterior spectrum

In the proof of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §6, the short radial transform can meet the positive-cosine cutoff only when $C^2-4AB>0$. The Lean argument in [Transition](../../QuadraticTwists/Transition.lean) removes the closed region $C^2\le 4AB$ directly on the log plane, before the short Fourier interval is chosen. The arithmetic criterion uses the positive scale factors in [FiniteTrace](FiniteTrace.md), so equality $ab=Q^2v$ is included.

With $p=(x,y)$, write $m=(x+y)/2$. For
$$
\Phi=C\sin(t)e^m-Ae^x-Be^y-\nu t
$$
the derivative along $(1,1)$ is $\Phi+\nu t$. All higher derivatives along this direction are identical. The arithmetic–geometric mean inequality gives $|Ae^x+Be^y|\ge C e^m$. On the fixed support $e^m\ge1/2$, so the absolute derivative is at least $C\cos^2(t)/4$.

- For $|C\cos t|\ge K/16$ the bound $C\le4\pi K^{3/2}$ gives $\sqrt K/(4096\pi)$. [RadialDecay](RadialDecay.md) proves rapid decay by repeated directional integration by parts.
- The complementary cutoff vanishes at $|C\cos t|\ge K/8$. At fixed p the angular derivative is bounded away from zero on its support. [AngleDecay](AngleDecay.md) proves the corresponding periodic integration-by-parts bound, including cancellation of the boundary terms at integer order.

`Transition.weighted`, `split` and `combine` justify using the two orders of integration. A common compact square and the zeroth amplitude bound give a uniform integral bound in p. The factor $\sqrt{MN}/(2\pi)$ costs at most $K^3$, so the proof takes three extra powers of decay. [ExteriorSum](ExteriorSum.md) accounts for all the retained tuples. The applications use `Frequency.Radial.direct` and `Frequency.Directions.direct`, both proved in Lean. See [StationaryPhase](StationaryPhase.md) for the final result.
