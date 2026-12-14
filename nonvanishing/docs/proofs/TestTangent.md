# Weighted tangent for Corollary 1.5

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, the local inequality, and §11, the completion of Corollary 1.5.

The theorem `Sieve.test_tangent` compares the harmonic mass on the success event against the full harmonic mass with the same test. The test may depend on the row and need not have a limiting mean. The two centered moment errors and the missed absolute first moment must tend to zero at every interior length.

Write $A=(1-2\delta)/3$. For $0<a<a'<A$ take the mollifier at length exponent $a'$ and the tangent multiplier $r=a/(a+1+\delta)$. The normalized second main term $E$ eventually satisfies $rE\le 1$ by `centered_upper`, using the strict margin between $a$ and $a'$. On the event the basic inequality is $2rV-r^2V^2\le1$. On its complement the missed term is bounded by $2rC|V|$, where $0\le f\le C$ is the test. After centering at $1$ and $E$, summing leaves a lower bound of $r$ times the full mass, up to terms tending to zero.

The full mass is eventually at most $2|C|$ by the fixed-index Petersson estimate. Thus replacing $r$ by $\rho_\delta=(1-2\delta)/(4+\delta)$ costs at most $2|C|\,|r-\rho_\delta|$. This tends to zero as $a$ approaches $A$ from below after the weight limit. No division by the test mean occurs.
