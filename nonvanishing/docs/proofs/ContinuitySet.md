# Weighted continuity sets for Corollary 1.5

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §11, passage from continuous tests to local conditions.

`Transfer.continuity_set` allows varying finite populations with nonnegative weights and points in a compact metric space. For every continuous test the full sum must converge to its integral against a continuous strictly positive density $g$ with respect to a finite Borel measure $\mu$. For each nonnegative continuous test the event sum must have eventual lower bound $\rho$ times this integral, in the sense of `Moments.Lower`.

For measurable $B$ with $\mu(\partial B)=0$, `continuous_minorants` uses $\min(n\,d(x,B^c),1)$, or the constant one when $B$ is the whole space. These functions converge to the indicator away from the boundary. Dominated convergence applies after multiplication by $g$. The population limit is taken first for each fixed minorant. The lower estimate therefore passes to the event restricted to $B$ by nonnegativity of the weights. Applying the same argument to the full population on $B$ and its complement proves convergence of the restricted full mass to $\int_B g\,d\mu$. If $\mu(B^\circ)>0$, that integral is positive and `Moments.lower_ratio` gives the fraction bound $\rho$.

The two auxiliary estimates `lower_on_continuity_set` and `tendsto_on_continuity_set` require only a nonnegative density. Strict positivity enters in the denominator argument. No rate uniform over continuous tests or over the sets is used.
