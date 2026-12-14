# Transfer of signed detector moments

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§12–17. This module isolates the argument passing from Hecke basis averages to continuous local conditions and fixed clipped laws.

For a signed statistic $Y_k$, assume an eventual upper bound on the harmonic first absolute moment and the limits $\mathbb E_k[\lambda_f(r)Y_k]\to z\mathbf1_{r=1}$ for every positive index supported on a fixed prime set $P$. The Petersson limit makes the harmonic average of $\lambda_f(r)(Y_k-z)$ tend to zero. Each finite linear combination has the same vanishing limit. The cost of replacing a continuous test by a uniform approximation is bounded by the tolerance times an eventual bound for $\mathbb E_k|Y_k-z|$. The latter is at most the original bound plus $2|z|$ since the harmonic mass tends to one.

The theorem `Joint.test_limit` transfers the limit $z$ to a normalized clipped law when $P$ contains all places of its fixed truncation. The theorem `Joint.test_continuous` gives $z$ times the product Sato–Tate integral of any continuous real test for the unnormalized harmonic average. This second statement requires positivity of the harmonic weights and uses no comparison with counting measure. Both results still require the individual Hecke limits and the absolute moment bound for the chosen statistic.
