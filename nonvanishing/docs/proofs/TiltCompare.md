# Petersson comparison for the tilted second moment

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §10, proof of Lemma 10.1, TeX lines 1958–1987. See [TiltCompare.lean](../../QuadraticTwists/TiltCompare.lean).

For the finite [model](../../QuadraticTwists/TypicalBase.lean), write $\Delta$ for the difference between the Petersson sum and the model average of a function of the eigenvalue sequence. Let $S$ be the indicated short prime sum through $Y$, and $W=1+S/J$ with $J$ a positive integer. For $Y\ge2$, $X\ge1$ and $X^2Y^d\le K$, `Compare.polynomial` proves
$$
\left|\Delta\left[\left(\sum_i c_i\lambda(m_i)\right)^2 W^d\right]\right|\le K^{-1}
$$
when $1\le m_i\le X$ on the support of $c$ and $\sum_i |c_i|\le X^3$. The weight threshold is independent of all the parameters and of the choice of model.

1. The [Petersson estimate](../../QuadraticTwists/Petersson.lean) with $\eta=2$, $A=8$ at the pair $(1,n)$ gives a uniform bound $K^{-11}$ after raising the threshold past the implied constant. The model has the prescribed first moments for $1\le n\le K$.
2. `Compare.pair` applies the Hecke product relation inside both averages. The new indices $mn/b^2$ are positive integers at most $mn$. At a prime there are at most two branches, including when that prime divides the second argument.
3. `Compare.power` bounds $|\Delta[\lambda(r)W^d]|$ by $(Y^3)^d K^{-11}$ under $rY^d\le K$. The coefficient cost at each induction step is at most $1+2Y\le Y^3$, since the prime coefficients divided by $J$ have modulus at most one. Every branch meets the cutoff at the next step.
4. The initial product of two indices costs at most $X$ divisors. The two absolute coefficient sums cost at most $X^6$, giving the total $X^7(Y^3)^d K^{-11}\le K^{-1}$. This computes the error through the Hecke recurrence without writing out a high-degree polynomial.

For any real profile with $|w|\le1$, `profile_saving` takes $d=2J$, and `compare_profile` records the weaker bound one. No smoothness is needed in this comparison. Coprime multiplicativity identifies each monomial with its single integer index, for both systems of eigenvalues. The [support and absolute coefficient estimates](SharpCost.md) apply because the profile has absolute value at most one. The theorems `tapered_saving` and `compare_tapered` specialize these two bounds to the tapers used to approach the sharp cutoff. The corresponding `compare_prime` specializes to $S^2$ with $X=Y$, $d=0$, and $Y^2\le K$.

Only the model's normalization, Hecke relation and first moments enter the comparison. The separate independent-product calculation uses the additional moment and independence conditions.
