# Factoring a divisor and its complementary divisor

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §7, proof of the arithmetic separation lemma. See [ConductorSplit.lean](../../QuadraticTwists/ConductorSplit.lean).

For each $g\mid q$, [ConductorShape](../../QuadraticTwists/ConductorShape.lean) excludes $16\mid q$ and $p^2\mid q$ for every odd prime $p$. Apply Mathlib's `Nat.exists_eq_two_pow_mul_odd` twice to get $g=2^\alpha m$, $q/g=2^\beta n$ with positive odd $m,n$. The equality $q=2^{\alpha+\beta}mn$ gives $2^{\alpha+\beta}\le 8$. The **product** $mn$ is squarefree, so $m$ and $n$ are coprime and $m$ is squarefree. This is the input for the CRT decomposition over the odd primes of $g$. All three possibilities $m=1$, $n=1$ and $q=1$ are allowed.
