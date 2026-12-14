# Generating the unit group in the equal-conductor case

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §9. [UnitGeneration.lean](../../QuadraticTwists/UnitGeneration.lean) supplies the group-theoretic part of the conductor and parity argument in [MixedTrace](../../QuadraticTwists/MixedTrace.lean).

Write $K(d)$ for the kernel of reduction on units from $q$ to $d$ for $d\mid q$. The proof applies to every subgroup $H$ containing $-1$ and $K(q/p)$ for each prime divisor $p$ of $q$.

1. If $K(a),K(b)\subset H$, then $K(\gcd(a,b))\subset H$. For a unit $u$ in the latter kernel, the residues $u$ modulo $a$ and $1$ modulo $b$ are compatible. Mathlib's `Nat.chineseRemainder'` gives a simultaneous representative. It is coprime to $\mathrm{lcm}(a,b)$, so `ZMod.unitsMap_surjective` lifts it to a unit $v$ modulo $q$. Then $v\in K(b)$ and $u/v\in K(a)$.
2. Choose the least $d\mid q$ with $K(d)\subset H$, starting with $d=q$. The preceding step forces $d\mid q/p$ for each $p\mid d$. Thus $pd\mid q$. Under the [conductor restrictions](../../QuadraticTwists/ConductorShape.lean), no odd prime divides $d$ and $8\nmid d$. Hence $d\mid 4$.
3. Every unit modulo $d$ lifts from modulus four. Lean checks by `decide` the sixteen pairs $x,y\bmod 4$ for the implication $xy=1\Rightarrow x=\pm1$. Thus any unit agrees modulo $d$ with a sign in $H$, and the quotient is in $K(d)$. This includes $q=1$.

The proof uses no classification of Dirichlet characters. Applying it to the subgroup on which two characters agree reduces equality on all units to their agreement on the last local kernels and on the common sign.
