# Two local corrections and exact cancellation

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. [MixedLocal.lean](../../QuadraticTwists/MixedLocal.lean) adapts the [single-twist expansion](LocalExpansion.md) to two different normalized characters.

Write $C$ for the [mixed convolution](MixedCoeff.md). At a prime $p$ put $a=\alpha_X(p)$ and $b=\alpha_Y(p)$. The operator
$$
D_a f(n)=(1+a^2)f(n)-a\bigl(f(pn)+\mathbf1_{p\mid n} f(n/p)\bigr)
$$
multiplies a Hecke eigenvalue sequence by $1-a\lambda(p)+a^2$. The prime-power recursion for $C$ and coprime multiplicativity give
$$
D_a C(p^k m)=(1-ab)\alpha_Y(p^k)C(m),\qquad p\nmid m.
$$
At $k=0$ this follows from $C(p)=a+b$. At positive exponents both the upward and downward terms contribute. Acting with $D_b$ next gives zero for $k>0$ and $(1-ab)C(m)$ for $k=0$. No division by the local character values occurs.

The operators at a new prime preserve divisibility by every earlier prime. Hence the previous product and its support restriction pass through both operators. The proof constructs a finite linear functional on arbitrary integer-indexed sequences, with all indices positive and supported on the permitted primes. Its support and coefficients depend only on the fixed twists, prime set $P$ and initial index $r$. Evaluating the same functional on eigenvalues and on $C$ yields `mixed_local_expansion`. At $r=1$ the scalar is $\prod_{p\in P}(1-\alpha_X(p)\alpha_Y(p))$. Every other positive $r$ supported on $P$ has a prime factor in $P$ and gives zero. The eigenvalue evaluation assumes the normalized Hecke relation.
