# Deleting one prime from the mixed rectangle

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12. Lean namespace `QuadraticTwists.MixedSeries`.

Let $S$ be a finite set of primes, $p$ a prime outside $S$, and $e=\psi(p)$. Write $F_S(x,y)$ for `rect` with all three summation indices free of primes in $S$. Let $U$ replace $x$ by $x/p$ and $V$ replace $y$ by $y/p$. The theorem `sieve_step` proves the exact identity

$$
(1-U/p)(1-V/p)(1-eUV/p)F_S
=(1-eU/p)(1-eV/p)F_{S\cup\{p\}}.
$$

The coefficient $a(i)=i h(i)$ comes from the Dirichlet convolution of $\mu\psi$ with the constant one function. Mathlib's multiplicativity of convolution and the prime power formula for the Möbius function give $a(p^k)=1-e$ for every $k\ge 1$. Separating off the entire power of $p$ in $i$ yields $a(pi)=a(i)-e\,\mathbf 1_{p\nmid i}a(i)$ for every positive $i$. This also covers $e=0$.

The proof applies this relation to one outer sum at a time, against an arbitrary test of the quotient. For the shared variable, complete multiplicativity of $\psi$ gives the third factor. Reindexing multiples of $p$ preserves the upper endpoint even when the real cutoff is exactly an integer multiple of $p$. In `sieveGrid_extend`, any additional row or column beyond a shortened cutoff contributes zero because the shared variable would have to be a positive integer strictly less than one. The resulting identity holds for all real cutoffs and uses only finite sums.
