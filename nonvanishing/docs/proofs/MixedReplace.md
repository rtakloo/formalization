# The mixed squarefree sum by finite prime replacements

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12, especially the factorization and summation at TeX lines 2420–2507. [MixedReplace.lean](../../QuadraticTwists/MixedReplace.lean) proves the needed asymptotic by the following finite version of the Euler-factor calculation. This argument bypasses the analytic continuation or summation of a two-variable correction series.

Write $L=L(1,\psi)$, $Q_0=\prod_{p\in P}(1-1/p)$ and $W=\prod_{p\in P}(1-\psi(p)/p)$. For a fixed pair of distinct primitive quadratic characters and a fixed finite set of primes $P$, `square_main` gives

$$
\left|4LW\sum_{h,g\le X}F(h,g)-4Q_0^2\log^2 X\right|
\le B(1+\log X)\qquad (X\ge 1).
$$

Here $F$ is supported on squarefree numbers prime to $P$ in each coordinate, with local values in [MixedEntry.lean](../../QuadraticTwists/MixedEntry.lean). The constant may depend on the pair and $P$.

## Starting rectangle

[MixedSeries](MixedSeries.md) gives a rectangle $A$ from the two copies of $h=((\mu\psi)*1)/n$ and the shared variable with coefficient $\psi(n)/n$. For fixed $X\ge1$ the initial error $A-\log^2(X)/L$ satisfies

$$
|f(X/a,X/b)|\le B(1+\log X)(1+\log a+\log b)\quad(a,b\ge1).
$$

The Lean predicate `Controlled X M f` uses $M$ for the whole factor in front of the last parenthesis. It applies even when $X/a$ or $X/b$ is below one. The [additive estimate](MixedFourier.md), [weighted sums](MixedPartial.md), [reciprocal](MixedReciprocal.md), [positivity](MixedInput.md) and [harmonic estimate](MixedHarmonic.md) supply every hypothesis of this rectangle estimate.

## One replacement

For a prime $p$ write $e=\psi(p)$. Let $U,V$ divide the first and second cutoff respectively by $p$. Use the commuting operators

$$
D=(1-eU/p)(1-eV/p),\qquad
N=(1-U/p)(1-V/p)(1-eUV/p).
$$

The [sieving identity](MixedSieve.md) proves $N A_{\rm old}=D A_{\rm free}$ when deleting the multiples of $p$ from all three variables. In particular this holds when $e=0$. If $p\in P$ we keep the new rectangle and multiply the main term by $(1-1/p)^2/(1-e/p)$. There are only finitely many such steps.

For $p\notin P$ put

$$
B_p=1+\frac{1-e}{p-1}(U+V)+\frac{(p-2)e+1}{(p-1)^2}UV .
$$

Keep $B_p A_{\rm free}$. Then $D(A_{\rm new}-A_{\rm old})=(B_pN-D)A_{\rm old}$. The [polynomial calculation](MixedDefect.md) shows that the operator on the right kills constants. On a controlled error its cost is at most $1000(1+\log p)/p^2$ times the previous bound.

[MixedInverse.lean](../../QuadraticTwists/MixedInverse.lean) inverts each shift difference by induction on an integer upper bound for the relevant cutoff. The difference of the two actual sums vanishes when either cutoff is below one. That support statement is needed for inversion. The intermediate majorant $3M(4+\log a+\log b)$ makes one inversion cost at most $12M$ in the original norm. [MixedStep.lean](../../QuadraticTwists/MixedStep.lean) therefore propagates the error with factor at most

$$
1+144000(1+\log p)/p^2.
$$

The [product bound](MixedBudget.md) is uniform over finite prime sets since $\sum_{n\ge1}n^{-3/2}$ converges.

## Termination and normalization

[MixedExpand](MixedExpand.md) identifies the product of the replacements with the double sum over Boolean choices of primes. After treating every prime up to $X$ outside $P$, [MixedEndpoint](MixedEndpoint.md) leaves only the unit term of the free rectangle at the admissible shifts. The main term still has exactly the multiplier $Q_0^2/W$ from the excluded primes. Evaluating at $a=b=1$ and multiplying by $4LW$ gives the assertion above. No limiting interchange over the primes in $P$ or uniformity in the discriminants is used.
