# The endpoint of the mixed prime replacements

In the mixed diagonal of Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §12, take $X\ge1$ and let $S$ contain all primes at most $X$ outside the fixed set $P$. The endpoint identity `MixedSeries.evolve_end` evaluates the [expanded local replacements](MixedExpand.md) with the entire set $P\cup S$ excluded from the remaining rectangle.

For any cutoff $x\le X$, an integer $i\ge2$ in that range has a prime divisor at most $X$, hence cannot be free of $P\cup S$. Thus one is the only surviving term in each of the two outer sums and the common divisor sum, provided the respective cutoffs reach one. The signed Möbius coefficient and the character both take value one there. The rectangle is therefore the product of two indicators. The arguments $X/\operatorname{vol}(m)$ and $X/\operatorname{vol}(n)$ are at most $X$, and reach one precisely when their respective divisor products are at most $X$. This gives `squareSum`, including equality at both boundaries.

The theorem assumes $P$ consists of primes. The weaker hypothesis $1\notin P$ suffices in `evolve_end_of_one_notMem`. This restriction matters for general sets since $P=\{1\}$ and $X=1$ would give an empty set of remaining primes, a zero rectangle and a square sum of one.
