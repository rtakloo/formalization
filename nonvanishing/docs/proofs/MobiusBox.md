# Möbius inversion and grouped lattice sums

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, §§8–9, especially lines 1494–1536 and 1682–1720 of the TeX manuscript. Namespace `QuadraticTwists.MobiusBox`. The symbol q in this file is the article's q₀, l is the full conductor or period multiple, and M is the phase parameter K or 2−K. Fix the common sign first and use the positive magnitudes of A and B. All coefficient functions can depend on this choice.

## Exact transformations

- `domain q N` enumerates ((A,B),(C,D′),v) with all coordinates positive, v ≤ N and AB + CD′ = q² v. The finite bounds and converse are checked by `mem_domain`. The conditions gcd(C,q) = gcd(B,C) = 1 are imposed on the sum itself. Mathlib's Möbius–zeta convolution proves the inclusion-exclusion identity. `divide` proves e ∣ v for every summand, even if C and the full period share a prime. The two inverse maps in `change_vars` retain exactly the cutoff v/e ≤ floor(N/e). `sieve` applies to arbitrary extensions of the summand off the coprime locus.
- `group_one` identifies each fiber over (x′,w) with the direct product of the divisor pairs of x′ and q²w−x′. In particular the two sums of coefficients can be independent. `equation_8_1` gives the complete finite equality, including the phase, the factor 1/(ge), the condition on eC′, and the coefficients evaluated at (A,eB′), (eC′,D′) and ew.
- `grid_sum` reindexes the box over the integer coordinates of the lattice. `third` places the cutoff and the w-dependent coefficient on x′+y′. `box_exact` extracts √(q²/V). `normalize` divides each divisor sum by a common T on its needed support. `transpose` handles reversed side lengths by swapping the two products and reversing the phase with a constant of norm one. `partition` uses the exact base-two logarithms of the two positive integer products.

## Bounds and assumptions

`one_box` applies the proved weighted theorem `Lattice.trilinear` and `Aggregate.box_bound`. It requires only the universal differencing and first derivative inputs of §3. The functions on each pair are bounded by one in modulus. The sums over the two sets of divisor pairs have norms at most τ(x′), τ(y′), by `pair_bound`. `divisor_estimate` gives a common upper bound T = D K^ε on the interval through 2K from the classical `Cost.DivisorBound`.

The estimates hold for 2 ≤ K, 0 < R, 1 ≤ q ≤ l, l^(4/3) R ≤ K^(2/3), l² R ≤ K, and positive g. `from_cutoff` checks the hypotheses on every retained box. The logarithmic count is at most (1 + log K / log 2)² by `dyadic_count`. `separated_bound` sums every box and every Möbius divisor for one separated term. `dual_bound` also sums the outer u with weights χ(u)/u, allowing all three separated functions to depend arbitrarily on u. It gives the explicit upper bound

    boxCount(K) T² 240 C K^(1/6) √(log(2K)) l^(2/3) √R Z² / g,

where Z = ∑_{n≥1} n^(−3/2) and C is the first derivative constant. This excludes the global exterior factor, phase, scalar coefficients of the tensor decomposition and Mellin integration. The identity and bound begin with the positive scaled tuples. [ScaledIndex](ScaledIndex.md), [ScaledCoeff](ScaledCoeff.md) and [ScaledAtom](ScaledAtom.md) supply the original signs, divisor classes, actual tensors and normalization in the [trace application](TraceBounds.md).
