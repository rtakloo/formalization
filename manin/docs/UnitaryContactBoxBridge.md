# Partition bridge for the finite contact box input

`UnitaryContactBoxBridge.lean` gives a geometric route to the
`UnitaryContactBox` hypothesis used in the arithmetic A94 finite contact
replacement. For each nonempty changed prime set and fixed changed tags, it
requires measurable pairwise-disjoint cells indexed by complementary tags in
one reference-inserted measured space. Every cell must lie in a translated
height ball of one fixed radius. A bounded complex integrand represents the
test on that cell through an **exact per-cell disintegration** equality, with
a uniformly bounded scale factor. Integrability is included in that equality's
premise.

The theorem sums the norms of those cell integrals. Disjointness and the
center-uniform `VolumeBoxBound` give the complementary box estimate with
constant `C * K * V.toReal`, where `V` bounds balls of radius `r`, `K` bounds
the integrand, and `C` bounds the scale. It does not assume the summed box
estimate. For a family of finite prime sets and cutoffs, the same constant
works only when the measured space and height map `ν,u` are fixed, one finite
ball bound `V` applies at a shared radius `r`, and `C` and `K` are independent
of the prime set, changed set, tags and cutoff. A fixed-`F` conclusion alone
does not establish any of this uniformity.

The manuscript application is open. Its cells must be constructed in the
adelic space **after reference factors are inserted** at changed primes.
Fixed changed contact tags shift the height-ball center and test. The
per-cell equality must come from disintegrating the actual restricted-product
measure and identifying the contact conditional laws; it is not supplied by
A94. The scale typically includes the reciprocal of the product of the
reference masses `k_p`. A uniform bound for that reciprocal requires a
positive lower bound on every finite reference product. The separate
`ReferenceFiniteLower` work addresses that algebra, but its application to
the actual `k_p` remains to be checked. The measured exhaustion, cutoff
removal and Proposition 35.1 are not proved by this bridge.
