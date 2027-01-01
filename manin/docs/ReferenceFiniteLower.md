# Uniform lower bound for reference products

`ReferenceFiniteLower.lean` turns positivity and summable deviation from one
into a lower bound for the product over **any finite set** of reference
indices. The bound is the exponential of minus the total absolute logarithmic
sum and is independent of the chosen finite set.

This is the analytic denominator estimate needed when the §35 contact
replacement inserts reference blocks at an arbitrary finite set of changed
primes. Applying it to the manuscript requires identifying the actual
reference masses, proving positivity at all retained good primes, and showing
their deviations from one are summable. The lemma does not by itself give the
measurable disintegration or box estimate for the local contact test.
