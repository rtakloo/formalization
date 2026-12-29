# Corollary 22.3 and local Hecke coordinates

Start with the [same construction as the main theorem](PairedApplications.md), including the original row ρ, determinant twist tw, weight enumeration H, embeddings of the summands, measures, chosen shell vectors and the projected named lift. Retain the spectrum, ramification support, product model, dimension bound and disk model used to construct the shell input. No new choice of packet or standard function is needed.

Apply [harmonic_paired_local](../HilbertHarmonicPairedLocal.lean#L58) to the common pair and lift. Fix a finite set T disjoint from E = S₀. Use the normalized Hecke values of the **original** class i at T. At each place the good-prime eigenvalue is the sum of the two normalized reciprocal parameters. Temperedness puts it in [−2,2], where projection to this interval preserves it. The central value in the event is G(tw i)(1/2) and the threshold is strict. The hypotheses tying these two different indices together are precisely the admissibility and local class transport of the same twist involution.

For a tuple h of half-weights let R(h) be the row at the inverse enumeration index, so R(H n) = ρ(n). Take this identity, the membership equivalence of the original row, and the preceding sequential local result as inputs to [harmonic_main_local_exhaustion](../HilbertHarmonicLocalExhaustion.lean#L146). It recovers the membership predicate for each admissible tuple and equates the projected coordinates with the original eigenvalues. The local tail is uniform once the product of the full weights exceeds its threshold.

The product law is the product over v in T of [harmonicModel](../HilbertHarmonicModelMoments.lean) at q equal to the absolute norm of the prime, including proper prime powers. This is the Sato–Tate measure on [−2,2] multiplied by

    (1+1/q) / ((1+1/q)² − t²/q).

The positivity of the denominator follows from |t| ≤ 2 and q ≥ 2. The measure is a probability measure. Every continuous real test has its limiting mean along all admissible weights. For a nonnegative test the lower limit with the event inserted is at least one quarter of its integral along eligible weights. The normalizing denominator in this assertion is the full row size.

For each product of intervals of positive length the box clause allows either choice of inclusion at each endpoint. The box has positive mass. Its proportion tends to that mass along all weights, so both the full and box denominators are eventually positive. Now divide the event count inside the box by the box count. The lower limit is at least one quarter along the eligible weights. This also covers an empty set of test places.
