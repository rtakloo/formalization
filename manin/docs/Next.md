# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[sectionFour_of_generators](../Manin/FromGenerators.lean) derives (5), the closure equalities, the identification of the restricted measure, positivity and the count from interior fixed rays of (4.1), box estimates for every radius, geometric and measure inputs and lower bounds for a finite family of generators. A nonzero strict separator and bigness give positivity of α without assuming α to construct a chart. A chart is supplied in this theorem. [sectionFour_of_translated_and_smoothing](../Manin/FromTranslated.lean) provides the box estimates from a single smoothed estimate and displacement data. None of the three arithmetic cases is complete.

## Next parallel assignments

Work on removal of the smoothing measure in Proposition 4.3, pp. 29–30. Treat directions through a general filter of centers t. Use the actual sum with exponential weight exp(−κ(h_k(x))) and tests φ(x⋅k) and g(h_k(x)−t). At k = 1 recover the translated sum using the log-height identity.

1. On a compact neighborhood of the identity use the continuous displacement F(k,y) from [the ratio data](../Manin/Motion.lean). Use compactness of A and a fixed enlarged support of g for uniform test variation and control outside.
2. Control the difference by the sum of inverse heights on the enlarged ball. Give a finite window for the contributing points so that the infinite sums are justified.
3. Pass from average limits for arbitrarily small probability bumps to the unsmoothed limit. Keep the comparison with the adelic mean and the mean limit separate. Specialize to fixed rays for the count, and handle the stronger ranges of (4) separately.
4. Independently audit the uniform quantifiers and integration assumptions. Verify the applied types remove the fixed-ray hypothesis where the comparison has been supplied.

## Remaining work in §4

* Prove full (4.8) beyond products. Supply compact mass bounds, approximation by product tests and the realization of measures.
* Identify the quotient measure of (2) with the chart pushforward in the arithmetic setting. Verify the lattice measure, the adelic measure, the data defining β and positivity of β.

## Longer sequence

* Derive the translated limit from the smoothed comparison and removal of the bump. Treat metric changes, lattice index, measure change and uniformity explicitly. Track (4) separately from (5).
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
