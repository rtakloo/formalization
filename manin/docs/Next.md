# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[sectionFour_of_localizedMeasures](../Manin/SectionFourConclusion.lean) gives the continuous-test limit (5), the two rational closure equalities, the identification of the restricted measure, positivity and the count for abstract data. This is the late part of the smoothing argument for (H) and (G). It is conditional on localization, smoothed bounds, metric ratios, support and the geometric data. None of the three arithmetic cases is complete. In (S) use the box bound from the solvable argument directly.

## Next parallel assignments

1. Give (4.8) a precise interface for product tests. For continuous φ, compactly supported continuous ψ and a real continuous compactly supported q, define z = log H(x) − log B and v = h(x)/log B. Choose R bounding the support of q from above. Use the finite window H ≤ B exp R. The normalized sum of φ(x) ψ(v) q(z)/H(x), divided by (log B)^(b−1), must tend to β ∫φ dω ∫ψ dσ ∫q dz. Prove that changing the upper bound does not change the sum for B > 1. The adelic measure here is restricted to the Brauer set.
2. Construct the positive finite measures used by [LocalizedMeasures](../Manin/Endpoints.lean). Work first with a generic finite sum of weighted Dirac measures and an absolutely continuous limiting measure. Verify the mass on closed intervals and the formulas for bounded continuous integrals, including zero weights.
3. Connect these with the three positive weights below. Derive interval convergence from continuous product tests. Do not put convergence for discontinuous tests inside the new product-test assumption.
4. Independently advance the upper count in Lemma 4.2. The grid and mass estimates already control each unit strip. Account for the possible atom at H = B, for example by using an enlarged upper cutoff. The general statement that (G) satisfies the smoothed bound still requires the group integral and Proposition 3.1.

### Localization construction to test

For each closed interval choose a nonnegative compactly supported continuous χ equal to one there. Put F = φ(x) ψ(v) f(z) and M = ‖φ(x)‖ ‖ψ(v)‖ |f(z)|. Take weights M, M + Re F, M + Im F, multiplied by χ(z)/(H(x) (log B)^(b−1)) for B > 1. The coefficients −1−i, 1, i reconstruct F. Define the family to be zero at B ≤ 1. On the limiting side replace φψ by β ∫φ dω ∫ψ dσ and ‖φ‖ ‖ψ‖ by β ∫‖φ‖ dω ∫‖ψ‖ dσ. Prove nonnegativity and integrability for the limiting densities using compact supports and the norm bound for integrals. This is a proposed construction, not a proved statement.

## Longer sequence

* Prove the product-test limit from (4.1), the translated cone and (4.6) by the averaging on ker κ and dominated convergence on pp. 30–31. The covering chart alone does not give a normalized measure. Include the zero-dimensional transverse space when b = 1.
* Derive the translated limit from the smoothed comparison and removal of the bump. Treat metric changes, lattice index, measure change and uniformity explicitly. Track (4) separately from (5).
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
