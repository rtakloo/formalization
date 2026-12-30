# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[sectionFour_of_vagueProducts](../Manin/FromProducts.lean) derives the continuous-test limit (5), the two rational closure equalities, the identification of the restricted measure, positivity and the count from continuous product tests in (4.8) and the recorded geometric and smoothing inputs. The proof constructs the localized measures and handles closed intervals. The separate upper count for all B ≥ 2 uses no convergence premise. None of the three arithmetic cases is complete. In (S) use the box bound from the solvable argument directly.

## Next parallel assignments

Prove [VagueProducts](../Manin/Products.lean) from (4.1), the box bound, translated cone and normalized measure data. Work with a chart e from the dual height space V to W × ℝ with last coordinate κ, where W has dimension b−1. For a displacement test q supported below R and L = log B, take the finite sum over the window at B exp R. At each transverse coordinate v weight the summand by ρ((e h(x)).1 − L v) and omit the outer power of L. This is the smoothing integral on p. 31 with ψ(h(x)/L) kept inside the finite sum.

1. Normalize a compactly supported nonnegative continuous bump ρ for Haar measure ν on W. Its shifted dilate integrates to 1/L^(b−1) for L > 0. Prove the exact integral identity for the finite sum, also when W has dimension zero.
2. On nonzero terms show that h(x)/L approaches e⁻¹(v,1) uniformly for fixed v. Use the compact supports of q and ρ. Bound the set of contributing v by a fixed compact set using the support of ψ.
3. Bound the sum of absolute weights by applying the uniform box estimate to a ball containing the inverse image of the product of the two test supports. Use (4.1) on the relative interior and prove eventual vanishing outside the slice. Prove that the relative boundary is null for ν.
4. Apply dominated convergence and identify the limiting integral with the quotient measure. Track the normalization of ν and σ separately from the chart construction. Conclude VagueProducts, then apply the existing wrapper. Record whether full vague convergence beyond product tests has been proved.

## Longer sequence

* Derive the translated limit from the smoothed comparison and removal of the bump. Treat metric changes, lattice index, measure change and uniformity explicitly. Track (4) separately from (5).
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
