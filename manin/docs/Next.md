# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[commonLimits_of_comparison](../Manin/FromComparison.lean) derives the compact family version of (4), (5), the closure identities, positivity and the count for the given metric. It uses a [smoothing family](../Manin/BumpFamily.lean), the limit of an abstract mean on translates escaping on all nonzero classes, and the vanishing comparison error on compact interior families. The stronger error estimate in (H) supplies the moving-direction result through `moving_and_compact_of_comparison`. For (S) use the direct deep translated limit and box bound. The case-specific inputs remain open.

The register records uses of earlier implications. When an application supplies a proof of a hypothesis, the old implication still has an edge to that input. For example, `common-comparison` supplies the translated and box estimates that `common` takes as arguments. Inspect the actual application types in [the Lean audit](../Audit.lean) for residual hypotheses.

## Next parallel assignments

Transfer the translated estimates and box bounds to continuous metrics as on p. 30, keeping the filter of centers unchanged.

1. For a continuous displacement m on the compact adelic space, factor out exp(−κ(m)) and enlarge each box by a fixed radius. Use the same log pairing for the old and new heights.
2. Approximate a continuous joint test supported in A × K by sums of products with a uniform compact support bound. Use partitions of unity on A. Control both approximation errors using the uniform box estimate and the limiting measure on a compact set.
3. Apply this to φ(x) exp(−κ(m(x))) ψ(w + m(x)). Use Haar translation invariance and the change of the adelic measure. Check the exact density and β, then supply the transferred estimates in the common conclusions.
4. Verify independently that bounds and (4.1) are required for the old metric only. Record the remaining arithmetic hypotheses for both metrics.

## Remaining work in §4

* Prove full (4.8) beyond products. Supply compact mass bounds, approximation by product tests and the realization of measures.
* Identify the quotient measure of (2) with the chart pushforward in the arithmetic setting. Verify the lattice measure, the adelic measure, the data defining β and positivity of β.

## Longer sequence

* Construct finite-level normalized bumps and the explicit mean (4.4). Derive (4.5) from Proposition 3.1 with the correct Brauer sum and lattice index. Establish the actual comparison estimates and the case (G) box bound.
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
