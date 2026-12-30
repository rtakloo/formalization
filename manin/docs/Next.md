# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[commonLimits_of_shiftedComparison](../Manin/ShiftedLimits.lean) derives the compact family version of (4), (5), the closure identities, positivity and the count after a change of metric. [MetricShift](../Manin/MetricTransfer.lean) states the continuous displacement, the two log pairings, the common orbit map and β, and the density change. The chart and quotient measure are for the target. The old metric supplies the [smoothing family](../Manin/BumpFamily.lean), mean limit, comparison estimate and lower bounds on the generators. The stronger comparison in (H) gives the moving conclusion. For (S) use the direct translated and box estimates. All three cases remain open.

The register records uses of earlier implications. When an application supplies a proof of a hypothesis, the old implication still has an edge to that input. For example, `common-comparison` supplies the translated and box estimates that `common` takes as arguments. Inspect the actual application types in [the Lean audit](../Audit.lean) for residual hypotheses.

## Next parallel assignments

Identify the adelic mean (4.4) and derive (4.5) from the unramified part of Proposition 3.1 for (H) and (G).

1. Integrate the character coordinates in the height test using the chart for the boundary classes and chosen lifts. The coordinate product measure pushes back to i_U times the lattice measure. Show the marginal is continuous and compactly supported.
2. Prove finite character orthogonality and that the simultaneous triviality set is open and closed. Keep the cohomological identification and continuity of evaluations as separate inputs.
3. Apply the trivial-character volume limit to the continuous adelic test multiplied by the clopen Brauer indicator. Verify the integrated character-sum formulation too. Account for the factor β/i_U and the choice of coordinate measures. Check which integrability conditions follow from the bounded box mass.
4. Supply the resulting mean limit in the comparison applications. Verify signs, index cancellation, direction quantifiers and the residual hypotheses independently.

## Remaining work in §4

* Prove full (4.8) beyond products. Supply compact mass bounds, approximation by product tests and the realization of measures.
* Identify the quotient measure of (2) with the chart pushforward in the arithmetic setting. Verify the lattice measure, the adelic measure, the data defining β and positivity of β.

## Longer sequence

* Construct finite-level normalized bumps and the explicit mean (4.4). Derive (4.5) from Proposition 3.1 with the correct Brauer sum and lattice index. Establish the actual comparison estimates and the case (G) box bound.
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
