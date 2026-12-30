# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[commonLimits_of_periodComparison](../Manin/FromGroup.lean) supplies the smoothing family and its bounds in (G). Its open comparison is the difference of a periodized integral and the adelic mean on compact interior direction families. Use small compact open subgroups at the finite places and the identity at infinity. Choose the fixed bump neighborhood inside the common kernel of the surviving characters. Identify the group measure with the Tamagawa normalization, prove the density identity and identify the boundary chart, with unit mass on the trivial lift space.

[commonLimits_of_adelicComparison](../Manin/FromAdelic.lean) supplies the explicit adelic mean in the transfer to the changed metric. For (H) and (G), [AdelicData](../Manin/AdelicData.lean) includes the uniform bound and untwisted limit of Proposition 3.1, the normalized chart for the boundary and lift coordinates, nonzero effective boundary classes, the continuous unramified evaluations, β equal to their group order and the Brauer restriction of the ambient measure. The compact comparison yields the common conclusions. A separate deep comparison yields the additional moving limit in (H). The solvable case uses its own argument.

The chart for the comparison is distinct from the target anticanonical chart. The old metric supplies the smoothing estimates and height lower bounds. [MetricShift](../Manin/MetricTransfer.lean) records the displacement and measure identities. All arithmetic realizations are open.

The register records uses of earlier implications. When an application supplies a proof of a hypothesis, the old implication still has an edge to that input. For example, `common-comparison` supplies the translated and box estimates that `common` takes as arguments. Inspect the actual application types in [the Lean audit](../Audit.lean) for residual hypotheses.

## Next parallel assignments

Prove (4.8) for arbitrary continuous compactly supported tests.

1. Construct the normalized sum of Dirac masses, prove local finiteness and compute the product integrals.
2. Construct the target product measure and check the coefficient and integrals.
3. Approximate a test on the three factors with common compact support and control the two errors by a positive product cutoff.
4. Verify the result independently against the exact statement and check the register, theorem types and axioms.

## Remaining work in §4

* Prove full (4.8) beyond products. Supply compact mass bounds, approximation by product tests and the realization of measures.
* Identify the quotient measure of (2) with the chart pushforward in the arithmetic setting. Verify the lattice measure, the adelic measure, the data defining β and positivity of β.

## Longer sequence

* Realize finite-level subgroups and establish the case-specific comparison estimates. Complete Proposition 3.1, including the ramified assertion, and Lemma 2.1 including the cohomological identification.
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
