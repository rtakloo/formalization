# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[Section 3](SectionThree.md) includes [the uniform bound and twisted limit](../Manin/RowVolumes.lean) from the stated first-contact estimates and a valid prime row for each coordinate. It constructs the restricted measure, the kernel representation, the simultaneous exponent indexing, the exceptional weight product and the summability estimates. [Arithmetic rows](../Manin/ArithmeticRows.lean) use an arbitrary modulus with the specified prime support. [The exceptional zeta factors](../Manin/ExceptionalPrimes.lean) recover the deleted residue for the modulus obtained by extending the exceptional ideals. [Source notes](IdealSources.md) specify the remaining class and character identifications.

[vagueSlice_of_translated](../Manin/VagueSlice.lean) proves (4.8) for all compactly supported continuous complex tests, using the actual normalized pushforward. It takes the fixed interior ray limit, uniform boxes, pairing, cone support, nonnegative β and chart normalization as inputs. In this application the measure D.omega must be the restriction to the Brauer set. The argument for (5) uses the product-test consequence directly.

[commonLimits_of_periodComparison](../Manin/FromGroup.lean) supplies the smoothing family and its bounds in (G). Its open comparison is the difference of a periodized integral and the adelic mean on compact interior direction families. Use small compact open subgroups at the finite places and the identity at infinity. Choose the fixed bump neighborhood inside the common kernel of the surviving characters. Identify the group measure with the Tamagawa normalization, prove the density identity and identify the boundary chart, with unit mass on the trivial lift space.

[commonLimits_of_adelicComparison](../Manin/FromAdelic.lean) supplies the explicit adelic mean in the transfer to the changed metric. For (H) and (G), [AdelicData](../Manin/AdelicData.lean) includes the uniform bound and untwisted limit of Proposition 3.1, the normalized chart for the boundary and lift coordinates, nonzero effective boundary classes, the continuous unramified evaluations, β equal to their group order and the Brauer restriction of the ambient measure. The compact comparison yields the common conclusions. A separate deep comparison yields the additional moving limit in (H). The solvable case uses its own argument.

The chart for the comparison is distinct from the target anticanonical chart. The old metric supplies the smoothing estimates and height lower bounds. [MetricShift](../Manin/MetricTransfer.lean) records the displacement and measure identities. All arithmetic realizations are open.

The register records uses of earlier implications. When an application supplies a proof of a hypothesis, the old implication still has an edge to that input. For example, `common-comparison` supplies the translated and box estimates that `common` takes as arguments. Inspect the actual application types in [the Lean audit](../Audit.lean) for residual hypotheses.

## Next parallel assignments

Continue Steps 2 and 3 of Lemma 3.3, v1 pp. 25–26.

1. Apply [the arithmetic coordinates](../Manin/IdealCoordinates.lean) to both row families and specialize the two outcomes of Lemma 3.3. Include degree-one fields and omitted coordinates. Use moduli divisible by the conductor for finite character descent. Do not infer descent from prime support.
2. Match the correction at each good place to the local zeta factors and show convergence as an unordered product, allowing zero masses. Insert the [exceptional integrals](../Manin/ExceptionalWeights.lean) and [residue factors](../Manin/ResidueFactors.lean) in the main term.
3. Prove the bounded Borel form of (3.5). Localize both sides before applying [compact test uniqueness](../Manin/BorelUniqueness.lean). It requires integrable weights. Identify the limiting operator with integration against the limiting complex measure on the localized test.
4. Check the arithmetic inputs in [IdealSources.md](IdealSources.md). Continue the Tauberian argument of Lemma 8.1 as a separate dependency. Compare the constructed restricted measure to each application in the manuscript.

## Remaining work in §4

* Supply the arithmetic realizations for Lemmas 4.1 and 4.2 and the comparisons of Proposition 4.3. The product and full versions of (4.8) share the same arithmetic obligations.
* Identify the quotient measure of (2) with the chart pushforward in the arithmetic setting. Verify the lattice measure, the adelic measure, the data defining β and positivity of β.

## Longer sequence

* Realize finite-level subgroups and establish the case-specific comparison estimates. Complete Proposition 3.1, including the ramified assertion, and Lemma 2.1 including the cohomological identification.
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
