# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[Section 3](SectionThree.md) now includes Step 1 of Lemma 3.3 from the counting inputs, the reduced progressions over ℚ, an application to actual number field ideals with the per-class error estimate, and the conditional deletion bound. [The source notes](IdealSources.md) specify the remaining class, prime and character identifications. [Step 2](../Manin/PrimeContacts.lean) now proves convergence in variation from the prescribed local estimates. [The cancellation identities](../Manin/FiniteCancel.lean) cover finitely many places. The [combined deductions](../Manin/ContactVolumes.lean) now use [the constructed restricted measure](../Manin/RestrictedMeasure.lean). They derive both cylinder formulas, uniform volumes and translated limits under the remaining contact and series hypotheses. The arithmetic identifications and the bounded Borel form of (3.5) remain open.

[vagueSlice_of_translated](../Manin/VagueSlice.lean) proves (4.8) for all compactly supported continuous complex tests, using the actual normalized pushforward. It takes the fixed interior ray limit, uniform boxes, pairing, cone support, nonnegative β and chart normalization as inputs. In this application the measure D.omega must be the restriction to the Brauer set. The argument for (5) uses the product-test consequence directly.

[commonLimits_of_periodComparison](../Manin/FromGroup.lean) supplies the smoothing family and its bounds in (G). Its open comparison is the difference of a periodized integral and the adelic mean on compact interior direction families. Use small compact open subgroups at the finite places and the identity at infinity. Choose the fixed bump neighborhood inside the common kernel of the surviving characters. Identify the group measure with the Tamagawa normalization, prove the density identity and identify the boundary chart, with unit mass on the trivial lift space.

[commonLimits_of_adelicComparison](../Manin/FromAdelic.lean) supplies the explicit adelic mean in the transfer to the changed metric. For (H) and (G), [AdelicData](../Manin/AdelicData.lean) includes the uniform bound and untwisted limit of Proposition 3.1, the normalized chart for the boundary and lift coordinates, nonzero effective boundary classes, the continuous unramified evaluations, β equal to their group order and the Brauer restriction of the ambient measure. The compact comparison yields the common conclusions. A separate deep comparison yields the additional moving limit in (H). The solvable case uses its own argument.

The chart for the comparison is distinct from the target anticanonical chart. The old metric supplies the smoothing estimates and height lower bounds. [MetricShift](../Manin/MetricTransfer.lean) records the displacement and measure identities. All arithmetic realizations are open.

The register records uses of earlier implications. When an application supplies a proof of a hypothesis, the old implication still has an edge to that input. For example, `common-comparison` supplies the translated and box estimates that `common` takes as arguments. Inspect the actual application types in [the Lean audit](../Audit.lean) for residual hypotheses.

## Next parallel assignments

Continue Steps 2 and 3 of Lemma 3.3, v1 pp. 25–26.

1. Supply [ContactSeries](../Manin/ContactSeries.lean) using the error of the local pushforward relative to the weighted point masses. Check the local hypotheses for both twists, and identify the given adelic measure with the construction.
2. Reindex the [ideal exponent calculation](../Manin/IdealEuler.lean) simultaneously in all coordinates by the primes above each good place. Verify the multiplicities, the degree estimates and summability, and group the local zeta factors for the main term.
3. Prove the bounded Borel form of (3.5). [The compact-test argument](../Manin/GoodVolumes.lean) now covers arbitrary continuous compactly supported tests under the tensor and indexing hypotheses. [The exceptional factors](../Manin/TwistedProduct.lean) are combined as one finite measure and an integrable weight.
4. Check the arithmetic inputs in [IdealSources.md](IdealSources.md). Continue the Tauberian argument of Lemma 8.1 as a separate dependency.

## Remaining work in §4

* Supply the arithmetic realizations for Lemmas 4.1 and 4.2 and the comparisons of Proposition 4.3. The product and full versions of (4.8) share the same arithmetic obligations.
* Identify the quotient measure of (2) with the chart pushforward in the arithmetic setting. Verify the lattice measure, the adelic measure, the data defining β and positivity of β.

## Longer sequence

* Realize finite-level subgroups and establish the case-specific comparison estimates. Complete Proposition 3.1, including the ramified assertion, and Lemma 2.1 including the cohomological identification.
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
