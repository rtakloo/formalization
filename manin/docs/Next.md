# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[The unipotent application](../Manin/NilEnd.lean) proves the conditional counting and distribution results at the identity in positive rank. See [the argument for Corollary 6.4](NilMean.md) and [the split-prime inputs](SplitSources.md). The uniform lattice sum uses inverse-height weights and compactly supported displacement tests. [Uniform counting for translates](NilTranslates.md) includes both sharp and smoothed height weights. [The application from local measures](NilMeasures.md) derives both volume inputs, full support and local boundary nullity for the corrected pushforwards. Realize the restricted product presentations for each finite test support. Compare the geometric measures using the full charts and pullbacks, and verify the sampled coordinates pointwise.

[Section 5](SectionFive.md) gives separate conditional [first-layer](../Manin/FirstContraction.lean) and [higher-layer](../Manin/CofiniteContraction.lean) estimates. The [number field argument](../Manin/LayerPlaces.lean) constructs the good-place predicate from the line coordinates, logarithm identities and two distinct local different hypotheses. [Section 6](SectionSix.md) includes a [conditional two-test limit](../Manin/StageActions.lean). It uses scalar convergence, transitivity, triviality of the last subgroup, measure preservation, [compact central actions](CentralActions.md) and PhaseSlices for the additional generators. The [local tube estimates](ContactTubes.md) use residue charts with uniform point bounds. The operator identities use the full-support quotient measure. The v1 statements of Lemma 5.1 and Proposition 6.1 still require the comparisons listed there.

[The conditional Proposition 3.1 application](../Manin/AdelicVolume.lean) derives the translated box bound and full continuous-test conclusion from [product models](../Manin/ProductModel.lean) with varying exceptional set, purity, and the Tauberian input for the ramified case. [The zero class](../Manin/VolumeInputs.lean) gives the §4 volume inputs without any Tauberian statement. See [Section 3](SectionThree.md) for the separate application to [the constructed Peyre measure](../Manin/PeyreVolume.lean) and the deletion bounds.

[The paired estimate](../Manin/PairedReduction.lean) supplies both local hypotheses of Lemma 3.3 with ε = 1/2. It assumes good reduction data for one phase. The ordinary point estimate follows by summing the counts across each Frobenius coset. See [the local source audit](LocalSources.md). The [density argument](../Manin/VolumeDensity.lean) handles all continuous tests once the product-test limits and translated bound hold for one fixed adelic measure.

[Section 3](SectionThree.md) now includes the [field-level main term](../Manin/FieldLimit.lean), [vanishing](../Manin/FieldVanishing.lean) and [bounded Borel identity](../Manin/BorelFields.lean). These apply to the constructed restricted product. The Borel identity uses only bounds on the twisted ideal weights. The degree-one count is direct. The higher-degree branch needs the narrow ray class estimate and identification of its coefficients. [The conditional cancellation theorem](../Manin/HeckeApplication.lean) uses the regular part of the deleted zeta series, the comparison with two global zeta integrals and an external Tauberian theorem.

Read [the arithmetic source notes](IdealSources.md) and [the analytic source notes](HeckeSources.md) before marking any arithmetic application complete. A name such as `TateComparison` does not assert that the function has been realized as an idèle integral. For a finite conductor the allowed exponents can be increased without changing prime support.

[vagueSlice_of_translated](../Manin/VagueSlice.lean) proves (4.8) for all compactly supported continuous complex tests, using the actual normalized pushforward. It takes the fixed interior ray limit, uniform boxes, pairing, cone support, nonnegative β and chart normalization as inputs. In this application the measure D.omega must be the restriction to the Brauer set. The argument for (5) uses the product-test consequence directly.

[commonLimits_of_periodComparison](../Manin/FromGroup.lean) supplies the smoothing family and its bounds in (G). Its open comparison is the difference of a periodized integral and the adelic mean on compact interior direction families. Use small compact open subgroups at the finite places and the identity at infinity. Choose the fixed bump neighborhood inside the common kernel of the surviving characters. Identify the group measure with the Tamagawa normalization, prove the density identity and identify the boundary chart, with unit mass on the trivial lift space.

[commonLimits_of_adelicComparison](../Manin/FromAdelic.lean) supplies the explicit adelic mean in the transfer to the changed metric. For (H) and (G), [AdelicData](../Manin/AdelicData.lean) includes the uniform bound and untwisted limit of Proposition 3.1, the normalized chart for the boundary and lift coordinates, nonzero effective boundary classes, the continuous unramified evaluations, β equal to their group order and the Brauer restriction of the ambient measure. The compact comparison yields the common conclusions. A separate deep comparison yields the additional moving limit in (H). The solvable case uses its own argument.

The chart for the comparison is distinct from the target anticanonical chart. The old metric supplies the smoothing estimates and height lower bounds. [MetricShift](../Manin/MetricTransfer.lean) records the displacement and measure identities. All arithmetic realizations are open.

The register records uses of earlier implications. When an application supplies a proof of a hypothesis, the old implication still has an edge to that input. For example, `common-comparison` supplies the translated and box estimates that `common` takes as arguments. Inspect the actual application types in [the Lean audit](../Audit.lean) for residual hypotheses.

## Next parallel assignments

Work on [v1 §§5–6](https://arxiv.org/pdf/2612.37749v1#page=33) in parallel with the arithmetic realizations.

1. For Proposition 6.1 realize the hypotheses of the finite-level and central actions. The acting subgroup at stage n is Nₙ₊₁. Its compact central quotient acts on functions fixed by Nₙ₊₂. Identify the characters with the rational forms of Section 5.
2. [The character application](../Manin/NilFromTubes.lean) supplies PhaseSlices from NilSplitTubes and cofinite local levels. Realize each compact character by a rational linear form and prove the squared contraction bound for the entire selected tube for every eligible vector. Provide a chart pushing forward the weighted product at each place, verify conditional Haar mass and count the exceptional places. Continue the arithmetic identifications in [Section 5](SectionFive.md) and apply Lemmas 6.2 and 6.3 on the actual charts. For [Corollary 6.4](NilMean.md) realize the quotient charts, place selection, Haar normalization and local norm estimates. The case of a single open embedding has an automatic finite clopen partition of each compact open tube.
3. For §§2–3 realize the geometric, arithmetic and analytic hypotheses of the product models. Supply the measure splitting for Corollary 3.4 and check the compact and open orbit measures with their respective normalizations. The local calculation uses connected stabilizers in (H) and (G). Character relations in (S) are treated separately.
4. For Lemmas 3.3 and 8.1 see the [parallel assignment](ArithmeticAssignment.md). Check for verified work on the separate arithmetic branch before duplicating these tasks. The arithmetic team has reported starting work in its own checkout. Check the remote before integration. Continue the remaining proof tracks after the corresponding applications are checked.

## Remaining work in §4

* Supply the arithmetic realizations for Lemmas 4.1 and 4.2 and the comparisons of Proposition 4.3. The product and full versions of (4.8) share the same arithmetic obligations.
* Identify the quotient measure of (2) with the chart pushforward in the arithmetic setting. Verify the lattice measure, the adelic measure, the data defining β and positivity of β.

## Longer sequence

* Realize finite-level subgroups and establish the case-specific comparison estimates. Complete Proposition 3.1, including the ramified assertion, and Lemma 2.1 including the cohomological identification.
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
