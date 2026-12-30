# Formalization handoff

Use [the numbered inventory](Inventory.md) for paper coverage and [Dependencies.tsv](../Dependencies.tsv) for individual deductions. The register is an acyclic work plan. Lemmas listed as checked can still have ordinary hypotheses. Keep an actual application with the discharged premise removed, and inspect its type.

## Current theorem

[Section 3](SectionThree.md) now includes the [field-level main term](../Manin/FieldLimit.lean), [vanishing](../Manin/FieldVanishing.lean) and [bounded Borel identity](../Manin/BorelFields.lean). These apply to the constructed restricted product. The Borel identity uses only bounds on the twisted ideal weights. The degree-one count is direct. The higher-degree branch needs the narrow ray class estimate and identification of its coefficients. [The conditional cancellation theorem](../Manin/HeckeApplication.lean) uses the regular part of the deleted zeta series, the comparison with two global zeta integrals and an external Tauberian theorem.

Read [the arithmetic source notes](IdealSources.md) and [the analytic source notes](HeckeSources.md) before marking any arithmetic application complete. A name such as `TateComparison` does not assert that the function has been realized as an idèle integral. For a finite conductor the allowed exponents can be increased without changing prime support.

[vagueSlice_of_translated](../Manin/VagueSlice.lean) proves (4.8) for all compactly supported continuous complex tests, using the actual normalized pushforward. It takes the fixed interior ray limit, uniform boxes, pairing, cone support, nonnegative β and chart normalization as inputs. In this application the measure D.omega must be the restriction to the Brauer set. The argument for (5) uses the product-test consequence directly.

[commonLimits_of_periodComparison](../Manin/FromGroup.lean) supplies the smoothing family and its bounds in (G). Its open comparison is the difference of a periodized integral and the adelic mean on compact interior direction families. Use small compact open subgroups at the finite places and the identity at infinity. Choose the fixed bump neighborhood inside the common kernel of the surviving characters. Identify the group measure with the Tamagawa normalization, prove the density identity and identify the boundary chart, with unit mass on the trivial lift space.

[commonLimits_of_adelicComparison](../Manin/FromAdelic.lean) supplies the explicit adelic mean in the transfer to the changed metric. For (H) and (G), [AdelicData](../Manin/AdelicData.lean) includes the uniform bound and untwisted limit of Proposition 3.1, the normalized chart for the boundary and lift coordinates, nonzero effective boundary classes, the continuous unramified evaluations, β equal to their group order and the Brauer restriction of the ambient measure. The compact comparison yields the common conclusions. A separate deep comparison yields the additional moving limit in (H). The solvable case uses its own argument.

The chart for the comparison is distinct from the target anticanonical chart. The old metric supplies the smoothing estimates and height lower bounds. [MetricShift](../Manin/MetricTransfer.lean) records the displacement and measure identities. All arithmetic realizations are open.

The register records uses of earlier implications. When an application supplies a proof of a hypothesis, the old implication still has an edge to that input. For example, `common-comparison` supplies the translated and box estimates that `common` takes as arguments. Inspect the actual application types in [the Lean audit](../Audit.lean) for residual hypotheses.

## Next parallel assignments

Continue Proposition 3.1 and Lemma 3.2, [v1 pp. 21–26](https://arxiv.org/pdf/2612.37749v1#page=21).

1. Extend both limits of Proposition 3.1 from products of local continuous tests to all continuous adelic tests. Use separation by the coordinate maps and the uniform translated bound to pass to the closure. Obtain the real untwisted input of §4.
2. Prove the local estimates from the integral mass, first-contact terms and exceptional events of Lemma 3.2. Keep the geometric, reduction and residue inputs explicit. Account for higher intersection multiplicities and all codimension-two exclusions.
3. Compare the adelic measure on the open orbit with the constructed restricted products as S grows. Include the global factor and the Artin and Peyre measure normalizations. Verify the Brauer purity criterion and identify the twists on the field coordinates.
4. Continue the source applications for Lemmas 3.3 and 8.1. Supply the concrete narrow classes and residues, the unitary idèle class character and the local analytic comparison factors. Discharge the internal premises in the field applications, including the identification of the degree-one contact terms with the equal-norm condition.

## Remaining work in §4

* Supply the arithmetic realizations for Lemmas 4.1 and 4.2 and the comparisons of Proposition 4.3. The product and full versions of (4.8) share the same arithmetic obligations.
* Identify the quotient measure of (2) with the chart pushforward in the arithmetic setting. Verify the lattice measure, the adelic measure, the data defining β and positivity of β.

## Longer sequence

* Realize finite-level subgroups and establish the case-specific comparison estimates. Complete Proposition 3.1, including the ramified assertion, and Lemma 2.1 including the cohomological identification.
* Realize the geometric and adelic data in §§1–3. Check positive rank and the point case. Record each external result with exact normalization and verified source. Follow the independent branches for (S), (H), (G), the fiber results, examples and Appendix A. Compare every result with its v1 statement, including all subsidiary conclusions, before marking it finished.
* Run the full checks and an independent mathematical review at each checkpoint. Commit only verified project work on the dedicated branch. If the remote advances unexpectedly, preserve both histories and inspect the difference before integrating.
