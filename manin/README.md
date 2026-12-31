# Manin’s conjecture for equivariant compactifications

A relative Lean 4 formalization of [Takloo-Bighash, Tanimoto and Tschinkel, arXiv:2612.37749v1](https://arxiv.org/abs/2612.37749v1). This independent Lake package shares the quadratic twists project's Lean 4.19.0 and Mathlib revision `c44e0c8`. It imports no quadratic twists results.

[Numbered results](docs/Inventory.md) · [Machine-readable inventory](Inventory.tsv) · [Coverage against the register](docs/InventoryCoverage.md) · [Section 3 progress](docs/SectionThree.md) · [Section 4 progress](docs/SectionFour.md) · [Section 5 progress](docs/SectionFive.md) · [Section 6 progress](docs/SectionSix.md)

**Scope.** We prove conditional analytic and geometric deductions on abstract data. The arithmetic realizations of Theorems 1 and 2 remain open in all three cases. See the [dependency register](Dependencies.tsv) for the present subset of the paper and the [source audit](docs/Sources.md) for the height inequality. The [ideal-counting audit](docs/IdealSources.md) covers ray classes and their normalization.

## Latest checkpoint

[The unipotent count from local measures](docs/NilMeasures.md) derives the two volume estimates and positivity from restricted product presentations for Lemma 3.3. [The combined theorem](Manin/NilFromPlaces.lean) includes uniform sharp and smoothed counting with bounded locally constant factors at finitely many places. [The residue application](docs/NilResidues.md) proves the required tube mass and contraction estimates from one local partition and the action identities. The arithmetic presentations, geometric measure comparison, group actions and residue models remain open.

[The conditional proof of Corollary 6.4](docs/NilMean.md) gives the weak limit and uniform convergence of the sums over the lattice. It applies to complex tests with the group height, the two volume estimates, quotient and action data and one-place hypotheses. It includes the passage to the quotient via a fundamental domain, the enlarged box bound, the proof of equicontinuity and the upgrade from weak to uniform convergence. [The application at the identity](Manin/NilEnd.lean) gives the conditional distribution, density and counting results in positive rank. [Uniformity over all translates](docs/NilTranslates.md) holds for each fixed pair of continuous angular tests and for continuous height weights with compact support on the positive ray. [Reciprocal divergence for completely split primes](docs/SplitDivergence.md) follows from elementary ideal counting in Lean. A [nonzero section vanishing at a rational point](docs/BoundaryPole.md) has a pole along a boundary component under the stated hypotheses on the compactification. The [Galois application](Manin/NilFromGalois.lean) still requires the local arithmetic and geometric models.

[The central character estimates](docs/SectionFive.md) use one rational direction at almost every finite place. Lean checks the bracket, integral polynomial and conductor calculations with explicit BCH, model and character hypotheses. [The conditional application of Proposition 6.1](Manin/StageActions.lean) gives the joint limit for all continuous tests from the scalar limit, [central actions and finite levels](docs/CentralActions.md) and one-place slice data. The closed-span condition follows by Fourier approximation. [Lemmas 6.2 and 6.3](docs/ContactTubes.md) include the tube mass and both shell estimates under explicit reduction, character and point-count hypotheses. [Section 6](docs/SectionSix.md) records the remaining quotient and chart realizations.

[Proposition 3.1 on product models](Manin/AdelicVolume.lean) derives the box bound and both continuous-test limits. Each product test may use a different exceptional set. [The zero class](Manin/VolumeInputs.lean) supplies the two volume inputs of §4. [The Peyre measure](Manin/PeyreVolume.lean) is constructed from normalized local probabilities and a mass product. [The deletion tail](Manin/DeletionTail.lean) handles summable families of exceptional events. Realizing the models, splittings and arithmetic measures of the paper remains open.

[The local calculation](Manin/PairedReduction.lean) gives the integral mass and both first-contact bounds of §3 from a single system of reduction fibers, a numerical order formula and a cover of the exceptional set. The [local sources](docs/LocalSources.md) explain which geometric and arithmetic identifications are outstanding. [The density argument](Manin/VolumeDensity.lean) gives the full continuous-test limit from product-test limits and the uniform translated bound. [The Artin calculation](Manin/ArtinFactors.lean) compares the two normalizations given the local and global factor identities.

[The field application](Manin/FieldLimit.lean) proves the translated box bound and the full normalized main term of Lemma 3.3 from the local estimates and ideal counts. [Vanishing](Manin/FieldVanishing.lean) treats a missing coordinate and nontrivial ideal twists with explicit analytic hypotheses. [The bounded Borel identity (3.5)](Manin/BorelFields.lean) uses the constructed restricted measure and the actual ideal indices. It needs no twisted mean. The scalar product is unordered, and the regularized measures converge in variation along the chosen listing.

[The ordinary count](Manin/FieldCounts.lean) uses a direct proof for absolute degree one and the indicated ray class estimate in higher degrees. [The conditional proof for Hecke characters](Manin/HeckeApplication.lean) groups the series by norm and applies the simple-pole Tauberian statement. The [analytic source notes](docs/HeckeSources.md) distinguish the external results from the remaining character, comparison and residue identifications. Lemmas 3.3 and 8.1 remain open at the arithmetic level.

[Equation (4.8)](Manin/VagueSlice.lean) now holds for arbitrary compactly supported continuous complex tests, conditionally on the interior ray limits, box estimates and the geometric and measure data. The proof identifies the rescaled measure with the normalized pushforward and uses local mass bounds on a common compact support.

[Case (G) of the comparison](Manin/FromGroup.lean) reduces the common conclusions to the uniform periodized estimate, the boundary volume results and the arithmetic data. Lean proves [the complex group identity (4.3)](Manin/ComplexGroup.lean), constructs [normalized finite-level tests](Manin/RightLevel.lean) given arbitrarily small level subgroups, and derives [the inverse-height and counting bounds](Manin/GroupUpper.lean) independently of the translated limit.

[The adelic comparison application](Manin/FromAdelic.lean) supplies the actual integral in (4.4), β positivity and clopenness from [the explicit inputs](Manin/AdelicData.lean). The deduction of (4.5) uses the trivial-character limit of Proposition 3.1 on the clopen Brauer restriction and the lattice measure identity. [The finite character sum](Manin/Brauer.lean) and its [integrated form](Manin/BrauerVolumes.lean) are also proved. The arithmetic group identification and the proof of Proposition 3.1 remain open.

[The metric transfer](Manin/ShiftedLimits.lean) gives the compact family version of (4), (5), closures, positivity and the count for the new metric using estimates for the old metric. It also transfers the stronger moving-direction statement when available. The [metric identities](Manin/MetricTransfer.lean) and target quotient normalization remain hypotheses.

[The comparison argument](Manin/FromComparison.lean) now gives (4) uniformly on compact interior directions, (5), the closure statements, positivity and the asymptotic count for the given metric. It takes the smoothed bound, the adelic mean limit, the comparison error and the geometric data as inputs. A separate implication gives the moving-direction limit under the stronger comparison. [Remaining work](docs/Next.md) includes the arithmetic metric identities, the arithmetic realization of both comparisons and the separate argument for (S).

[The common §4 argument](Manin/FromTranslated.lean) derives (5), the rational closure equalities, positivity and the asymptotic count from fixed interior rays of (4.1), uniform box estimates and geometric and measure data. [The generator version](Manin/FromGenerators.lean) supplies positivity of α and the translate in (1.6) using the same finite family. It constructs the transverse Haar factor. The identification with the paper’s lattice and adelic measures remains open.

The [proof of product-test convergence](Manin/ProductLimit.lean) handles the boundary, compact domination and log normalization, including rank one. A count of Lean theorems does not indicate how many numbered results are complete.

## Earlier reductions

* [The slice](Manin/Slice.lean) is compact if the chosen class lies in the interior of the cone in a finite-dimensional real normed space. A closed ball of radius r inside the cone gives the bound ‖t‖ ≤ 1/r on the slice. Applying this to −K requires Lemma 1.2 and the interpretation of bigness.
* [The continuous test limit](Manin/Specialization.lean) implies the normalized counting limit by taking both tests to be 1. The sentence following [equation (5)](https://arxiv.org/pdf/2612.37749v1#page=4) matters because the second test may lack compact support. [Positivity of the leading coefficient then gives asymptotic equivalence](Manin/Counting.lean).
* [The cutoff argument](Manin/Tail.lean) takes a limit for each fixed positive integer n and controls the remainder by C exp(−n). The [application](Manin/Truncation.lean) uses the actual points with −n ≤ log H(x) − log B ≤ 0. The theorem `count_asymptotic_of_truncation` supplies the earlier hypothesis `Formula5 D` with a proof for the same D. Its remaining proof arguments are `SlabLimits D`, `TailBound D` and positivity of αβτ.
* [The two §4 estimates](Manin/SectionFour.lean) now follow from interval convergence, compact control, a uniform box mass bound and a strip covering estimate. The latest checkpoint supplies these inputs conditionally. The combined count also needs positivity. See the [proof obligations](docs/SectionFour.md).

Compactness of the slice now contributes to the support bound. The construction and normalization of the arithmetic slice measure remain open.

## What the data mean

`CountingData` includes positive heights, finite windows with membership exactly H(x) ≤ B, and positive rank b. The open orbit's rational points, adelic space and real dual Picard space are parameters. β is a real coefficient. α and τ are the total masses of finite measures supplied with the data. The arithmetic construction must identify β with the cohomological order, the slice measure with normalized quotient measure, and the adelic measure with the appropriate restriction of Tamagawa measure. It must verify the height coordinate identity, count finiteness and integrability of continuous tests. Finite mass alone does not imply integrability of unbounded tests.

In [§4, pp. 31–32](https://arxiv.org/pdf/2612.37749v1#page=31), use the Brauer set first. Apply the limit to supported tests to identify the closure of rational points. Only then transfer to the closure measure in (5). The abstract deductions apply to either specified measure. The combined theorems identify the two under the stated geometric and support hypotheses.

**Scope question for the authors.** The basis and normalization on pp. 2–3 presuppose positive Picard rank. For instance, taking H = G in case (H) appears to allow a point, where κ = 0 and the slice at 1 is empty. We require b ≥ 1 explicitly. No rank-zero result is claimed.

## Reproduce

From this directory with elan, Git and Python 3.9 or later, fetch the pinned build cache on a fresh checkout and run the checks.

```sh
lake exe cache get
python3 check.py
```

`python3 check.py --plan` checks the dependency register, source conventions and inventory consistency. The full command also builds the library and runs [Audit.lean](Audit.lean), which enumerates imported project declarations, checks transitive axioms, verifies that direct references between registered theorems are represented by dependency paths, and prints selected theorem types. Ordinary arguments such as `SlabLimits D` remain mathematical assumptions even when the axiom audit is clean. The register gives intended dependencies including future applications. It is a partial work plan, not a proof extracted from Lean. See [the working protocol](AGENTS.md).

[Initial verification and open questions](docs/Checkpoint.md)
