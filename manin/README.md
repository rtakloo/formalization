# Manin’s conjecture for equivariant compactifications

A relative Lean 4 formalization of [Takloo-Bighash, Tanimoto and Tschinkel, arXiv:2612.37749v1](https://arxiv.org/abs/2612.37749v1). This independent Lake package shares the quadratic twists project's Lean 4.19.0 and Mathlib revision `c44e0c8`. It imports no quadratic twists results.

[Numbered results](docs/Inventory.md) · [Machine-readable inventory](Inventory.tsv) · [Section 3 progress](docs/SectionThree.md) · [Section 4 progress](docs/SectionFour.md)

**Scope.** We prove conditional analytic and geometric deductions on abstract data. The arithmetic realizations of Theorems 1 and 2 remain open in all three cases. See the [dependency register](Dependencies.tsv) for the present subset of the paper and the [source audit](docs/Sources.md) for the height inequality. The [ideal-counting audit](docs/IdealSources.md) covers ray classes and their normalization.

## Latest checkpoint

[The volume bound and twisted limit](Manin/RowVolumes.lean) now follow from the two local estimates in Lemma 3.3 and [valid prime coordinates](Manin/PrimeRows.lean). The proof enumerates primes, accounts for all residue degrees and separates the finite exceptional integrals. [The arithmetic realization](Manin/ArithmeticRows.lean) accepts conductor-compatible moduli and uses the [one-dimensional estimates](Manin/IdealCoordinates.lean). [The deleted-prime calculation](Manin/ExceptionalPrimes.lean) groups the residue factors by exceptional place. The full arithmetic application, unordered product and bounded Borel identity remain open.

[The restricted product measure](Manin/RestrictedMeasure.lean) is constructed for an enumerated family with positive summable reference-mass errors. [The volume bound and twisted limit](Manin/ContactVolumes.lean) use both cylinder identities proved from that measure. [The local calculation](Manin/RowContacts.lean) now constructs their [series data](Manin/ContactSeries.lean) from the variation estimate and the prime coordinates. The [factorization of ideals away from a modulus](Manin/IdealFactors.lean) and [expansions of their log norms and character weights](Manin/IdealEuler.lean) provide arithmetic inputs toward those hypotheses.

[The tensor argument](Manin/TensorTest.lean) now applies to all continuous compact tests, including the zero-dimensional case, given the one-dimensional estimates. [The finite-place expansion](Manin/GoodVolumes.lean) supplies the grouped coefficient and a bounded limiting function under the Euler indexing and regularization hypotheses. [Translated volumes](Manin/TwistedProduct.lean) follow when the two finite cylinder formulas and limits are supplied. The [Section 3 notes](docs/SectionThree.md) list the remaining arithmetic and measure identifications.

[Regularization in Lemma 3.3](Manin/PrimeContacts.lean) gives convergence in total variation along a fixed enumeration, conditional on the local degree, variation and summability assumptions. The proof also tracks the grouped masses and the action on translated limits. [Geometric inversion](Manin/FiniteCancel.lean) cancels the corrections over every finite initial segment when the coefficients have norm strictly below one. [Orthant support](Manin/Orthant.lean) passes to the limiting measure, and [the exhaustion reduction](Manin/Exhaustion.lean) gives the translated limit assuming stabilization, pointwise exhaustion and the ideal limit. The full restricted product identity (3.5) and the arithmetic inputs remain open.

[The one-dimensional argument of Lemma 3.3](Manin/IdealLimit.lean) now covers weighted ideal sums against arbitrary compactly supported continuous tests. [The rational calculation](Manin/RationalIdeals.lean) proves the limit for positive integers and characters modulo every positive modulus. [The higher-degree calculation](Manin/DeletedPrimes.lean) uses the specified narrow class estimate and proves the deleted Euler product identity on ideals. [Corollary 3.4](Manin/PlaceBoxes.lean) follows for the specified product decompositions and volume hypotheses. The analytic, geometric and arithmetic inputs to Proposition 3.1 remain open.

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
