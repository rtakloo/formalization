# Averages on a unipotent quotient

[The application](../Manin/UnipotentAverage.lean) gives the two-test conclusion of [Proposition 6.1](https://arxiv.org/pdf/2612.37749v1#page=35) from scalar convergence, a finite sequence of measure-preserving actions with transitive first and trivial last action, a closed-span condition and local slice data. The quotient measure must be a full-support Borel probability on a compact space. The product factors must be compact Hausdorff spaces and the product must have measurable opens. The sampling measures are finite. The application uses the actual L² space. The realization of these data on the unipotent quotient remains open.

## Averaging and decay

* [SliceContraction](../Manin/SliceContraction.lean) applies the two estimates of [Section 5](SectionFive.md) after translating the average by an inverse. With a character bound a < 1 and a coset bound C/q, take ρ = max(a, 1/2) when q ≥ 4C and q > 0. Verify finiteness of the excluded small places in the arithmetic application.
* [SliceNorm](../Manin/SliceNorm.lean) iterates the bound in list order. The admissibility condition P S must record the central phase and invariance at places that will act later. The estimate does not require reordering operators. Outside the selected prime-norm places one may use empty events and identity operators. At a part with empty preimage inside the selected event one needs the zero operator.
* [SliceAveraging](../Manin/SliceAveraging.lean) proves that replacing a function on a whole slice by its normalized integral preserves the weighted integral. The weight must be constant on the slice. The Fubini statement includes empty and null slices. The product splitting at a place must be verified on the sampling measure.
* [SliceIndependence](../Manin/SliceIndependence.lean) separates the test on B from the contraction factors on S disjoint from B using the product probability. [SliceMomentBound](../Manin/SliceMomentBound.lean) bounds the integrated square by the initial squared norm times the test integral and the product of 1 − (1 − ρ²)μᵥ(Ωᵥ). [SliceDecay](../Manin/SliceDecay.lean) proves that divergence of the sum survives finite exclusions and forces the product to zero. [SliceSqueeze](../Manin/SliceSqueeze.lean) uses Cauchy–Schwarz and the total mass limit. A finite S is fixed while taking the limit in i. There is no convergence assumption uniform in S.

## The induction step

The [phase calculation](../Manin/CentralMean.lean) gives zero mean and invariance of the absolute square. Keep y fixed when acting on x. There is no assertion that y is invariant. [CylinderPartition](../Manin/CylinderPartition.lean) labels the points by their tuple of operators on the selected list. Local constancy and compactness give finitely many realized labels, each with a representative and a clopen fiber. The same partition works for all input vectors.

[LowerStageTests](../Manin/CylinderTests.lean) asks for the simultaneous limit for continuous invariant tests paired with continuous tests of finitely many coordinates. Apply it to the square on the quotient and a clopen indicator times the square on the product. Both tests are continuous. The product test uses the union of the two finite supports. [CylinderMoment](../Manin/CylinderMoment.lean) sums the resulting limits at a fixed finite set. This application needs pointwise continuous representatives with the right squared L² norm. Evaluating an equivalence class at the sampling points would not suffice.

[CylinderApplication](../Manin/CylinderApplication.lean) derives vanishing from these inputs. Constant tests give mass convergence when the quotient measure is a probability. The identity for the original integral must hold for every allowed list, including the empty one, with a single evaluation map. The local estimates apply outside a fixed finite exceptional set. This set may include the support of the test.

## From local slices to all continuous tests

[SliceTranslate](../Manin/SliceTranslate.lean) transports a normalized Haar integral by left translation. Equality of the translated sets gives equality of operators for two different representatives. [SliceLabels](../Manin/SliceLabels.lean) constructs the locally constant operator, assigning zero to unrealized parts inside the event and the identity outside. [SliceAction](../Manin/SliceAction.lean) obtains the local operator bound from contraction on nonempty slices given preservation of admissibility.

[SliceRepresentative](../Manin/SliceRepresentative.lean) inverts the map from continuous functions to L² on its image. Full support makes this inverse unique there. The total choice elsewhere is never used in the estimates. Integrate the continuous pullbacks first in the sup norm and then map the integral into L². [SliceContinuous](../Manin/SliceContinuous.lean) evaluates the translated average at a sampling point when the local action of g⁻¹t changes this point from d(g) to d(t).

[SliceSplit](../Manin/SliceSplit.lean) records the weighted product chart and action at one place. [SliceDensity](../Manin/SliceDensity.lean) supplies the integral and integrability assertions from a measurable chart pushing forward a product measure with nonnegative measurable density. [SliceIterate](../Manin/SliceIterate.lean) proves the identity for an arbitrary list of distinct allowed places by removing its head. All tail operators and the complex test remain unchanged while varying the head coordinate. Compactness and the clopen partition supply integrability at each step. This discharges the list identity in [SlicePhase](../Manin/SlicePhase.lean), which also derives the zero mean and uses the preceding stage to recover the total mass limit.

[StageBase](../Manin/StageBase.lean) derives the first stage from transitivity and the scalar test hypothesis. The masses converge and give an eventual uniform bound on the testing functionals. This suffices for uniform approximation, including on an arbitrary filter. [StageInduction](../Manin/StageInduction.lean) passes from each stage to the next by taking the closed linear span and removes the finite support restriction in the product variable at the end.

## Further deductions

[Central approximation](CentralActions.md) proves the closed-span condition from group actions, small compact subgroups and separation by characters on the compact central quotients. [StageActions](../Manin/StageActions.lean) applies this result directly to the two-test limit. [First-contact tubes](ContactTubes.md) gives the separate deductions for Lemmas 6.2 and 6.3, including the local bounds needed for the unipotent application.

## The case of a trivial torus

[The conditional mean and uniform limit](NilMean.md) use the box bound and untwisted limit of Proposition 3.1 for the zero class, a compact quotient with a fundamental domain and a local phase construction. [Split primes and poles](SplitSources.md) identifies the arithmetic and geometric inputs to the construction. The one-place operator used in this case takes the whole tube as a slice, with only one parameter value. The general parameter version of Proposition 6.1 still needs the compatibility of different parameter slices with a common partition.

## Remaining proof obligations

1. Use the action of the full subgroup Nₙ₊₁ on X at stage n. On functions invariant under Nₙ₊₂ this action descends to the compact central quotient. Realize the quotient homomorphisms, rational lifts, compact open levels and additive duality identifications for these actions.
2. Construct PhaseSlices for each finite-level nontrivial eigenfunction before choosing the product test. Use its fixed rational map from Lemma 5.1, prime-norm places with divergent event masses and one finite exceptional set. Admissible vectors after S should include zero and retain invariance at all remaining active places.
3. Identify the quotient action, full-support measure and the local weighted charts, including sampling and constancy of the weights. The two chart spaces in SliceSplit use Lean's Type 0. Use small models of the spaces in the application. The product chart equality is for all integrable functions. This does not require any convergence.
4. For later applications prove the clopen events, divergence, compact open slices, translated partitions, uniform local estimates and scalar limit. Lemmas 6.2 and 6.3 are separate results.
