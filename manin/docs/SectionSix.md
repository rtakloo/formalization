# Averages on a unipotent quotient

[Proposition 6.1](https://arxiv.org/pdf/2612.37749v1#page=35) has a conditional proof of vanishing for a nontrivial central phase. The reduction uses an arbitrary filter of finite measures and an independent probability measure on each coordinate. The scalar limit, induction through the central series and arithmetic applications remain separate obligations.

## Averaging and decay

* [SliceContraction](../Manin/SliceContraction.lean) applies the two estimates of [Section 5](SectionFive.md) after translating the average by an inverse. With a character bound a < 1 and a coset bound C/q, take ρ = max(a, 1/2) when q ≥ 4C and q > 0. Verify finiteness of the excluded small places in the arithmetic application.
* [SliceNorm](../Manin/SliceNorm.lean) iterates the bound in list order. The admissibility condition P S must record the central phase and invariance at places that will act later. The estimate does not require reordering operators. Outside the selected prime-norm places one may use empty events and identity operators. At a part with empty preimage inside the selected event one needs the zero operator.
* [SliceAveraging](../Manin/SliceAveraging.lean) proves that replacing a function on a whole slice by its normalized integral preserves the weighted integral. The weight must be constant on the slice. The Fubini statement includes empty and null slices. The actual product splitting at a place and evaluation of the translated operator are still required.
* [SliceIndependence](../Manin/SliceIndependence.lean) separates the test on B from the contraction factors on S disjoint from B using the product probability. [SliceMomentBound](../Manin/SliceMomentBound.lean) bounds the integrated square by the initial squared norm times the test integral and the product of 1 − (1 − ρ²)μᵥ(Ωᵥ). [SliceDecay](../Manin/SliceDecay.lean) proves that divergence of the sum survives finite exclusions and forces the product to zero. [SliceSqueeze](../Manin/SliceSqueeze.lean) uses Cauchy–Schwarz and the total mass limit. A finite S is fixed while taking the limit in i. There is no convergence assumption uniform in S.

## The induction step

The [phase calculation](../Manin/CentralMean.lean) gives zero mean and invariance of the absolute square. Keep y fixed when acting on x. There is no assertion that y is invariant. [CylinderPartition](../Manin/CylinderPartition.lean) labels the points by their tuple of operators on the selected list. Local constancy and compactness give finitely many realized labels, each with a representative and a clopen fiber. The same partition works for all input vectors.

[LowerStageTests](../Manin/CylinderTests.lean) asks for the simultaneous limit for continuous invariant tests paired with continuous tests of finitely many coordinates. Apply it to the square on the quotient and a clopen indicator times the square on the product. Both tests are continuous. The product test uses the union of the two finite supports. [CylinderMoment](../Manin/CylinderMoment.lean) sums the resulting limits at a fixed finite set. This application needs pointwise continuous representatives with the right squared L² norm. Evaluating an equivalence class at the sampling points would not suffice.

[CylinderApplication](../Manin/CylinderApplication.lean) derives vanishing from these inputs. Constant tests give mass convergence when the quotient measure is a probability. The identity for the original integral must hold for every allowed list, including the empty one, with a single evaluation map. The local estimates apply outside a fixed finite exceptional set. This set may include the support of the test.

## Remaining proof obligations

1. Split each weighted measure into the outside parameters and local Haar measure. Prove the pointwise whole-slice averaging formula and iterate the replacement. The actual complex test must omit the selected coordinates, even if its absolute square is constant.
2. Construct the operators using normalized Haar measures, prove independence of the chosen pair in each part and preserve the phase and remaining level invariance. Verify the continuous representatives and the L² identification. Check the split into the active prime-norm places and all other coordinates.
3. Deduce the constant stage from the scalar limit. Supply finite-level approximation, Fourier approximation on the central quotients, the nontriviality of each nonzero phase and induction to the nilpotence length. Pass to all continuous tests using convergence of the masses.
4. For the later applications supply the clopen events, divergence, compact open slices, translated partitions, uniform local estimates and the scalar limit. Lemmas 6.2 and 6.3 are separate results.
