# Proper models and first contact

These results concern the first four assertions of Lemma 6.2 in [v1](https://arxiv.org/pdf/2612.37749v1). They apply to a given model and its metric comparisons. The asymptotic for a split component additionally requires a uniform point estimate and control of the total measure.

## Points over the local field

Let O be the integer ring of the completed field K, with maximal ideal I and residue field k. A point of a model X over an O-algebra T is a morphism Spec T → X whose composite with the structure map is the specified scalar map. In particular the residue point includes its map of fields. [ProperPoint](../Manin/ProperPoint.lean) applies the valuative criterion to identify K-valued points of a proper model with integral sections. [Reduction](../Manin/PlaceSection.lean) restricts the unique section along O → O/Iⁿ. [ModelAction](../Manin/ModelAction.lean) proves compatibility with endomorphisms over O.

An open containing the image of the closed point contains the image of the entire section by [specialization](../Manin/LocalFactor.lean). [AffineSection](../Manin/AffineSection.lean) recovers the affine ring map and the prescribed residue map. [GenericFiber](../Manin/GenericFiber.lean) identifies every point of this fiber in the field with an integral chart point.

## Topology of a single fiber

We assume a Hausdorff topology on the field points in which the affine chart map is an open embedding for the pointwise topology on affine values. This describes the compatibility needed from the chosen local-field topology. [AffineTopology](../Manin/AffineTopology.lean) tests integrality and a prescribed residue on a finite set of algebra generators. [Each residue class is clopen](../Manin/PlaceResidueOpen.lean) even in K. The [affine congruence locus](../Manin/AffineGeneric.lean) therefore gives an open subset of the field points.

On a prescribed formally étale chart over affine space with finitely many coordinates, the [affine lifting theorem](EtaleCharts.md) gives a compact parametrizing space. Continuity and the Hausdorff property give a homeomorphism onto the full geometric fiber and show that it is closed. [PlaceModelFiber](../Manin/PlaceModelFiber.lean) also identifies every reduction on this fiber with reduction of the chart homomorphism.

## Divisors and the tube

For morphisms U → X and D → X, [schemeContact](../Manin/SchemeContact.lean) means that the first reduction factors through U and the second does not factor through D. Use U for the smooth open stratum and D for the model divisor. [A principal divisor chart](../Manin/DivisorChart.lean) specifies the divisor by a pullback square with the quotient by the local equation. This implies the factorization test over every ring, including O/I². A nonzero element of I/I² is nilpotent and detects first contact.

An automorphism over the base preserves the tube if it and its inverse restrict to both the smooth stratum and the divisor. To compare equations on different charts, [ChartOverlap](../Manin/ChartOverlap.lean) shrinks to a principal open around the common residue point. [LocalPullback](../Manin/LocalPullback.lean) extends integral evaluation to its localization. [The divisor comparison](../Manin/DivisorIdeal.lean) tests factorization over every quotient of the overlap ring to show equality of the equation ideals. [Transport to the two sections](../Manin/DivisorAction.lean) gives identical order tests and absolute values.

[The height calculation](../Manin/SchemeHeight.lean) takes local equations for the boundary, with exactly one vanishing at the residue point. On first contact every equation has nonzero generic value. All but the chosen one have absolute value one, and the chosen one has absolute value 1/q. If the logarithmic vector and the scalar height are given by the indicated model formulas, the height vector equals log(q) times the chosen basis vector, and the scalar height is q to the corresponding anticanonical exponent.

## Counting and mass

[Stratum](../Manin/Stratum.lean) uses the actual k-valued points of U as indices. A monomorphism U → X makes their fibers disjoint. [FiniteStratum](../Manin/FiniteStratum.lean) uses a finite affine subcover and finite generation on each chart to prove finiteness for a quasi-compact, locally finite type structure map.

[PlaceCell](../Manin/PlaceCell.lean) constructs the chart of a full geometric fiber and identifies its excluded second residue. The normal coordinate must vanish at the residue point. The metric comparison uses the product of the integer-ring Haar probabilities restricted to the disk, with density the norm of a regular frame coefficient whose residue is nonzero. [PlaceStratum](../Manin/PlaceStratum.lean) assembles the comparisons for one common finite measure of nonzero total mass. [ProperAtlas](../Manin/ProperAtlas.lean) assumes this comparison for every compatible transverse center on each adapted chart. The formal coefficient must still be identified with the metric frame in the application. For positive dimension d the normalized mass is

  #U(k) · (q − 1) / (q^(d+1) · μ(X(K))).

Here q is the absolute ideal norm. The chart measure uses the good-place normalization described in [PlaceTubes](PlaceTubes.md).

[The split component calculation](ModelCounts.md) gives the total mass and the error for one component with explicit geometric hypotheses and point bounds.

## Work still required

Spread out the paper's compactification, boundary strata, group action, and adapted étale charts outside a finite set. Establish the local-field topology comparison and the metric measure formula in those charts. Check that the integral translations preserve the stratum and the divisor as subschemes. Relate the scheme-theoretic tube to the open group and the model metric to the chosen heights. Supply the uniform point counts and identify the geometric components at split places. The finite cardinality result alone gives no uniform estimate.
