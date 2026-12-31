# Affine étale coordinates for Lemmas 6.2 and 6.3

[The finite-place theorem](../Manin/PlaceEtale.lean) treats the entire residue fiber of a fixed affine chart. Let O be the integer ring in the completion of the number field, with maximal ideal I. The coordinate ring A is formally étale over O[Xᵢ], with finitely many coordinates. A point g with values in O/I must restrict to the residue map on O. An [integral point](../Manin/EtalePoint.lean) above g is a ring homomorphism A → O which fixes the coefficients and has reduction g. We use the topology of pointwise convergence on A.

## Lifting the fiber

[Adic completeness](../Manin/PlaceAdic.lean) follows from compactness of nested closed cosets and the decay of the absolute values of powers of a uniformizer. [Formal smoothness](../Manin/EtaleLift.lean) lifts the residue point through successive square-zero kernels. Taking the limit pointwise yields an algebra map, with all the ring laws checked by separation. [Formal unramifiedness](../Manin/EtaleUnique.lean) gives agreement modulo Iⁿ whenever the base coordinates agree modulo Iⁿ and the two maps agree on the full residue algebra modulo I. Thus the [lift over a given base map](../Manin/EtaleFiber.lean) is unique.

[Centering](../Manin/EtaleCenter.lean) chooses a lift bᵢ of every residue coordinate, choosing zero whenever the residue is zero. The [homeomorphism](../Manin/EtaleHomeo.lean) maps a tuple x of elements of I to the unique integral point above g with coordinates bᵢ + xᵢ. Two different residue points above the same coordinate tuple are treated in separate fibers. To check [continuity](../Manin/EtaleContinuous.lean), take simultaneous pointwise limits along an ultrafilter using compactness of O. The limits form a ring homomorphism with the prescribed base and residue, so uniqueness identifies it. The inverse reads off the coordinates and subtracts bᵢ.

## Contact and height

[Full reduction](../Manin/EtaleReduction.lean) modulo Iⁿ on this fiber is determined by the reductions of the coordinates. For n = 2 all these coordinates are locally constant after reduction. Finiteness of their index set produces one neighborhood on which every element of A has constant reduction. This also applies to the local boundary equation.

[The equation test](../Manin/PlaceEquation.lean) applies at every point of this affine fiber. If the equation vanishes at g and its second reduction is nonzero, its absolute value is the reciprocal of the ideal norm. Multiplication by an integral unit preserves the vanishing test. A regular frame coefficient with nonzero residue has absolute value one throughout the fiber.

## Split-place principal part

In [the split specialization](../Manin/PadicEtale.lean), the normal coordinate reduces to zero and the transverse residues admit arbitrary lifts. Every regular element of A preserves normal congruences. This includes congruence under every homomorphism from the p-adic integers since its kernel is zero or a power of the maximal ideal. Values outside the normal residue disk are immaterial.

[The principal-part theorem](../Manin/PadicPrincipal.lean) takes a regular numerator a with g(a) nonzero. Each contact point must be represented by an integral point with the stated coordinates and pole expression. Uniqueness identifies it with the constructed lift. The resulting numerator has a common nonzero reduction and the congruences required by [the split disk argument](PadicDisk.md).

## From an affine chart to the volume input

[The product disk](../Manin/PlaceDiskEquiv.lean) uses d−1 transverse coordinates and one normal coordinate. The application assumes d ≥ 1. The normal coordinate equals the boundary equation throughout the fiber. The others are translated by their centers.

[The metric theorem](../Manin/PlaceMetric.lean) assumes a homeomorphism from these affine points to a full geometric residue fiber of the compactification. Its exceptional label must agree with the zero test for the boundary equation modulo the square of the maximal ideal. The theorem constructs the coordinates before the metric comparison. It then takes as input the coordinate formula for the same metric measure on that full fiber, using the norm of a regular coefficient with nonzero reduction. [Transport](../Manin/LocalDiskTransport.lean) uses the unnormalized restriction of the product of the additive measures. This yields the coordinate input LocalModelDisk for Lemma 6.2.

Measurability of the fiber and the zero test alone do not imply local constancy of the global second reduction. [Gluing](../Manin/LocalGluing.lean) combines locally constant reductions on finitely many disjoint clopen fibers. It keeps the first residue point as a tag and records the complement separately. Applying this to geometric reductions requires the compatible identifications on those fibers.

[The assembled calculation](../Manin/LocalAtlasMass.lean) derives clopenness and the normalized first-contact mass directly from separate full-fiber comparisons. Take one tag per residue point, even when it belongs to several affine opens. In each fiber pull back the full second reduction along the inverse geometric identification. The excluded value here tests contact of order at least two. The exceptional points in Lemma 6.3 concern the numerator instead. All the comparisons must use the same raw local measure. Normalization divides the summed mass by the total mass of the compactification.

## Remaining comparisons

[The proper model argument](ProperModel.md) gives the geometric fiber identification for a prescribed model and compatible affine point topology. It also constructs the order test from the pullback square for a divisor.

Construct the integral affine charts of the compactification, with a normal variable defining the chosen boundary and no other boundary through the residue point. Identify the open orbit with the punctured part of each adapted chart. Verify the metric measure in these coordinates, including the local normalization in [the volume calculation](PlaceTubes.md). Establish the pole expression after spreading out, count the exceptional residue points uniformly, and identify the action on full reductions. The affine homeomorphism alone leaves the measure comparison open.
