# From the metric on a residue disk to first contact

[The local application](../Manin/PadicApplication.lean) constructs the residue data used in [Corollary 6.4](NilResidues.md) for one split place. Start with mutually disjoint residue charts and a continuous pole function on the open group. On each good cell the function is the regular numerator divided by the mth power of the original normal coordinate x. The pole order satisfies 0 < m < p. All cells require a measure comparison, including the ones where the numerator vanishes after reduction.

## Which measure is used

In §2 of v1 the single-place metric measure is defined in local coordinates by multiplying the additive product measure by the norm of the coordinate tangent wedge. The finite-place additive measure gives the ring of integers mass equal to the inverse square root of the norm of the different. The split-place calculation uses Haar probability on ℤₚ. Matching the two requires the local isometry and the normalization of the different. No global Artin factor enters the raw measure of one cell.

[The frame calculation](../Manin/PadicFrame.lean) takes the local weighted coordinate formula on the punctured disk. Its frame coefficient represents the coordinate tangent wedge in an integral frame for the anticanonical bundle. It preserves congruences and is a unit at x = 0 for every allowed tangential coordinate. These facts imply its norm is one everywhere needed. This coefficient is independent of the pole numerator in Lemma 6.3, which may vanish at exceptional points.

The origin x = 0 belongs to the boundary of the open orbit. On the group itself one can use the [punctured disk](../Manin/PadicPuncture.lean). Removing the origin preserves the additive measure and leaves all first contacts. The [disk hypothesis](../Manin/PadicDisk.lean) requires the coordinate identities only on the supplied domain, which may also be the full disk if working on the compactification.

## The normal coordinate

First contact means reduction to zero modulo p and nonzero reduction modulo p². [Multiplication by p](../Manin/PadicScale.lean) identifies the ring with the zero residue disk. Its pullback measure is translation invariant and the disk has mass 1/p. Haar uniqueness therefore gives the scaling factor. [Restriction to order one](../Manin/PadicJacobian.lean) gives the same factor with the normal unit measure, and the product identity transfers this factor to the transverse measure exactly once.

[The change of coordinates](../Manin/PadicDiskRaw.lean) passes the pole expression from x to pw. The [centered chart results](PadicCharts.md) then supply the mass, the uniform residue law and the translations in the normal coordinate. A [character with kernel ℤₚ](../Manin/PadicPhase.lean) is continuous and has modulus one by reduction to finite levels. With continuous f this gives integrability for the conditional measure for either sign of the character.

[Joint polynomial approximation](../Manin/PadicJoint.lean) treats all tangential coordinates at once. Pointwise limits on the centered disk of integral polynomials in all coordinates preserve the normal congruences and give a single reduction at the center. A regular quotient also works when its denominator is a unit there. To apply this to the pole numerator one must still verify nonvanishing at the chosen center.

## Topology and normalization

[The normal parameter](../Manin/PadicContact.lean) has norm 1/p precisely on first contact. This gives the logarithmic vector and height from the model metric. For stability, the action must permute the chosen disks and multiply normal parameters by units. The clopenness lemma uses globally continuous normal coordinates. A continuous coordinate on a clopen residue fiber can be extended by zero off the fiber.

The punctured fibers need only be open on the group. With full support of the metric measure, [the compactness argument](../Manin/PadicCompact.lean) shows that every point of an open contact cell belongs to the image of the compact parameter shell. Otherwise the open complement of that image in the cell would have positive mass, contradicting the chart law. The [finite union](../Manin/PadicCompactTube.lean) is compact and open.

[The relative mass calculation](../Manin/PadicDiskMass.lean) divides by the total mass of the given ambient space. Apply it on the whole compactification, or identify the mass on the open group with the total mass by proving the boundary has measure zero.

## Still to identify

Construct the actual integral charts, match the coordinate measure to the same raw inverse-height measure used in the group action, and prove the frame and numerator hypotheses. Identify the local character and its function with the global layer action. Verify the point counts, the full support and continuity hypotheses, the action on the chosen disks and the local metric identities. These are separate from the local residue construction.
