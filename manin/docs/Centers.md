# Coordinate centers and the open orbit

## The full chart comparison

In [the ambient calculation](ModelCounts.md) and [the adapted divisor calculation](ProperModel.md), it suffices to realize the raw metric in one set of centered coordinates per chosen residue chart. [CenterMetric](../Manin/MetricCenter.lean) records the coordinate lift, the scalar point represented by each integral homomorphism, and the expression of the restricted measure in these coordinates.

[ChartCenter](../Manin/ChartCenter.lean) computes the change of center for two parametrizations of the same fixed affine coordinates. Write their common coordinate map as c. If c(E(q)) = a + q and c(L(q)) = b + q, then L⁻¹(E(q)) = a − b + q. [DiskShift](../Manin/DiskShift.lean) transfers translation invariance of the product Haar measure to the disk. The two frame densities equal one because the coefficient has nonzero residue. The same integral homomorphism gives the same point in the local field, so [the pushforwards agree](../Manin/EtaleShift.lean).

[CenterAtlas](../Manin/CenterAtlas.lean) applies this identity on the **full residue disk**. A shift in the normal coordinate can change the order of the equation. For the contact calculation the final parametrization leaves the normal equation unshifted. The argument does not compare two different choices of regular functions on an overlap. It still needs the initial metric law at each point.

## The open orbit

Let G be the open orbit, D the specified divisor, W the rest of the boundary and U the chosen stratum of D disjoint from W. Assume the indicated underlying images cover the model, with proper boundary models and surjections on stalks at their inclusions. These conditions hold for a cover by the open orbit and the indicated closed subschemes of a proper model.

[OrbitContact](../Manin/OrbitContact.lean) uses the valuative criterion twice. If a local-field point factors through a proper boundary model, its integral extension there becomes the unique extension in the ambient model and every reduction still factors. For D this contradicts the second reduction test. For W it contradicts the first reduction lying in U. Field-point factorization then places every first contact in the open orbit. The geometric contact set is exactly the image of its preimage on G.

[OrbitCondition](../Manin/OrbitCondition.lean) assumes the metric restricts on the group to the pushforward of the group measure with density exp(−H), with H the **logarithm** of the scalar height. This is the local identity required for the unipotent case. When H is constant on the tube, the conditional group measure pushes forward to the conditional geometric measure. This needs no claim about the mass of the boundary. One must establish positive finite tube mass before interpreting the result as a probability.

The application still needs the good integral models of these subschemes, the cover and disjointness after spreading out, the chosen topology and metric law, and the group measure and height identifications. In the split component argument, U must be the selected open part away from every other component.
