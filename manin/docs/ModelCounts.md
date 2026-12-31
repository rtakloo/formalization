# Split components and total volume

These calculations concern Lemma 6.2 of [v1](https://arxiv.org/pdf/2612.37749v1). The measure is the raw local measure used in [the first-contact calculation](ProperModel.md). The asymptotic concerns one component at a split place. If several components lie over the base divisor, summing them would change the leading coefficient.

## Total mass on the proper model

Let X be the proper model of relative dimension d ≥ 1, with integer ring O and residue field k of size q. Use an affine étale chart at every k-point of X, including intersections and singularities of the boundary. The ambient model must admit the prescribed charts there. [SmoothFiber](../Manin/SmoothFiber.lean) allows all coordinates to have arbitrary residue centers and constructs the clopen fibers. As in the adapted charts the metric hypothesis compares a single measure with the pushforward of the product of integer-ring Haar probabilities on the disk, weighted by the absolute value of a unit frame.

[AtlasVolume](../Manin/AtlasVolume.lean) gives mass 1/qᵈ to each full fiber. [AtlasFinite](../Manin/AtlasFinite.lean) uses the strict positivity of this real number to exclude infinite measure on a fiber before adding the extended measures. [ModelVolume](../Manin/ModelVolume.lean) consequently gives a finite measure and the identity

    μ(X(K)) = #X(k) / qᵈ.

The finite partition follows from properness and finite generation. An empty set of residue points gives mass zero. Nonvanishing for normalization follows separately from an open orbit.

## Counting field-valued points

For a closed subscheme Z of Y and its open complement U, [ScalarComplement](../Manin/ScalarComplement.lean) proves #U(k) + #Z(k) = #Y(k) by testing factorization of each field point. This uses the residue field at its image and keeps track of the scalar map O → k. A field point sees only the underlying image of the subscheme. A second reduction modulo the square of the maximal ideal can detect nilpotents and still uses the scheme-theoretic divisor.

[ScalarAffine](../Manin/ScalarAffine.lean) counts points on an affine space over O by evaluation of the coordinate variables. In the unipotent case supply an isomorphism over O of the open orbit with affine d-space and a complementary closed boundary W. The spread of that isomorphism is an application obligation. If #W(k) ≤ A₀ (π_d − qᵈ), where π_n denotes the cardinality of projective n-space, then [OrbitVolume](../Manin/OrbitVolume.lean) gives

    1 ≤ μ(X(K)) ≤ 1 + 2 A₀ / q.

## The component estimate

Choose a single closure Y and let U be its smooth open stratum away from all other components. Let Z be the deleted closed subscheme of Y. Put n = d − 1. The hypotheses of [ScalarEstimate](../Manin/ScalarEstimate.lean) are

    |#Y(k) − π_n| ≤ B qⁿ / √q + C qⁿ / q
    #Z(k) ≤ A (π_n − qⁿ).

They give |#U(k) − qⁿ| ≤ (B + 2C + 2A + 2) qⁿ / √q. With |μ(X(K)) − 1| ≤ R / q and q ≥ 2R, [SplitModelMass](../Manin/SplitModelMass.lean) bounds the absolute difference between the normalized contact mass and 1/q by

    (2R + 1) (B + 2C + 2A + 3) q^(−3/2).

The orbit calculation supplies R = 2A₀. For curves, [SplitPoint](../Manin/SplitPoint.lean) treats the case where the chosen open stratum is isomorphic over O to the base. Its residue count is one and the error constant reduces to 2R + 1.

## Remaining checks

Identify all the indicated complementary subschemes on the good models and the actual smooth stratum of each split component. Verify the ambient metric comparison and its good-place normalization, the open orbit isomorphism, and the adapted chart laws for the same measure. Apply the [projective estimates](LocalSources.md) on the special fibers with projectivity, geometric integrality of the component, dimension bounds for the deleted loci, and uniform degree and presentation bounds. In dimension zero check that the split point extends over O and no deletion affects it outside the exceptional set. An individual numerical estimate becomes uniform only once the constants work across the required family.
