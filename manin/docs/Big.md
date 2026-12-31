# Big line bundles on unipotent groups

## Theorem 10.1

The coordinates are indexed by the boundary components over the ground field. In the model of the effective cone as the positive orthant, `big_threshold` computes the least effective parameter and `bigFace_least` identifies the minimal face at the adjoint vector. Its span has codimension `bigB`. By `big_allowance_iff`, a common multiple of the adjoint vector bounds all pole orders exactly when no critical component requires a pole. These calculations still need the identification of the geometric cone and its boundary basis.

For the algebra of functions without critical poles, `big_stabilization` deduces finite generation and invariant descent from local finiteness, translation stability, strict dimension drop on proper inclusions of stabilizers and invariant descent for every finite stage. The quotient in `BigQuotient` is the space of left subgroup orbits on points. Its section and product decomposition are set theoretic. A nontrivial additive character lifted along the section has a critical pole if the lift is regular and the no-pole criterion holds. The algebraic homogeneous space, regular section, regularity of the lift and these geometric inputs still need construction or justification for the manuscript.

The linear projection in `BigProjection` preserves the weighted log height. The factor in `BigGain` is one along critical axes and gives a uniform power saving on noncritical single contacts. The local expansion must still control higher contacts and the errors in the counts of points on each reduction. A projected test on the base can have noncompact support after pullback.

## Two truncations in Theorem 10.1

In `big_application`, take X to be the rational points of the open set and T the rational fibers meeting it. The map r acts on the right by the inverse. The proof first bounds the volume at a smaller radius uniformly in the shrinking factor. Inserting the unit set with height and mass one gives a uniform bound on the volume where the base projection fails integrality. The summable tail and the limiting probability tests at the remaining places give compact boxes in the restricted product.

The second truncation packs disjoint translates into the enlarged ball. A point outside the finite set of base points in the enlarged compact has its entire translate projecting outside the original compact. This proves summability and the asymptotic from separate limits for each fixed fiber. No rate uniform in the fiber is needed.

The application still requires the actual rational point data, compact finiteness, the neighborhood and height bounds, the product presentations with a summable bound on the weighted exceptional sets, and the local probability limits. The functions W are full fiber volumes and c must be the explicit coefficients of Proposition 11.1. The count-to-volume ratio on a fiber after removing the closed complement is Proposition 11.2. Nonemptiness of T requires the density argument.

## Proposition 11.1

In `big_volume_simplex`, index the critical components by Fin (n+1), with b = n+1. The coordinate change contributes the reciprocal product of the height coefficients and the transverse simplex contributes 1/n!, including the zero-dimensional simplex. For compact tests of the translated log height, the weighted angular limit has constant density. Multiplication by the exponential on each closed interval restores the ordinary volume. An upper bound on each weighted unit interval gives a geometric bound on the discarded lower tail. The integrated factor is 1/a. Both endpoints are justified by the absence of atoms of the limiting density.

The coefficients use one residue per critical component. Each finite local zeta value must incorporate all primes over the place and infinite places contribute zeta value one. The product argument accepts vanishing factors at tested places. The full and fiber coefficients need separate absolute summability bounds to compare them using `big_constant_comparison`.

This reduction requires the actual adelic measure and height, the normalized coordinates, the convergent local expansions, the translated angular test limit and a uniform bound on weighted slabs. Proving these requires the local and global arguments leading to the slice formula. The volume limit alone does not imply convergence of the local projections.

### Local projections

For a bounded nonnegative test the original slab bound scales by its supremum bound. In `big_test_height_limit` the tested coefficient may vanish. Dividing by the full volume gives the ratios of integrals at finitely many modified places. This also treats a compactly supported test composed with a projection without requiring compact support of the composite.

For compact Hausdorff local models the complex span of nonnegative coordinate products is dense. The empty product controls the total mass. The scalar conclusion for the normalized height balls in `big_stage_of_angular` takes the local laws to be probabilities. For the application, construct them from the local Haar measures with density given by the inverse height to the critical power, divided by the corresponding positive integral. The tested angular limits and their local coefficients must be proved for these measures.

## Proposition 11.2

The tube calculation `big_tube_sharp` uses product measure in the section coordinates mσ(y). If the first-contact tube has integral base coordinates and is invariant across integral fibers, it is a rectangle. The base has mass one there. The tube and each integral slice have identical mass and give the same conditional law for the lifted function. Check that this mass is finite and positive before interpreting the conditional measures as probabilities.

For the count, `big_fixed_remove` works with a compact local model. It needs the volume limit, finite unshifted windows and metric ratios for the pulled-back height. The ratio bounds give finite shifted windows, continuity and uniform distortion. The local action must agree with the translation, including conjugation by the fixed section value on the ambient space.

The intermediate input `BigPeriodLimit` asks for the normalized periodized averages of continuous local tests with values in [0,1]. This is a statement about Haar integrals, prior to any rational point asymptotic. Its application requires Proposition 6.1 with the actual fibers, the scalar and phase conditions, and mean one for the periodized bump. The proof uses the same bump for the local test and the constant one. It unfolds over measurable balls, bounds the unsmoothed sum between two dilated averages and lets the distortion tend to zero. For deletion, the image of all omitted points must lie in a closed set of probability zero at one place. This last geometric condition remains open.

### Periodization

In `big_mean_of_stages` the scalar ball limit and the phase estimates for the central generators give the joint limit for the quotient variable and a single local test. The quotient measure must be probability and arise by restricting Haar measure to the fundamental domain and mapping to the quotient. The periodization then has mean one by unfolding. With the model and null-set conditions, `big_rational_of_mean` applies the removal argument to the joint limit. This still needs the actual subgroup, quotient, central actions, and first-contact estimates in the fiber.

## Explicit coefficients in the count

In `big_explicit` the critical subtype indexes both the residue product and the denominator of each local Euler factor. The theorem gives the ratio of each coefficient to the full coefficient as an unordered product, and proves positivity and convergence of the sum over the base. It uses the untested angular input for the full group and each fiber separately, the tested limit for each projected compact test, and the fixed-fiber count after deletion. The values supplied as local integral data still have to be identified with the actual integrals for the Tamagawa measures, and the local probabilities with their normalized weighted pushforwards. The filtered counts in this formulation must agree with the rational subgroup counts in the fixed-fiber calculation.
