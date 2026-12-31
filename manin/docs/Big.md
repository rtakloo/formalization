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

## The critical expansion and integral fibers

In `big_local_comparison`, the anticanonical weight times the gain is exactly the inverse critical power of the height. The argument keeps the reference cell and the first contacts with critical divisors, with one index per prime. The mass of a discarded first contact is bounded using the uniform gap in the noncritical coefficients. Higher contacts and intersections use the original remainder bound. This gives a common positive error exponent at most one half, including when every component is critical.

To get the exceptional-base bound the retained cells must map into the integral base. In section coordinates the entire height vector is unchanged as the base point varies within its integral set, by right invariance. Disintegration over this set of mass one compares the two projected measures, and the difference from the full measure costs at most the exceptional-base mass. No normality of the subgroup is used. The fiber reference mass uses the intersection of the subgroup with the integral group.

For the application, use dimension of the **ambient group** in the branch sums. Construct the cells on good integral models and shrink the open strata where necessary for the base map to extend. Include the resulting losses in the codimension-two estimate. The model must supply the section, product measure, right invariance of the heights, the two unit-mass normalizations and identification of the integral subgroup. Exclude bad places and nonintegral fiber parameters separately. The calculation does not establish finiteness at the excluded places.

## From translated tests to sharp balls in Proposition 11.1

For n + 1 critical coordinates, let the log-height be their linear combination with positive coefficients ℓ. Assume a common lower corner and a uniform box bound on the original measure tilted by the height to the power −a. [The slab estimate](../Manin/BigSlabGrid.lean) covers each unit interval below the cutoff using O((log B)ⁿ) boxes. The constant is independent of the depth of the interval.

The interior of the height-one simplex gives rays tending to infinity in all coordinates. Exterior rays eventually miss every translated compact support, and [the boundary](../Manin/BigRay.lean) is null, including when n = 0. [Uniform bounds](../Manin/BigRaySupport.lean) on the integrals of absolute values and a uniform transverse radius justify [Fubini](../Manin/BigFubini.lean). The normalized transverse bump contributes (log B)⁻ⁿ. The [integrated limit](../Manin/BigTransverse.lean) has coefficient 1/(n! ∏ ℓ), before the last radial integration.

[Changing to log-height](../Manin/BigLogAngular.lean) gives the angular limits for the original measure. [The ball theorems](../Manin/BigBoxLimit.lean) then give the asymptotic with the additional 1/a and the normalized test limit, allowing vanishing tested factors. They still require the translated compact-test limits with the correct leading constants, the box bound, Euler estimates, a positive height and the lower corner. Apply these hypotheses separately on the group and on the integral fibers.

## Critical indices, Euler factors and field calculations

[Changing the index set](../Manin/BigCriticalIndex.lean) preserves Lebesgue measure, translated integrals, the supremum norm box estimate and the variation error of first contacts. [Projecting the height](../Manin/BigFromBoxes.lean) allows the ball argument to use the original lower bounds and the critical subtype, with no assumption of positivity on every log coordinate. The projected weights and simplex mass are taken over the same critical set.

The [reference subgroups](../Manin/BigIntegralInput.lean) have mass one for the group and fiber tilted measures under the integral base hypotheses. Each [normalized Euler factor](../Manin/BigEulerBridge.lean) uses all residue degrees of the corresponding critical field, although the modeled first contacts involve only residue degree one. Summability follows for both families. The lower bound of one on each raw integral is only for good places.

[Field-based translated tests](../Manin/BigFieldTests.lean) use a measured product presentation, the field counts and a local estimate. Each finite prime contributes its local zeta factors, including the exceptional primes. At infinity the factors are one. A real test may be supported on several exceptional places and the product of its integrals may be zero. For applications, choose the exceptional set to contain all places where the test changes the local factor. Verify the pushforward equality with the tilted measure, the log-height sum and the actual local integrals in the chosen normalization. Exceptional-place positivity for the untested measure, geometric cells at good places and the remaining number field hypotheses must still be supplied.

[The adelic application](../Manin/BigAdelicInput.lean) derives the angular input of Theorem 10.1 from these field and product hypotheses. It also derives the tested angular limit with the same target height and measure. The hypotheses include the exact pushforward of the product measure, the projected height sum, the original coordinate lower bounds, the local estimates, field counting and local mass formulas. The tested statement assumes a bounded real test on the ambient group with the specified pullback, even when the presentation has no surjectivity hypothesis. Each actual family of groups and fibers still requires a realization of this data.

## Exceptional places in Section 10

[Integrability on the group](../Manin/BigExceptional.lean) follows by comparing the extra density with a constant using lower bounds for the original logarithms. The anticanonical restriction must be finite independently. A measurable disintegration of the nonzero group measure gives one integrable slice. For each other base point, right multiplication by the corresponding quotient of section values compares the two integrands on the same subgroup. The comparison constant may depend on both points. This proves the assertion for every fiber without a uniform comparison or a normal subgroup assumption.

[Coordinate bounds](../Manin/BigExceptionalFiber.lean) use continuous norms on the compact model and their values on the open orbit. The geometric application must identify those norms, verify compactness of local points, provide local metric ratios, and realize the invariant measures and disintegration.

## Passing from Haar measure to the tilted measure

[Uniqueness on the restricted product](../Manin/BigPrefix.lean) uses the initial marginals on the increasing reference cylinders. To recover all coordinates on a fixed stage, first go to a stage containing the requested coordinates, then restrict back. The finite projective limit argument is used only after the individual stages have finite mass.

[Finite product integration](../Manin/BigProductDensity.lean) and [the cylinder comparison](../Manin/BigRestrictedDensity.lean) tilt the original marginals. The weight on each tail is one. [Haar uniqueness](../Manin/BigHaarBox.lean) and [initial translations](../Manin/BigHaarPrefix.lean) recover the unweighted marginals even when local Haar measures have infinite total mass. The preimage on stage n of the product of the first n integral sets is the all-integral box, whose mass must be one.

[The height decomposition](../Manin/BigHeightProduct.lean) and [the pushforward](../Manin/BigRawTilt.lean) give the two identities needed in the adelic calculation. Supply the unweighted Haar decomposition, invariance under translations in each finite block, local normalizations, integrability and the sum law for the original boundary coordinates. For a fixed fiber, use the subgroup as the group in this argument and put all nonintegral coordinates of the section in the exceptional block.

## Weak convergence in Proposition 11.1

On any fixed finite set of places, [compact tests](../Manin/BigWeakProduct.lean) extend by zero on the product of the one-point compactifications. The span of nonnegative product tests approximates the extensions. [A compact cutoff](../Manin/BigWeak.lean) at the limiting probability and the total mass test extend convergence to all bounded continuous functions. The empty product forces finite nonzero ball volume eventually.

[The normalized volume result](../Manin/BigWeakVolume.lean) uses the weak topology on finite measures and proves eventual probability. It divides each tilted local measure by its full mass. Each family of local measures must be independent of the test support, and the tested angular limits must be established for every finite support. The hypotheses include measurable projections, local compactness, measurable opens and the inner regularity of the limiting product.

## Conditional application of Proposition 11.1

[The local product test](../Manin/BigSupport.lean) extends by one to the entire exceptional block. [A presentation for each finite support](../Manin/BigRawBlock.lean) fixes the local groups, local measures, boundary logarithms, global height and coordinate projections. The exceptional set, listing of the other primes and auxiliary product presentation may change. The statement asks for an unweighted Haar decomposition with the integral subgroup normalization. It also requires a local estimate on exactly the tilted measure for which the full and fiber good-place estimates were proved, the field counting inputs, and identification of the local zeta factors. The critical projection and the density are then computed in those coordinates.

[The volume law](../Manin/BigVolumeLaw.lean) combines the positive constant, sharp asymptotic and convergence to the product of the normalized local tilted measures for each fixed finite set. To use it on the two adelic groups, construct the required presentations separately. For each fiber first fix the rational base point, then enlarge the finite set to include its nonintegral places. This argument gives no uniform bound over all base points. Summation of the rational point estimates requires the separate truncation argument in Theorem 10.1.

[The exceptional set](../Manin/BigPlaces.lean) can be enlarged separately for each finite set of tests. At the finite places the local factors are those of the extensions attached to the critical components. At every infinite place the factor is one. The proof applies the ordinary ideal estimate at the enlarged modulus and uses the full residue independently of the enlargement. It still needs the raw product presentation, the local error estimate and the ordinary class input when the degree is at least two.

## Conditional fixed fiber count in Proposition 11.2

[Finite marginal convergence](../Manin/BigScalarLaw.lean) passes to products of continuous tests on the closures of the local fibers by composition with the local orbit maps. The [normalized height ball](../Manin/BigBallSlice.lean) is a density that stays constant along each active tube. This gives the operator identity even when the ball has zero measure. [The phase argument](../Manin/BigBallPhase.lean) uses total mass and first-contact counts for the tilted local measure. The translations and operator estimates use the original Haar measure. The two measures therefore appear separately.

[Joint averaging](../Manin/BigBallMean.lean) gives the limit for a quotient test and one local test. [The rational count](../Manin/BigBallCount.lean) uses the unweighted presentations and local inputs of Proposition 11.1 to supply the volume and all finite marginal limits. It requires split tubes and the action data, a normalized fundamental domain, height distortion, a continuous right action on one compactification and finite lattice balls. For deletion one must exhibit a closed set containing the discarded images with null inverse image under the local orbit map. The statement applies to the full count by taking the empty set and retaining all points.

[The comparison on critical contacts](../Manin/BigSharpLaw.lean) uses invariance under changes of integral base point. The ambient anticanonical density and the fiber tilt have the same exponent on this axis. The integral base has mass one. This gives both the mass and the equality of normalized laws. [The two shell estimates](../Manin/BigSharpShell.lean) use the residue partition of the ambient tube with its ambient dimension. Only the restriction to the subgroup enters the character identities. The ambient function need not be additive.

[The local chart](../Manin/BigSharpChart.lean) uses the raw Haar action, the split height and the ambient residue model. [The family argument](../Manin/BigSharpFamily.lean) allows finitely many exceptions for each character and no dependence on the height bound. It requires the count for the open component, a separate upper bound on its bad residue set and the local models at sufficiently large split primes. These arithmetic and geometric data must still be supplied for the chosen pole.

## Projection to the base in Theorem 10.1

[Integration along a fiber](../Manin/BigFiberDensity.lean) calculates the image measure on the local quotient from a measurable section and the product decomposition of Haar measure. Dividing the fiber mass by the total mass gives the local factor of the coefficient ratio. [Continuity](../Manin/BigFiberContinuous.lean) uses a uniform bound on relative change for right translations near the identity. [The local density](../Manin/BigProjectionLaw.lean) is positive at every base point under the metric comparison and integrability assumptions.

[A projection test](../Manin/BigProjectedTests.lean) uses a bounded continuous pullback on the full local group. Compact support on the base need not give compact support upstairs. [The one-place tail estimate](../Manin/BigTailPlace.lean) uses the product law with a place deleted, the height factorization and compatibility of the two integrality conditions. It supplies summable bounds on the nonintegral part of the base once the local comparison is known. [Truncation](../Manin/BigProjectedCount.lean) assumes angular limits on the group and every fiber, fixed-fiber point and volume limits, positive packing neighborhoods and disjoint translates, finite intersections of rational base points with compact sets, and height distortion. Identifying these measures, charts, counts and packing data for the arithmetic groups is a separate application.
## Arithmetic inputs and rational cosets

[The coset correspondence](../Manin/BigWindowCount.lean) identifies the rational points of the selected set on each fiber with a filtered subgroup window. The subgroup need not be normal. The index set here is the image of the rational points of the selected set. For a nonempty Zariski open in the paper, one must still use Zariski density of rational points on the ambient group and on every translated subgroup to obtain rational nonemptiness and to identify this image with the geometric condition.

[The arithmetic volume argument](../Manin/BigArithmeticLaw.lean) uses the full Dedekind pole and the narrow class estimate only at absolute degree at least two. The integer case fixes the residue at one. The field estimates and Haar presentation are required on the same enlarged exceptional sets. No compatibility of the auxiliary listings across those sets is needed. [The counting argument](../Manin/BigArithmeticCount.lean) applies this construction on the full group and individually on each fiber. It assumes the fixed-fiber lattice count-to-volume limits after deletion, which must be supplied independently by Proposition 11.2, as well as bad-base bounds, discrete packing and height-compatible coordinates. Its abstract indexing type and bijection must be instantiated by the actual diagonal lattice and rational fiber parametrization. Constructing the connected subgroup, the regular section and the Tamagawa measures remains part of the geometric application.
