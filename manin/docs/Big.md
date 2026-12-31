# Big line bundles on unipotent groups

## Theorem 10.1

The coordinates are indexed by the boundary components over the ground field. In the model of the effective cone as the positive orthant, `big_threshold` computes the least effective parameter and `bigFace_least` identifies the minimal face at the adjoint vector. Its span has codimension `bigB`. By `big_allowance_iff`, a common multiple of the adjoint vector bounds all pole orders exactly when no critical component requires a pole. These calculations still need the identification of the geometric cone and its boundary basis.

For the algebra of functions without critical poles, `big_stabilization` deduces finite generation and invariant descent from local finiteness, translation stability, strict dimension drop on proper inclusions of stabilizers and invariant descent for every finite stage. The quotient in `BigQuotient` is the space of left subgroup orbits on points. Its section and product decomposition are set theoretic. A nontrivial additive character lifted along the section has a critical pole if the lift is regular and the no-pole criterion holds. The algebraic homogeneous space, regular section, regularity of the lift and these geometric inputs still need construction or justification for the manuscript.

The linear projection in `BigProjection` preserves the weighted log height. The factor in `BigGain` is one along critical axes and gives a uniform power saving on noncritical single contacts. The local expansion must still control higher contacts and the errors in the counts of points on each reduction. A projected test on the base can have noncompact support after pullback.

## Two truncations in Theorem 10.1

In `big_application`, take X to be the rational points of the open set and T the rational fibers meeting it. The map r acts on the right by the inverse. The proof first bounds the volume at a smaller radius uniformly in the shrinking factor. Inserting the unit set with height and mass one gives a uniform bound on the volume where the base projection fails integrality. The summable tail and the limiting probability tests at the remaining places give compact boxes in the restricted product.

The second truncation packs disjoint translates into the enlarged ball. A point outside the finite set of base points in the enlarged compact has its entire translate projecting outside the original compact. This proves summability and the asymptotic from separate limits for each fixed fiber. No rate uniform in the fiber is needed.

The application still requires the actual rational point data, compact finiteness, the neighborhood and height bounds, the product presentations with a summable bound on the weighted exceptional sets, and the local probability limits. The functions W are full fiber volumes and c must be the explicit coefficients of Proposition 11.1. The count-to-volume ratio on a fiber after removing the closed complement is Proposition 11.2. Nonemptiness of T requires the density argument.
