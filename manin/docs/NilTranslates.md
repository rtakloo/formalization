# Uniform counting on translated lattices

[The last paragraph of §6](https://arxiv.org/pdf/2612.37749v1#page=39) concerns the points γk in the open orbit as γ runs over the rational subgroup Γ. The [application](../Manin/NilTranslates.lean) takes the same volume, action, phase, cone and measure hypotheses as [the counting theorem at the identity](../Manin/NilEnd.lean). The main term in each limit is independent of k. Uniformity in k is for each fixed pair of continuous complex tests φ and ψ. There is no compact support restriction on ψ. The arithmetic objects and their normalizations still have to be realized.

## The fixed shift

[NilShift](../Manin/NilShift.lean) constructs counting data at k. To form a finite height window, first enlarge the old cutoff using bounded variation on the singleton {k}, then filter the enlarged window by exp(κ(u(γk))) ≤ B. Both the adelic point and its height vector are evaluated at γk. The shifted orbit uses the increment k⁻¹hk for a right multiplication by h on the original argument. This conjugation is also needed in the continuity argument below.

[NilShiftBounds](../Manin/NilShiftBounds.lean) transfers the generator lower bounds and box mass estimate. [NilFixed](../Manin/NilFixed.lean) reuses the same uniform lattice sum by evaluating at gk in place of g. It gives (5), product tests for (4.8) and compact control of the scaled heights and of the slice measure. Each of these deductions concerns one fixed k.

## Moving the cutoff

* [NilSandwich](../Manin/NilSandwich.lean) bounds the moving window between the two windows at exp(−δ) B and exp(δ) B, uniformly for increments sufficiently close to the identity. The original and moving windows both contain the lower one. The difference is confined to a shell open at the lower end and closed at the upper end.
* [NilScaling](../Manin/NilScaling.lean) proves that the scale at cB divided by the scale at B tends to c. Thus (5) applied to constant tests bounds the eventual normalized shell count by any positive tolerance after choosing δ sufficiently small.
* [NilAngularVariation](../Manin/NilAngularVariation.lean) controls the test on a larger window at exp(R) B, keeping log B in the angular variable. Here R is positive and fixed. The ratio log(exp(R) B) / log B belongs to [0,2] for large B. Continuity on a compact set of directions and small right variations suffice. For the sharp cutoff, take R = 1 and use the window inclusion at width 1 in addition to the inclusion at width δ.
* [NilFinite](../Manin/NilFinite.lean) bounds changes in the summand and in the finite index set separately. [NilJoint](../Manin/NilJoint.lean) obtains joint convergence as B tends to infinity and the increment tends to the identity. [NilAngular](../Manin/NilAngular.lean) applies this to every fixed shift k. A second shift by h gives the points γhk.
* [NilReindex](../Manin/NilReindex.lean) covers the compact quotient by a compact set of representatives. Joint convergence gives uniformity there. Right multiplication by a lattice element permutes the summation index, giving the result on the whole group.

## Smooth height weights

Take W continuous on the open positive ray with compact support there. [NilExp](../Manin/NilExp.lean) supplies a positive L beyond which W(exp z) vanishes. The value of W at zero and its values on the negative half-line are irrelevant. The exponential substitution converts the integral of exp(z) W(exp z) to the integral of W on the positive ray.

[NilWeighted](../Manin/NilWeighted.lean) extends displacement tests to complex values. At z = log H − log B, the factor exp(z) cancels the inverse height and contributes 1/B. [NilSmoothFixed](../Manin/NilSmoothFixed.lean) uses one compact angular cutoff equal to one on the relevant directions and almost everywhere for the slice measure.

[NilSmoothMove](../Manin/NilSmoothMove.lean) allows any finite superset of the window at B exp(L). For small increments, both weighted sums can therefore be evaluated on the old window at B exp(L+1). [NilSmoothError](../Manin/NilSmoothError.lean) controls their difference by uniform continuity of W composed with the exponential map and the same angular bound. [NilSmoothUniform](../Manin/NilSmoothUniform.lean) concludes uniform convergence over all translates with the extra factor given by the integral of W.

The extension to bounded locally constant tests at finitely many finite places requires a further argument at the boundary. These tests may have no continuous extension to the compactification.
