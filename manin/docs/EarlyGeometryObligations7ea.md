# Next §§1–3 geometry and measure obligations after bootstrap 7eae0b1b7083b82db2f805c1741cf98164638e1d

This supersedes the [09b proposal](EarlyGeometryObligations09b.md) where the intrinsic Kähler determinant, diagonal ideal powers and open-complement Picard computation are now checked. These are precise target obligations, not completed manuscript applications. The fast Mac's arithmetic queue and iPad's citation audit are outside this work.

## 1. Connect the intrinsic product to the manuscript's open orbit

The current intrinsic calculations concern the explicit product `homQpsX k` and its diagonal complement `homQopU k`. Construct an isomorphism over the base field from the manuscript's `U=T\SL₂` to that complement, extending to its chosen compactification and matching the actual right action. Identify the boundary divisor and color divisors scheme-theoretically. Prove that the invariant rational top form on the orbit has the anticanonical divisor prescribed in §1 and that `homQic`'s differential-determinant dual and `homQdi`'s squared diagonal ideal carry the required **equivariant** isomorphism. Show its invariant section vanishes with multiplicity exactly two along the diagonal, including all fields used in the number-field instance. The existing non-equivariant sheaf comparison is not a substitute for the action and section statements.

## 2. Transport the open Picard quotient through Galois descent

Use `hom_qop_kernel`, `homQopQuotient`, `hom_qop_basis` and `hom_qop_boundary` to obtain the geometric Picard sequence for this actual orbit. Identify the character map of the stabilizer with the kernel class, with its sign and lattice index fixed by explicit divisor representatives. Prove compatibility with the Galois action and take invariants using the exact sequence required by Proposition 1.1. Distinguish this example-specific result from the proposition for general `H\G`. The diagonal class `(1,1)` is one relation among the two ruling classes; it is not an additional independent boundary coordinate.

## 3. Identify the actual adelic metrized line and height

Construct an isomorphism between `HomOhcAdelicQuadric (homOhcNumberField k)` and the restricted adelic points of the independent quotient scheme, matching rational diagonals, topology, right action, and integral models at almost every finite place. Transfer the `hom_qah_number_field` fiber norms through the equivariant anticanonical isomorphism at **every** place, check chart independence and the product formula under `c : kˣ`, and prove equality with the manuscript's chosen anticanonical height. The modeled identity `height = exp (2 * boundary coordinate)` supplies the sign and factor two after these identifications; it does not itself assert manuscript metric equality. Prove bounded-height finiteness for the actual rational points before using finite counting windows.

## 4. Normalize the actual §§2–3 measure on that metric

From the descended Picard lattice, prove the dual lattice's covolume-one convention and the coordinate Jacobian `dt = i_U⁻¹ dt_D da` when its hypotheses hold; then restrict to the anticanonical slice `dt/dκ`. For the same adelic metric as 3, prove at every finite place that the standard self-dual additive measure has `vol(O_v) = Nm(d_v)^(-1/2)`, and match real Lebesgue and twice complex planar Lebesgue at infinite places. Compare these to the integral unit-ball metric and convergence factors, then construct the actual restricted-product/Tamagawa and Brauer-set measure used by `AdelicData`. The UT_n compact Haar normalization `μ(K)=1` is a different convention and needs an explicit conversion before use. The translated-box volume bound, uniform untwisted limit and rational-point counting inputs remain separate analytic obligations.

The critical path is the equivariant quotient identification in 1, the descended Picard lattice in 2, then the common metric and measure comparisons in 3–4. Keep the conditional application rows open until these inputs are proved.
