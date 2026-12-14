# Regularity of interval boxes

Ramin Takloo-Bighash, *Quadratic twists of modular and Hilbert modular forms in a single weight*, Corollary 1.5. Lean namespace `QuadraticTwists.Arithmetic.Transfer`.

The segment $[-2,2]$ has its relative topology. For each order-connected subset, `interval_finite_frontier` applies Mathlib’s `Set.finite_diff_iUnion_Ioo` to its closure. A point strictly between two closure points has points of the original set on either side, so it is interior by order connectedness. This works for every choice of endpoints, including empty and singleton intervals.

For any finite prime index set, `box_measurable` gives Borel measurability. With a nonatomic probability measure on the segment, `box_frontier` shows that the product measure of the boundary is zero. Each boundary point lies over a coordinate boundary by the finite product interior formula. Mathlib’s `Measure.pi_eval_preimage_null` makes each such cylinder null. For a probability measure positive on nonempty open sets, `box_positive` gives positive product mass to the interior whenever every factor has nonempty interior. These conclusions include the empty product. [CubeAtom](../../QuadraticTwists/CubeAtom.lean) verifies the one-dimensional hypotheses for the Sato–Tate measure.
