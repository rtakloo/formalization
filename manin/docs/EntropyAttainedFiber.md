# Attained coarse fibers for entropy refinement

`EntropyAttainedFiber.lean` isolates the finite projection step identified in
the iPad applicability audit. Given a coarse label `P` and a fine label
`after`, it assumes that equal coarse labels imply equal fine labels. It
chooses one sample per attained coarse label, defines a fine-label projection,
and proves that projection agrees with `after` on every sample. The final
theorem applies `entropy_refinement_mono` to obtain excess monotonicity for
strictly positive finite sample weights. A second theorem deletes zero-weight
points before constructing the attained image. The codomain uses only attained
coarse labels, so no value on an impossible residue tuple is needed.

For §30, instantiate `after s` with the fine record of the auxiliary-swapped
sample and restrict the finite sample to a positive-weight stage slice. The
required equal-coarse-fiber implication is **an input** to this file. Its proof
still requires transport and arithmetic replay, including passive reductions,
collision behavior, and deterministic emissions. This file does not establish
that implication, the slice averaging identity, or Proposition 30.2.
