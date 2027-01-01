# §30 fixed-stage auxiliary sample slice

`EntropyStageSlice.lean` proves that any observable of the retained
coordinates and all raw later copies, provided it does not read the uniform
stage integer, has the same product expectation on each stage slice up to the
factor `1/T`. The identity sums the full unconditioned auxiliary weight over
samples with one fixed stage. It retains zero-weight atoms and permits
unequal weights on different block coordinates, with identical laws across
the original tail and its copies.

For observables of only the retained coordinates and the original tail, a
second theorem sums out the `T` unused copies. Under normalized block
weights, the fixed-stage expectation is the original retained-tail product
expectation with its factor `1/T`.

The statement is algebraic. Nonnegative normalized coordinate weights and
`T > 0` make it a conditional probability statement; normalization of the
full sample and stage marginal are in `EntropyAuxiliaryNormalization.lean`.
The observable can include the original tail and any copies, but cannot
depend on the stage integer. In the manuscript application, the raw record
prefix `P_a` is stage independent once `a` is fixed; identifying the actual
recursive sample with this product model remains open.

This theorem does not compare the fine record with the next prefix, prove
later-integer independence, or establish the averaged excess bound in
Proposition 30.2.
