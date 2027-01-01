# Independent later coordinates in the §30 auxiliary sample

`EntropyStageIndependence.lean` extends the finite product model used by
`EntropyStageSlice.lean` with a separate finite coordinate `Later`. Its weight
is multiplied into the auxiliary sample weight, without conditioning or
discarding zero-weight outcomes.

The theorem `entropy_auxiliary_later_independent` factors the weighted
expectation of `F(earlier, original tail) G(later)` at a fixed stage into the
fixed-stage expectation of `F` and the expectation of `G`. Each block weight
must sum to one so unused auxiliary copies integrate out; the independent
later weight may be signed and need not be normalized for this algebraic
identity. The corollary `entropy_auxiliary_later_forget` assumes the later
weight sums to one and sums out that coordinate. A probability-law reading
also requires the earlier and later weights to be normalized and all weights
to be nonnegative; the fixed stage index already implies `T > 0`.

This isolates the independence step invoked in the §30 argument, but it does
not establish that the manuscript's later stage integers are independent of
the *pair* of test residue and recorded prefix. That requires an equivalence
between the actual recursive choice space and the finite product model,
including the record map on attained fibers. The excess comparison and
Proposition 30.2 application remain open.
