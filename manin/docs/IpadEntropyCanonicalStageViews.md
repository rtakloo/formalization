# Canonical cuts on the §30 sample

Issue #56, [arXiv:2612.37749v1 pp. 114–117](https://arxiv.org/pdf/2612.37749v1#page=115), especially the auxiliary lists and (30.4). Base `4823617f7012f63b84382eb7e2fbf1b5475ee362`, bootstrap `00945cdaac4fa45c0f7a8958abf24db3ef5bd9e1` read only.

## Index correction

For zero-based $b\in\mathrm{Fin}\ B$, the manuscript stage is $b+1$. The requested internal indices $i=b$ and $n=B-b-1$ are incompatible with the specified iteration. Starting at $(0,B)$, every direct split sends $(i,n+1)$ to $(i+1,n)$ and preserves $i+n=B$. The requested indices sum to $B-1$. Already for $B=1$ the unsplit pool has its only raw block in the direct tail and the split has indices $(1,0)$.

`family_indices` proves $i=b+1$ and $n=B-b-1$. `ordinal` proves $i-1=b$ and the invariant. `obstruction` proves the incompatible pair impossible under that invariant. This concerns paths from the prescribed start. A new pool with block zero already in early data and only $B-1$ later blocks would be a different convention.

## Construction and limits

`family` takes a single seed, reader and collection of probability laws. Every view starts with the identity equivalence and `Cut.start`. The recursion through `advance` and `visit` uses `moveStage` and `Cut.next` exactly once per consumed block. The early mass is nonnegative and normalized by #49 at each split, as recorded in the view's `pos` and `norm`. `family_weight` proves the pointwise weight equality through the named equivalence. `family_law` gives all weighted pushforwards. `pool_nn` and `pool_one` verify the common law.

Stage zero is bookkeeping. Its extra integer and copied trees remain in the product with normalized weights and are ignored by the reader. Later archives retain all tags and the external integers. The state, frame and observation evolve separately from the archive. `family_obs` identifies each observation with `direct`, a recursion starting at tail zero, reading the original block and following only its direct remainder. This permits dependence on preceding direct blocks as in (30.1).

The generic reader still needs the matching insertion rule, the correct initial frame and empty record, and a save function revealing only the selected prefix. The probability laws require identification with the actual arithmetic weights before restrictions. Request bootstrap integration as a reduction. Keep `entropy-record-actual-application`, `entropy-law-sample-application` and `entropy-record-application` open.

## Verification

Separate mathematical and Lean reviewers checked the argument and its scope. Direct Lean 4.19.0 in the isolated project with the actual imports passed. No full Manin build.

```sh
export LEAN_PATH=.
lake env lean -o Manin/EntropyCanonicalStageViews.olean Manin/EntropyCanonicalStageViews.lean
{ echo 'import Manin.EntropyCanonicalStageViews'; echo 'open Manin.Replay.Canonical'; sed -n 's/^#print axioms /#check /p' Manin/EntropyCanonicalStageViews.lean; } > Types56.lean
lake env lean Types56.lean
```

Inspected 10 types. The axiom lists were subsets of `propext`, `Classical.choice` and `Quot.sound`.
