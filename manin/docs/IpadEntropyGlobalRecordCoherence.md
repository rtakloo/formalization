# One terminal §30 record on the original sample

Issue #58. [arXiv:2612.37749v1, pp. 114–117](https://arxiv.org/pdf/2612.37749v1#page=115), particularly the definition of the records on pp. 115–116 and (30.4). Checked source identity with the published files at #43 `ca8eaa5`, #49 `a055b92`, #50 `4823617`, #56 `c4738c75` and #57 `0eb0a0a630c6a6531f93f4ef77acf2e6639f5340`. The only module import is #57.

## A record independent of the cut

`Raw58` retains the original direct tree, including all its tagged internal copies, and the $B$ chronological integers. Starting with state $s$ and product $1$, `terminal` calls the recursion `closeRecord` once on this tree. `pages` converts its dependent suffix to a chronological list of #57 pages, preserving state, cell, integer and exactly the selected decorated lists. Its fixed stage and length tags are deterministic. The second output is the complete chronological test list, separate from the pages. `chronological` identifies each entry with the direct observation and `test_count` proves that there are exactly $B$ tests.

For ordinal $b$ in `Fin B`, put $k=b+1$. The coarse record `firstPages` takes the first $k$ pages. The fine record `refined` pairs **all** pages with the tests remaining after dropping $k$. The test at ordinal $b$ is outside both lists of additional information.

`advance_eq` shows that one split moves a page from the future to the archive, leaving the concatenation unchanged and consuming one test. `balance` iterates this equality. The initial archive is empty. By #56's index calculation the suffix has length $B-k$, so `split_at` recovers both segments by taking and dropping $k$. Reversing the old archive and embedding the suffix lose no information by `front_eq` and `pages_inj`. Thus `coarse_global` and `fine_global` prove equality of fibers in **both** directions with #57's `record` and `plus`. There is no additional label for the raw direct block, an unselected list, or a frame.

## Removing the stage-zero coordinates

`split58` separates the raw sample from exactly the $T$ outer dummy trees and one dummy integer of #56. Under `Laws` ($T>0$, nonnegative block weights of sum one), those independent factors sum to one. `marginal58` applies to every real observable of the retained data. The raw mass is the direct tree product times $T^{-B}$. This keeps repeated tagged values as separate summation indices.

`both_sums` specializes `sums58` to the two actual partitions at the observed residue. It proves the two numerator identities and the two denominator identities before forming any quotient. Zero-mass cells are included. `global_event` therefore preserves the strict comparison using Lean's division convention. `global_bound` marginalizes the whole union indicator and gives $192 B L\log(2Q)/(Tt\min(t,1))$ for $t>0$ under #57's `Applicable` on all cut continuations and $\log(2|A|)\le L\log(2Q)$. These extra assumptions enter the bound, not the record comparison.

## Integration limits

Request bootstrap integration as a conditional reduction. The comparison uses the supplied transition and decoration maps. Verify the arithmetic frame and passive localization hypotheses, test residues, initial data, full §28 block laws before restrictions, and uniform counts in the paper setting. No geometric or arithmetic instance is inferred from the finite construction. Keep `entropy-record-actual-application`, `entropy-law-sample-application` and `entropy-record-application` open. Proposition 30.2 remains open.

## Verification

Separate mathematical and Lean reviewers checked the argument and its scope. Direct Lean 4.19.0 in the isolated project with the actual imports passed. No full Manin build.

```sh
export LEAN_PATH=.
lake env lean -o Manin/EntropyGlobalRecordCoherence.olean Manin/EntropyGlobalRecordCoherence.lean
{ echo 'import Manin.EntropyGlobalRecordCoherence'; echo 'open Manin.Replay.Canonical'; sed -n 's/^#print axioms /#check /p' Manin/EntropyGlobalRecordCoherence.lean; } > Types58.lean
lake env lean Types58.lean
```

Inspected 13 types. The axiom lists were subsets of `propext`, `Classical.choice` and `Quot.sound`.
A separate `lake env lean --stdin` probe importing the same module with `#check` and `#print axioms` on `pages_length`, `front_eq`, `advance_eq` and `decompose` passed with the same allowed axioms, bringing the total to 17.
