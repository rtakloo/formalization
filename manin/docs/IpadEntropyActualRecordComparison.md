# Comparing §30 records on the canonical sample

Issue #57. [arXiv:2612.37749v1, pp. 114–117](https://arxiv.org/pdf/2612.37749v1#page=115), (30.1)–(30.4). The checked source files match #43 `ca8eaa5c4db2165b10a5aa4596c1f04bb5a2c2df`, #49 `a055b926d3d4ee8a45f69397f54eb6083673b7ce`, #50 `4823617f7012f63b84382eb7e2fbf1b5475ee362` and #56 `c4738c75f068760650924dca11d9e1ad73d4a238`.

## Which partition is measured?

The stage with ordinal $b$ in `Fin B` has manuscript number $b+1$. The single initial pool has unit seed, specified initial state, identity product and empty previous record. The extra initial integer and copies never enter the record. The placeholder cell at stage zero is overwritten before the first save.

`actual` specializes #56's recursion. At a direct block, `ins` returns the increment, updated state, archimedean cell and test residue. The product is updated on the right. `reader.mark` stores only the cell alongside previous pages. The state is stored separately. `reader.save` prepends a completed page with its state, cell, integer and precisely the decorated lists with $j<r$. Unselected positions are `none`. The dependent stage indices are fixed by the cut. Past pages are stored newest first. `record` completes the current page in this encoding. No raw current block, frame, hidden list, or test residue is appended. `residue` reads the current test value from the direct recursion.

`plus` defines the terminal record split at this cut, paired with the list of strictly later test residues. Its prefix is `record`. Its remaining pages are generated in chronological order by `closeRecord` on the direct continuation. This is a cut-dependent encoding of the terminal record, not a claim of definitional equality to the last view's reverse list. `run_eq_iff_finish` proves by induction that the later replay history has exactly the fibers of the visible suffix paired with the later residues. In particular the singleton lists of marks in #43 carry no extra information.

`coarse_fibers` and `fine_fibers` are biconditionals. They remove the finite-image wrappers, invert the tail enumeration and compare exactly the selected lists. The latter uses `Applicable`, agreement of actual and replay insertion along the direct future at each point. The same decoration function is used on both sides. `relative_transport` transports numerator and denominator separately by the weight-preserving equivalence. At a zero-mass cell Lean division returns zero. The strict comparison is false there and no cancellation by cell mass occurs. `event_iff` transfers the strict event at the observed value. `record_union` bounds the weight of some such event for every $t>0$ by

$$
\frac{192B L\log(2Q)}{Tt\min(t,1)}
$$

under $T>0$, nonnegative normalized raw block laws (`Laws`), the insertion premise and $\log(2|A|)\le L\log(2Q)$. The strict-event factor four and shifted initial excess are inherited from #44. The label comparison requires no independence among stages.

## From frame hypotheses to the event

`Frames` requires, at each good direct block, accurate integral input at its slots, uniqueness of the fitted state, and a minimum satisfying the fixed tie convention whose padded increment, state, cell and test value are returned by the actual step. Collisions must preserve state and emit the identity increment with its corresponding marks. Given the kernel stabilization of #50 and injective fixed rank, `frames_correct` derives the transition comparison. `frame_union` needs these hypotheses only along the future of each cut. This alone does not test the first insertion. `future_frames` and `full_frame_union` instead start from every raw tree at the initial state and identity, including zero-weight trees, and supply all future hypotheses by following the original direct continuation. There is no assumed replay, fiber equivalence or marginal law.

## Integration limits

The result compares finite records conditional on the specified arithmetic data. Instantiate the initial state and background, prove the minimum, stabilizer and reachability premises, identify the actual cell and test maps, and establish accuracy of every passive decoration at full multiplicity depth. The latter is separate from checking direct insertions. Identify the full unrestricted §28 weights with the normalized block laws and prove the uniform alphabet and stage bounds. Proposition 30.2 remains open. Request bootstrap integration after #56 as a conditional reduction and keep `entropy-record-actual-application`, `entropy-law-sample-application` and `entropy-record-application` open.

## Verification

Separate mathematical and Lean reviewers checked the argument and its scope. Direct Lean 4.19.0 in the isolated project with the actual imports passed. No full Manin build.

```sh
export LEAN_PATH=.
lake env lean -o Manin/EntropyActualRecordComparison.olean Manin/EntropyActualRecordComparison.lean
{ echo 'import Manin.EntropyActualRecordComparison'; echo 'open Manin.Replay.Canonical'; sed -n 's/^#print axioms /#check /p' Manin/EntropyActualRecordComparison.lean; } > Types57.lean
lake env lean Types57.lean
```

Inspected 12 types. The axiom lists were subsets of `propext`, `Classical.choice` and `Quot.sound`.
