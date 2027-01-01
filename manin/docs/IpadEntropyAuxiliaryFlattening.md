# Auxiliary-list paths in §30

[Issue 35](https://github.com/rtakloo/formalization/issues/35) · [v1 p. 115](https://arxiv.org/pdf/2612.37749v1#page=115) · [replay argument at a607bda](https://github.com/rtakloo/formalization/blob/a607bda5da2825a85a8c6e155d847774701f56e7/manin/docs/IpadEntropyReplayBridge.md) · [Lean module](../Manin/EntropyAuxiliaryFlattening.lean)

**Direct Lean 4.19.0 check passed.** This is a standalone Std module. Bootstrap integration and the project gate are pending.

## Representation

For a list at stage $i$ put $n=L-i$. Scanning destinations in increasing order gives the recursion

$$
 A(i,0)=1,\qquad
 A(i,n+1)=W_{i+1}\times (\mathrm{Fin}(T)\to A(i+1,n))\times A(i+1,n).
$$

The second field consists of the $T$ new lists rooted at the next stage. The third field scans the remaining destinations **in the original list**. Both have the same shape and separate data. This is the successive first-factor decomposition of the product over all later stages in the replay argument. No stage integer is sampled inside a list.

An `EntropyLeaf T n` stops at the next direct slot, enters its copy via `more (some j)`, or skips to later destinations via `more none`. Lean index $j$ labels manuscript copy $j+1$. Thus a direct path to a distant stage skips all intermediate stages. A nested path records every intermediate stage it enters together with the corresponding copy number. The skipped stages are uniquely determined by these positions and the destination. The enumeration reads the direct slot, recursively scans the copies in increasing index order, then continues the outer list.

## What was checked

* `entropy_target_bounds` puts the absolute target in $(i,i+n]$. Flat data assign a value of $W_d$ to each path targeting $d$. The raw types can vary with the destination.
* `entropy_pack_flatten` and `entropy_flatten_pack` establish both inverses by induction. There is no equality test on raw outcomes.
* `entropy_leaf_once` gives one occurrence of each possible path in the enumeration. Consequently the filtered count in `entropy_leaf_count` counts distinct paths. For $i<d\le i+n$ it is $(T+1)^{d-i-1}$, since at every intervening stage there are $T$ copy choices and one skip. The next destination contributes only the direct path.
* `entropy_flatten_factors` compares the independently recursive list of weights with evaluation over the enumerated leaves. `entropy_flatten_weight` takes the right-associated product with terminal one on both sides. This proves pointwise preservation for any raw weight family, including nonnegative reals, zeros and repeated factors. Neither normalization nor commutativity is used.
* With $T=1$, $i=0$, $n=2$ and raw type `Fin 3`, two examples check the concrete tree and flat function against each other in both directions. The three values are 0 at stage one, 1 in the nested stage-two slot and 2 in the direct stage-two slot.

## Verification and handoff

From the checkout's `manin/` directory, using the official temporary Linux release:

~~~sh
/tmp/check35/lean-4.19.0-linux/bin/lean --version
/tmp/check35/lean-4.19.0-linux/bin/lean Manin/EntropyAuxiliaryFlattening.lean
python3 -B check.py --plan
~~~

Lean reported 4.19.0, commit 6caaee842e94. The direct check exited zero. The seven public theorem reports list only `propext` and `Quot.sound` for the inverses, factor list and product. The range and two counting results additionally list `Classical.choice`. Two independent reviewers checked the combinatorics and proofs and reran Lean.

The plan check stopped at the import-closure check with `check library imports {'Manin.EntropyAuxiliaryFlattening'}`. Issue 35 restricts the worker to this module and report. The bootstrap maintainer must add the import, register declarations and run the full project gate before integration. No project build ran here.

At [bootstrap 840b272c1604f24379e32974cb0c4173f08ad390](https://github.com/rtakloo/formalization/tree/840b272c1604f24379e32974cb0c4173f08ad390/manin/Manin), EntropyAuxiliarySample uses a dependent finite tail with coordinate zero for the actual tail. To connect it, enumerate the leaves by finite indices, transport the weight fold to the finite product, and reindex sums using the two inverse maps. Keep the later stage integers separate. EntropyAttainedFiber requires equality of fine outputs on attained coarse fibers. This module does not supply that arithmetic premise, the averaged increment, Proposition 30.2 or an asymptotic.
