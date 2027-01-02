# Rational frames and the §30 replay rule

Issue #50, conditional application. Read [arXiv:2612.37749v1, pp. 94–95, (20.3)](https://arxiv.org/pdf/2612.37749v1#page=95) and [pp. 114–117, (30.1)–(30.4)](https://arxiv.org/pdf/2612.37749v1#page=115). Imported #49 at `a055b926d3d4ee8a45f69397f54eb6083673b7ce`.

## Constructed rule

`Arithmetic.Data` models the rational group by `F`, each local group by `L p`, compact subgroup by `K p` and left action on cosets by `Z p`. To index by rational primes, group **all** places over each prime together. A new contact tuple needs the designated component and the unchanged integral cosets at the other places above that prime. Use trivial factors at unused nonprime indices. The identification with the actual finite adelic cosets is external.

`Live` retains both the rational product and integral coordinates. `pad` embeds an increment with dummy ones wherever it is nonintegral. Only the projection and reduction on the product group are multiplicative. `Accurate` identifies the stored coordinate with the true localization. `Reach` requires accuracy and background integrality at the current slots, a local condition to check along actual histories.

For $Y=Y_0H$, `target` uses $Y_p^{-1}g_pK_p$ at new slots and the incoming state's representative elsewhere. `Fits` means $h_p c_{s',p}K_p$ equals that tuple at every index, in the orientation of (20.3). `Best` minimizes size and then a fixed natural-number rank. Use an injective enumeration of rational frames fixed before choosing the test prime. State uniqueness for a fitted tuple and rank injectivity imply `best_unique`. Existence of a minimum for reachable targets still uses the frame theorem and discreteness.

The exact stabilizer premise `KernelFix` is

```lean
∀ b, Good d b → ∀ p ∈ d.slots b, ∀ k : d.K p, d.reduce p d.e k = 1 →
  k.val • d.contact b p = d.contact b p
```

At a good block each prime occurs once. Equal reductions of the incoming products imply that $(Y_0H_2)(Y_0H_1)^{-1}$ lies in this kernel at each new slot. Applying the inverse action gives equal targets. `target_eq` proves this step, so choosing any accurate lift of the residue gives the same tuple. `insert_best` and `step_correct` identify the selected frame, state, archimedean cell and test value. The rule is total by an identity fallback if a lift or minimum is absent. The correctness theorem excludes that fallback under its hypotheses. `collision` separately proves the prescribed identity and state retention on excluded blocks or repeated primes.

At an untouched prime where all representatives have the same coset with stabilizer contained in $K_p$, `later_integral` deduces integrality of the fitted increment. `live_mul` then propagates accuracy under right multiplication. Apply this at future slots and the test prime after verifying disjointness and representative support. `passive` reads every tagged leaf, even on collision blocks, at depth $e$ times the occurrence count of the prime. It describes stored coordinates. Accuracy at the read is needed to interpret them as rational reductions.

## Probability and scope

`arithmetic_replay` proves the positive-fiber implication for the finite images of #43's copied prefix and later history. The prefix retains the previous record, current mark and state, and the selected decorated lists. The later history retains states, cells, test residues and selected lists. Distinct paths survive equal raw values. `arithmetic_union` applies #49's common-sample reindexing and averaging to this total rule with arbitrary nonnegative normalized block laws, yielding $192|J|L\log(2Q)/(Tt\min(t,1))$ for $t>0$ under the logarithmic comparison. Neither theorem assumes replay or a marginal law. Both apply even to fallback histories. To identify their event with (30.4), verify the local hypotheses above inductively on all reachable paths, the test and cell maps, consistency and coverage of the views, the cardinality bound and actual weights.

## Pinned source comparison

* Bootstrap `a64791a3c2bd9530e4fcf92990aece6edc15b078` and arithmetic `b49e4852dac5cfaadfb84365511b68065bd1d4fd` were read without modifying either branch. `UnitaryResidueCharacters.lean` treats §20 Brauer residue characters. `UnitaryActualMixFrames.lean` concerns §35 frame averages. Neither identifies the local stabilizer or minimum frame above.
* On the arithmetic pin, `UnitaryMarkDiagonal.lean` supplies `UnitaryDepthLaw` with a normalized finite support **per ideal tuple** as input. `UnitaryActualCuspFiber.lean` also leaves the geometric contact law as input. `UnitaryMarkBlockCollision.lean` bounds a prime weight. These results do not supply the complete §28 raw block law with all insertions. For a specified tuple, restrict the contact weights to their support, retaining unequal weights. A full application still needs the outer tuple law, its combination with the contact factors before restrictions and their identification with the block types. I found no such instantiated input in the checked sources and did not verify the union for concrete arithmetic weights.

Request bootstrap integration after #49 as a conditional reduction. Leave `entropy-law-sample-application` and `entropy-record-application` open. No shared register changes.

## Verification

Separate mathematical and Lean reviewers checked the argument and its scope. Direct Lean 4.19.0 in the isolated project with the actual imports passed. No full Manin build.

```sh
export LEAN_PATH=.
lake env lean -o Manin/EntropyArithmeticReplayRule.olean Manin/EntropyArithmeticReplayRule.lean
{ echo 'import Manin.EntropyArithmeticReplayRule'; echo 'open Manin.Replay'; sed -n 's/^#print axioms /#check /p' Manin/EntropyArithmeticReplayRule.lean; } > Types50.lean
lake env lean Types50.lean
```

Inspected 10 types. Each axiom list contained only `propext`, `Classical.choice` and `Quot.sound`.
