# Full-depth localization of §30 auxiliary lists

Issue #59. I read [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1#page=115), especially §20 (20.3) p. 95, §§27–29 pp. 106–114 and §30 pp. 114–117. The excluded support and collision convention appear on p. 108. The direct increments, auxiliary lists and reduction moduli appear on pp. 114–115. This result is conditional on the arithmetic model.

## Invariant and preservation

After stage $i$ with $n$ stages remaining, `Remaining d i n x` says that every prime in **every** possible raw block of stage $i<j\le i+n$ has stored coordinate equal to the localization of $x.1=H_i$. This quantifies over alternative blocks, including copies and blocks with repeated primes or excluded support. It starts at the identity. It concerns $H_i$ as required for decorations. The background $Y_0$ enters the target coset used to fit the increment.

* `Separated d B` requires that, for each good direct block and every later possible raw block through $B$, each later prime is outside that direct block and satisfies #50's `Outside`. The latter means all state representatives have a common coset there and its stabilizer is contained in $K_p$. This is sufficient and can be stronger than separation just on selected paths.
* For a good insertion, `FitsStep` requires a fitted frame with increment stored by `pad`. At a future prime the target coset is unchanged. Thus the increment stabilizes the common coset and belongs to $K_p$ by `later_integral`. Right multiplication preserves accuracy by `live_mul`. The stored coordinate at a consumed place need not remain accurate.
* For a collision the increment is the identity. `remaining_collision` only shrinks the future range. No assumption of distinctness or avoidance of excluded primes in the **passive** block is used.
* `FittedPath` iterates these premises along direct blocks only. `fitted_of_frames` derives it from #57's `Frames`. In particular minimum size, kernel stabilization and the tie convention are separate issues from preserving local accuracy once the fitted increments are known.

The timing matters. For example, in additive notation take $F=L_p=\mathbb Z$, identity localization, $K_p=2\mathbb Z$ and reduction of even integers modulo four. Two successive increments of one both pad to zero. The final rational product is the integral element two, yet the stored residue is zero instead of two. This example violates the required increment integrality and illustrates why final integrality alone cannot recover earlier discarded coordinates. It is not a counterexample under the stated hypotheses.

## Which values were checked?

`entropy_target_bounds` locates every leaf, including every nested copy, in the future range. `localized` packages the **true** localization of the rational product with its newly justified membership in $K_p$. By #50's `passive` and subtype equality, `full_depth` identifies the stored reduction with this localization reduced at $e\,\mathrm{count}_p(\mathrm{slots}(w))$. Thus a prime occurring twice is read at depth $2e$ even when inserting that block would cause a collision. No reduction at depth $e$ is used to reconstruct it. Equality holds simultaneously at all coordinates of the dependent modulus.

`remaining_seek` follows #56's actual direct splits. `remaining_actual` instantiates it for each canonical stage, starting at the identity. `record_full_depth` proves that the current visible list field of #57's record equals the rationally computed one for every such stage, with exactly tags $k<r_b$ selected and all other positions empty. This is the field archived on the next step. Equal-valued paths retain their own tags. No weight or positivity argument is needed for the localization proof. The canonical views carry #56's finite probability hypotheses.

## Pins and open applications

The checked sources match #50 `4823617f7012f63b84382eb7e2fbf1b5475ee362` and #57 `0eb0a0a630c6a6531f93f4ef77acf2e6639f5340`. Bootstrap `b2178aa51d7b0b34849c0c20a7f2d9d048a30e6b` has the same #50 source. Arithmetic `b49e4852dac5cfaadfb84365511b68065bd1d4fd` includes a prime-weight cap in `UnitaryMarkBlockCollision.lean` and a per-tuple normalized law input in `UnitaryMarkDiagonal.lean`. Neither supplies the actual frame and separation hypotheses here.

For the manuscript instantiate the place groups, including all relevant places over each rational prime, the power reductions, and the product modulus interpretation. Verify that the disjoint prime ranges and avoidance of state representative support hold on the unrestricted copied spaces, and identify the common coset stabilizers. Supply fitted increments or the stronger frame premises, including the actual excluded-support test and background integrality at good insertion slots. The actual §28 weights, kernel hypothesis for replay, and cardinality estimates remain separate. Request bootstrap integration as a conditional reduction. Keep `entropy-record-actual-application`, `entropy-law-sample-application` and `entropy-record-application` open. This does not establish Proposition 30.2.

## Verification

Separate mathematical and Lean reviewers checked the argument and its scope. Direct Lean 4.19.0 in the isolated project with the actual imports passed. No full Manin build.

```sh
export LEAN_PATH=.
lake env lean -o Manin/EntropyPassiveDepthAccuracy.olean Manin/EntropyPassiveDepthAccuracy.lean
{ echo 'import Manin.EntropyPassiveDepthAccuracy'; echo 'open Manin.Replay.Canonical'; sed -n 's/^#print axioms /#check /p' Manin/EntropyPassiveDepthAccuracy.lean; } > Types59.lean
lake env lean Types59.lean
```

Inspected 12 types. The axiom lists were subsets of `propext`, `Classical.choice` and `Quot.sound`.
