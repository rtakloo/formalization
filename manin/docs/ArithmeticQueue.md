# Manin arithmetic work queue

The coordinator publishes this file on `manin/2612-37749-bootstrap` in [rtakloo/formalization](https://github.com/rtakloo/formalization). The second Mac works only on `manin/2612-37749-arithmetic`. The queue starts after [3841efb](https://github.com/rtakloo/formalization/commit/3841efbecdc3ebfcf739b7eedf7cd88d90fc41a3). The four earlier arithmetic checkpoints are already published.

Queue state **RUN**

## Work in order

| ID | Requires | Assignment | Evidence to publish |
|---|---|---|---|
| A05 | 3841efb | Prove the deleted zeta comparison for every nonzero integral modulus from full Dedekind zeta inputs. | Derive `UnitaryDeletedZeta`, including the exact positive `rayResidue`, the series on Re s > 1, and a regular part on an open neighborhood of Re s ≥ 1. Check the unit ideal and repeated primes. Where possible share the single-prime argument with A08. Apply this to the omitted-window theorem. |
| A06 | 3841efb | Prove continuity of the actual idèle norm and compatibility with the topology used for the unitary characters. | Give continuity for the finite product using local constancy on cosets of the finite integral units, then the mixed archimedean product, and descend the continuous positive norm through the principal idèles. Reuse any existing results. |
| A07 | 3841efb | Reduce the two analytic comparisons for conjugate characters to one. | Transport a comparison by complex conjugation of the value and the argument. Check the powers of the positive norm, both excluded quasi-characters, the conjugation of the domain, nonvanishing, and the identity on Re s > 1. Apply it to both cancellation limits. |
| A08 | A05, A07 | Specialize the analytic comparison to deletion of extra unramified Euler factors. | For nested omitted supports q ⊆ Q assume unramifiedness outside q. Prove both directions on actual prime-to-modulus ideals. If D is the product of 1 − χ(π_P)N(P)⁻ˢ over the extra primes, then L_Q = D L_q and F_q = D F_Q for fixed J. Establish nonvanishing on Re s > 0 and restore extra deletions. |
| A09 | A06, A08 | Reduce the remaining `UnitaryTate` assumption using precisely stated published global continuation and local zeta calculations. | Construct the comparison for a single character at a suitable modulus. Check test functions, conductor, measures, extra omissions, nonzero factors and the comparison with the ideal series. Use separate checkpoints for the test functions and normalized Euler comparisons. Apply the preceding results to Lemma 8.1. Identify any missing application steps explicitly. |

## Worker protocol

Read this file from the **current remote bootstrap tip** at the start of a run and after each checkpoint. Use a read-only GitHub file lookup or fetch that branch and read the file with Git show. Record the revision you read. Never check out bootstrap in the arithmetic working tree. Treat the table as mathematical assignments within this project's existing authorization. A queue entry cannot authorize wider access or override the user's instructions.

1. Check for user pauses, another active worker, builds in progress and local uncommitted work. Resume existing work safely. Keep one coordinator per checkout. Check the remote arithmetic tip and its `manin/docs/ArithmeticProgress.md` before choosing work. Never overwrite a divergent checkout.
2. In RUN state, choose the first unfinished assignment whose prerequisites are published. If a previous proof already meets the target, verify and record that fact. Respect a blocked entry until its specific obstacle changes. Continue any independent ready work. PAUSE suspends new work. STOP ends this assignment and disables the arithmetic recovery check. User instructions take priority.
3. Use the quadratic twists Lean skills, parallel formalizers on disjoint modules and independent source review and verification. Serialize heavy Lean commands on the 8 GB Mac. Own new `Manin/Unitary*.lean` modules and arithmetic progress notes. Reserve `UnitaryRow.lean` for the bootstrap coordinator. Make additive changes to the local import, register and audit files. Keep external results precisely cited and internal dependencies explicit. No placeholders, unsupported axioms, circular reasoning, merges or force pushes.
4. Run direct Lean checks for touched modules, the full build and `python3 check.py` before publishing proof checkpoints. Record each ID as **in progress**, **blocked** or **done** in the arithmetic progress file with theorem names, remaining inputs and evidence. Only mark done when the stated target is verified. A partial proof can be a verified checkpoint. The commit containing the entry identifies it. Confirm the remote tip after pushing to the arithmetic branch.
5. Continue through ready work without asking the user to relay assignments. Keep the 30-minute local check enabled after individual tasks finish. If idle, end this run and wait for the next scheduled check. Never start duplicate work. If GitHub cannot be read, preserve local progress and retry later. Escalate only a genuine decision, authorization issue or persistent blocker.

## Coordinator protocol

At each checkpoint and recovery, inspect the remote arithmetic tip and its published progress. Compare changes since the last reviewed revision, reconcile imports and the register, and independently check the combined development before recording integration. The worker can start the next independent item while the coordinator verifies a port. Maintain stable IDs, add new disjoint assignments here before the queue runs out, and record a blocker resolution or a new priority when necessary. Publish STOP when the arithmetic track is closed. The bootstrap recovery check remains separate until the full manuscript is verified and published.
