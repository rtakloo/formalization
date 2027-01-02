# The common §30 sample and the replay bound

Issue #49. [arXiv:2612.37749v1, pp. 115–117](https://arxiv.org/pdf/2612.37749v1#page=115), especially (30.1), Lemma 30.1 and Proposition 30.2 (30.4). Checked against iPad `51afd4139fcb2cc01f0a9f57809bfa9d62df3a3e`. The theorem is a finite probability application conditional on the local insertion model.

## One sample, successive cuts

At the first stage take earlier data $E$ including the first raw block. A `Pool` is #38's nested law space. Tail zero is the direct continuation, the other $T$ tails are the stage's full tagged lists. The external integers consist of the current integer and $n$ future integers. The weight is the early weight times the product of the tree weights times $T^{-(n+1)}$.

* `Cut.start` uses the identity. To advance, `archive` keeps **all** old copied lists and the current integer with the early data. `splitStage` opens only the direct continuation. Its direct block joins the early data, its remaining direct tail takes slot zero, and its copied lists take successor slots. The first remaining integer becomes current. The inverse reconstructs the same tagged tree, even if two entries agree in value.
* `move_mass` proves the product identity pointwise. `next_probability` and `next_nonneg` propagate the early probability conditions from normalized nonnegative block weights and $T>0$. Unused depths may have singleton probability spaces. At the last stage $n=0$, no further split is needed.
* `Cut.next` iterates this operation. There is no arbitrary marginal constructor. `Cut.weight` composes the resulting identity with #38's flattening and named-sample transport. `Cut.push` reindexes the sum for every real observable, proving `stage_law` on the original common domain. No ratio by an atom occurs. In particular #44's slice observable has the factor $1/T$ and the independent later tuple has mass $T^{-n}$, even when the prefix inspects copied lists. There is no independence assumption between different stages.
* `stage_replay` uses #43's `finite_replay` on the finite images of the actual prefix and later maps. Equality with one extra copied list and equal later integers determines the fine label after the swap for all points. This suffices on positive support, where #44 factors through attained cells. Zero atoms contribute no mass and need no probabilistic conditioning.

## What the union says

For a common nonnegative mass, normalized block weights, one rule and any finite family of such views, `replay_union` bounds the weight of at least one strict increase $\mu_b^+(x_b)>e^t\mu_b(x_b)$ for every $t>0$ by

$$
\frac{192 |K| L\log(2Q)}{Tt\min(t,1)}
$$

provided $\log(2|A|)\le L\log(2Q)$. Here the measures refer to the constructed labels. The imported proof uses $E_u(P_a)-E_u(P_0)$, so the initial value vanishes without setting the initial excess to zero. The factor is $4$ from the strict event times $12$ from the grid majorant times $4$ from $h=\min(t,1)/4$. The constant is uniform in the rule.

## Application still open

A `View` supplies an early probability, a generated cut and maps `prev : E → C × S`, `base : E → H`, `obs : E → A`. One must cover every stage consistently. Identify these maps with the previous record and current mark including state, the accumulated frame $H_b$, and the test residue $x_b$. The archive is raw data. Revealing it wholesale in the prefix would change the event. Later marks must encode precisely the later states, archimedean cells and test residues. For `Replay.Rule W H S M`, realize multiplicative reductions at every tagged modulus, the excluded support, collision convention and fixed minimum-frame choice factoring through the incoming state and reductions. Verify the actual block probabilities and cardinality comparison for $A=G_e(q)$ and bound the stage count by $b_{\max}$.

Bootstrap at `a64791a3c2bd9530e4fcf92990aece6edc15b078` should import this reduction after #38, #43 and #44. Keep `entropy-law-sample-application` and `entropy-record-application` open for the manuscript identifications. No shared files changed.

## Verification

Separate mathematical and Lean reviewers checked the argument and its scope. Direct Lean 4.19.0 in the isolated project with the actual imports passed. No full Manin build.

```sh
export LEAN_PATH=.
lake env lean -o Manin/EntropyReplayGainApplication.olean Manin/EntropyReplayGainApplication.lean
{ echo 'import Manin.EntropyReplayGainApplication'; echo 'open Manin.Replay'; sed -n 's/^#print axioms /#check /p' Manin/EntropyReplayGainApplication.lean; } > Types49.lean
lake env lean Types49.lean
```

Inspected 8 types. Each axiom list contained only `propext`, `Classical.choice` and `Quot.sound`.
