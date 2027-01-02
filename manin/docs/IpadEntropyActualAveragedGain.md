# Proposition 30.2 on the finite auxiliary sample

Issue #44 covers the probability calculation in [arXiv:2612.37749v1, §30, Proposition 30.2 and (30.4)](https://arxiv.org/pdf/2612.37749v1#page=117), printed p. 117, using Lemma 30.1. The result is conditional on the record and sample identifications below.

## Records and the fixed stage

Fix a manuscript stage $b$. In Lean, `e` and `b i` denote nonnegative probability weights on earlier data $E$ and the blocks $B_i$. Take $T>0$. The named space `GainSample` is `EntropyAuxiliarySample E B T × (Fin n → Fin T)`, with the auxiliary weight multiplied by $T^{-n}$. The tuple is the later integers. The earlier component supplies the observation $X=x_b$ in a finite alphabet $A$, with $m=|A|$. Block types can be the tagged slots of #38. Equal underlying values at different indices still contribute separately, including in the copied lists.

* `entropy_gain_slice` evaluates **every** observable on the remaining point on the slice $r_b=a$ as $1/T$ times its point sum. The point retains the earlier data, all $T+1$ tails and the later integers. The coarse and fine labels are $(a,P_a)$ and $(a,P_a,D_a)$, where $D_a$ records the additional information. Both relative weights on a slice cancel the same factor $1/T$.
* `entropy_gain_conditional` cancels the positive tuple mass in the joint and prefix sums. Thus conditioning on the later integers in addition to $P_{a+1}$ leaves the law of $X$ unchanged. The prefix may inspect the entire raw copied array. Neither the prefix nor $X$ reads the later integers. The algebraic formula uses Lean division at zero. Only positive-mass cells are used as conditional probabilities.
* `GainReplay` is the sole record implication. For every $a<T$ and two **positive-mass** points, equality of $(P_{a+1},\text{later integers})$ must imply equality of $(P_a,D_a)$ evaluated after exchanging tail $0$ with tail $a+1$ on both points. The exchange preserves the product weight and $X$. In `gain_mono`, restriction to positive support ensures a projection is needed only on attained positive cells. Zero-weight paths impose no extra replay condition.

## Bounds and quantifiers

For any such records, `entropy_gain_average` bounds the fine minus coarse excess for every real $u$ by

$$
\frac1T\sum_{a=0}^{T-1}(E_u(P_{a+1})-E_u(P_a)).
$$

For $u\ge0$, `entropy_gain_increment` telescopes $g(a)=E_u(P_a)-E_u(P_0)$, so $g(0)=0$ even when the initial excess is nonzero. The terminal bound follows from $E_u(P_T)\le1$ and $1-E_u(P_0)\le\min(1,mu)$. Thus the gain is at most $\min(1,mu)/T$.

For all $t>0$, put $h=\min(t,1)/4$. For $m\ge1$, `entropy_gain_grid` proves summability and a bound $12\log(2m)/h$ on the sum of $\min(1,m\exp(-kh))$ from $k=0$. With $L=1+\log m$ and $\delta=h/L$, each term is at most $\exp(1-k\delta)$ by splitting at $k\delta=1$. Use $\delta\le2(1-\exp(-\delta))$, $\exp(1)\le3$ and $L\le2\log(2m)$. Monotonicity gives nonnegative gains for comparison of the infinite sums.

`entropy_gain_stage` applies `entropy_refinement_nonneg` on the original weighted sample to the **strict** event $\mu_b^+(x_b)>\exp(t)\mu_b(x_b)$. Its weight is at most $192\log(2m)/(Tt\min(t,1))$. The constant is $4$ from Lemma 30.1 times $12$ from the grid times $4$ from $1/h$.

`entropy_gain_union` allows different stage spaces on a common finite weighted domain. For every stage $k\in K$, `GainStage.law` requires pushforward equality for all real observables under its read map. The union uses only nonnegativity and those marginal laws. With $\log(2m)\le C\log(2Q)$ the bound for **some** stage is

$$
\frac{192 |K| C \log(2Q)}{T t \min(t,1)}.
$$

## Remaining application and integration

For (30.4), instantiate the common manuscript sample, its stage read maps and marginal laws, identify the tagged partitions and observed values with the manuscript records and residues, and supply the normalized weights. Use #43's finite prefix and extra labels with its replay theorem to discharge `GainReplay` for the chosen insertion rules. The module itself is independent of #43. To obtain the stated uniformity, take $A=G_e(q)$ and verify the logarithmic comparison with $C$ depending only on $G,e$ and the stage count bounded in terms of $b_{\max}$. No dependence on the insertion rules enters the numerical bound. These applications are outside the finite theorem.

Proposed bootstrap integration after #38 is to import `Manin.EntropyActualAveragedGain` and record the conditional stage and union estimates separately from the open geometric application. No shared register or umbrella import changed.

## Verification

Lean 4.19.0, with actual imports from the #38 iPad tree at `43af1ae2388913e05c6704d35f7156e10cd71618` and bootstrap dependencies at `ccb5fb342efa4ca7109f407dc8882972404a0474`. In the temporary project with the copied module and dependencies on `LEAN_PATH=.`, the following succeeded.

```sh
lake env lean -o Manin/EntropyActualAveragedGain.olean Manin/EntropyActualAveragedGain.lean
{
  echo 'import Manin.EntropyActualAveragedGain'
  echo '#check Manin.GainReplay'
  sed -n 's/^#print axioms /#check Manin./p' Manin/EntropyActualAveragedGain.lean
} > Types44.lean
lake env lean Types44.lean
```

Inspected the seven public theorem types and the replay signature. Each embedded `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`. These are direct module checks, with no full project build.

## Checked connection to #43

In the isolated project with both compiled modules, `LEAN_PATH=. lake env lean Connect44.lean`
accepted the following temporary probe. Both declarations reported only
`[propext, Classical.choice, Quot.sound]`. The positive-mass arguments may be
ignored because #43 proves replay for all points of its local model.
The second check uses finite images, allowing infinite ambient record types.
This tests one stage and leaves the common law and arithmetic identifications open.
Keeping the probe here avoids a new module dependency on #43.

```lean
import Manin.EntropyActualReplayApplication
import Manin.EntropyActualAveragedGain
namespace Manin
open Replay
variable {E H S M C A : Type} {W : ℕ → Type} [Group H] {T i n : ℕ}
    [Fintype E] [∀ d, Fintype (W d)] [Fintype A] [DecidableEq A]
    (r : Rule W H S M) (prev : E → C × S) (base : E → H)
    (e : E → ℝ) (b : ∀ k, EntropySlot W T i n k → ℝ) (X : E → A)
omit [Fintype E] [∀ d, Fintype (W d)] in
theorem replayConnection : GainReplay e b (P r prev base) (D (n := n) r prev base) :=
  fun a s t _ _ h => finite_replay r prev base a s t h
#print axioms replayConnection
open scoped Classical
theorem replayBound (hT : 0 < T) (he : ∀ x, 0 ≤ e x) (hb : ∀ j x, 0 ≤ b j x)
    (he1 : ∑ x, e x = 1) (hb1 : ∀ j, ∑ x, b j x = 1) {t : ℝ} (ht : 0 < t) :
    (∑ s, if gainBad e b (P r prev base) (D (n := n) r prev base) X t s then
        gainSampleMass e b s else 0) ≤
      192 * Real.log (2 * (Fintype.card A : ℝ)) / (T * t * min t 1) := by
  obtain ⟨hp,hd⟩ := finite_images (T := T) (i := i) (n := n) r prev base
  letI := Fintype.ofFinite (PrefixImage r prev base T i n)
  letI := Fintype.ofFinite (LaterImage r prev base T i n)
  exact entropy_gain_stage e b _ _ X hT he hb he1 hb1 (replayConnection r prev base e b) ht
#print axioms replayBound
end Manin
```
