# §30 replay on attained fibers

[arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1#page=115), pp. 115–117,
(30.1)–(30.4). See also [the insertion and deadline argument](IpadEntropyReplayBridge.md).
The Lean result is conditional on a local model of insertion. It proves
the fiber implication in that model. It does not assume a fiber implication.

## What is determined

Fix b = i and n later stages. Take E through the current raw block.
Use prev for the preceding record, the current archimedean cell and
the current state, grouped as ((Fprev, cell), state). The current test
residue is an observable of E, not part of this prefix. Use base for H_b.
On slice a, #38 repacks the indexed tails and the later integers.
Replay.exchange uses this equivalence and entropyAuxiliarySwap. It
retains the integer tuple and the first a lists, puts list a+1 in slot
zero and recomputes all decorations. The fixed integer a is implicit
in the slice. In a union of slices it must be included in both records.

The extra list stores the entire raw nested tree and a reduction at
every tagged leaf. At a direct step the singleton entropyActualTrace
reads only the reduction at that step. The determinacy lemma gives equal
next states, increments and marks. For each surviving path p, the
monoid homomorphism law gives red_p(H h) = red_p(H) red_p(h), in this
order. The selected passive subtrees are read at H h, including every
nested path. They trigger no insertions. The recursion continues only
on the remaining direct tail. Thus a direct reduction expires before
the update and a passive one after that update. No reduction at an
expired coordinate needs arithmetic meaning.

Replay.replay derives the copied fine record from (P_(a+1), R), including
when a+1 = T. The later history stores the later states, singleton marks
(cell and test residue), integers and selected lists. This encodes
(F_last, later test residues) together with the retained prefix and a.
Replay.attained constructs a projection only on the image of positive
atoms, for any mass including the named conditional slice mass from
#38 (raw product times T^(-n)). Zero-weight atoms need no representative.

Replay.P and Replay.D use ranges over all realizable raw inputs, even
those of zero weight. Their equality is exactly equality of the encoded
records. The bounded prefix index supplies a common codomain for lengths
0 through T without tagging the output with an extra index. These ranges
are finite for finite E and W d by finite_images. For the probability
comparison specialize B to EntropySlot W T i n, use these two functions,
and apply finite_replay to the record equality, ignoring both positivity
arguments. The swap is definitionally the permutation of slots 0 and
a.succ. The positive-support projection remains separate from these
finite ambient ranges.

## Arithmetic obligations

For raw block w take slots w with multiplicity and e at the prescribed
depth. The full profile at p is e times count p. The Lean input fields
are, with Q w = residue w (depth e slots w),

~~~lean
red : ∀ w, H →* Q w
excluded : Sigma W → Bool
choose : ∀ w, S → Q w → H × S
mark : ℕ → S → H → M
~~~

Here excluded tests fixed forbidden support. A repeated prime in the
same block also forces identity and unchanged state. Different paths
with identical values remain different coordinates. The profile indexes
the residue family. Identifying that family with the actual local
images at the specified places and full prime powers remains external.
Repeated depth-e projections alone do not justify that identification.

Use a rational component of H alongside a product of padded local
images. The maps red project the latter. Do not require a global
reduction homomorphism on rational points. At a live coordinate the
initial and incremental projections must agree with the integral local
reductions. Pad unused coordinates by identity. On reached noncollision
inputs, choose must return the actual fixed-tie minimum increment
(including its rational component and future projections) and state
from the raw block, state and reduction alone. This requires the depth
kernel and translated coset argument, integrality at future and test
places, and the frame rule of (20.3). The mark must read the actual
cell and test residue from the increment, using defaults off the
attained domain if necessary. Lean does not construct these geometric
data, prove (30.2) or (30.3), or establish Proposition 30.2.

The regression uses a two-element group, T = 2 and two later stages.
The direct blocks repeat 3 at e = 2. The ordinary choice would add one,
but collision forces identity. Both passive copies read the same bit.
Two different frames give equal histories with zero selected lists
and different histories with one selected list. This toy test checks
the depth count and passive visibility. It does not model the arithmetic
prime ranges or certify a residue group at that depth.

## Verification and integration

iPad base 43af1ae2388913e05c6704d35f7156e10cd71618 and bootstrap
ccb5fb342efa4ca7109f407dc8882972404a0474. The isolated Lean 4.19.0
project used the #38 compiled modules and the following direct checks.
Two independent readers checked the proof and types, including the
finite range construction, passive example and need for rational marks.
No full project build was run. Proposed bootstrap import
`Manin.EntropyActualReplayApplication` after the bridge, determinacy
and attained fiber modules. Register replay, attained and finite_replay
as local-model results, leaving arithmetic realization open.

~~~bash
export LEAN_PATH=.
for name in EntropyRefinement EntropyPositiveSupport EntropyAttainedFiber EntropyRecordDeterminacy EntropyActualReplayApplication
do
  lake env lean -o "Manin/$name.olean" "Manin/$name.lean"
done
{ echo 'import Manin.EntropyActualReplayApplication'
  sed -n 's/^#print axioms /#check Manin.Replay./p' Manin/EntropyActualReplayApplication.lean
} > Types43.lean
lake env lean Types43.lean
~~~

All checks passed. The new module produced no warnings.

~~~text
'Manin.Replay.run_eq' depends on axioms: [propext, Quot.sound]
'Manin.Replay.decode' depends on axioms: [propext, Quot.sound]
'Manin.Replay.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Manin.Replay.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Manin.Replay.finite_replay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Manin.Replay.finite_images' depends on axioms: [propext, Classical.choice, Quot.sound]
'Manin.Replay.Test.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
Manin.Replay.run_eq {W : ℕ → Type} {H S M : Type} [Group H] {T i n : ℕ} (r : Manin.Replay.Rule W H S M)
  (x : Manin.EntropyNested W T i n) (s : S) (h g : H) (u : Fin n → Fin T)
  (hr : ∀ (p : Manin.EntropyLeaf T n), (r.red (Manin.Replay.raw x p)) h = (r.red (Manin.Replay.raw x p)) g) :
  Manin.Replay.run r x s h u = Manin.Replay.run r x s g u
Manin.Replay.decode {W : ℕ → Type} {H S M : Type} [Group H] {T i n : ℕ} (r : Manin.Replay.Rule W H S M)
  (x y : Manin.EntropyNested W T i n) (s : S) (h g : H) (u : Fin n → Fin T)
  (he : Manin.Replay.decorate r h x = Manin.Replay.decorate r g y) :
  Manin.Replay.run r x s h u = Manin.Replay.run r y s g u
Manin.Replay.replay {W : ℕ → Type} {H S M E C : Type} [Group H] {T i n : ℕ} (r : Manin.Replay.Rule W H S M)
  (prev : E → C × S) (base : E → H) (a : Fin T) (x y : Manin.Replay.Space E W T i n)
  (h :
    (Manin.Replay.prefixRecord r prev base (↑a + 1) x.1, x.2) =
      (Manin.Replay.prefixRecord r prev base (↑a + 1) y.1, y.2)) :
  (Manin.Replay.prefixRecord r prev base (↑a) (Manin.Replay.exchange a x).1,
      Manin.Replay.later r prev base a (Manin.Replay.exchange a x)) =
    (Manin.Replay.prefixRecord r prev base (↑a) (Manin.Replay.exchange a y).1,
      Manin.Replay.later r prev base a (Manin.Replay.exchange a y))
Manin.Replay.attained {W : ℕ → Type} {H S M E C : Type} [Group H] {T i n : ℕ} (r : Manin.Replay.Rule W H S M)
  (prev : E → C × S) (base : E → H) (a : Fin T) (mass : Manin.Replay.Space E W T i n → ℝ) :
  let P := fun z => Manin.Replay.enlarged r prev base a ↑z;
  ∃ f, ∀ (z : Manin.EntropyPositiveSupport mass), f ⟨P z, ⋯⟩ = Manin.Replay.fine r prev base a ↑z
Manin.Replay.finite_replay {W : ℕ → Type} {H S M E C : Type} [Group H] {T i n : ℕ} (r : Manin.Replay.Rule W H S M)
  (prev : E → C × S) (base : E → H) (a : Fin T) (x y : Manin.Replay.Space E W T i n)
  (h : (Manin.Replay.P r prev base (↑a + 1) x.1, x.2) = (Manin.Replay.P r prev base (↑a + 1) y.1, y.2)) :
  (Manin.Replay.P r prev base (↑a) (Manin.Replay.exchange a x).1,
      Manin.Replay.D r prev base a (Manin.Replay.exchange a x)) =
    (Manin.Replay.P r prev base (↑a) (Manin.Replay.exchange a y).1,
      Manin.Replay.D r prev base a (Manin.Replay.exchange a y))
Manin.Replay.finite_images {W : ℕ → Type} {H S M E C : Type} [Group H] {T i n : ℕ} (r : Manin.Replay.Rule W H S M)
  (prev : E → C × S) (base : E → H) [Fintype E] [(d : ℕ) → Fintype (W d)] :
  Finite ↑(Manin.Replay.PrefixImage r prev base T i n) ∧ Finite ↑(Manin.Replay.LaterImage r prev base T i n)
Manin.Replay.Test.collision (h g : Manin.Replay.Test.Bit) (hne : h ≠ g) :
  Manin.Replay.depth Manin.Replay.Test.rule.e Manin.Replay.Test.rule.slots ⟨1, 0⟩ 3 = 4 ∧
    Manin.Replay.insert Manin.Replay.Test.rule ⟨1, 0⟩ () h = (1, (), ()) ∧
      ((Manin.Replay.run Manin.Replay.Test.rule Manin.Replay.Test.tree () h fun x => 0) =
          Manin.Replay.run Manin.Replay.Test.rule Manin.Replay.Test.tree () g fun x => 0) ∧
        (Manin.Replay.run Manin.Replay.Test.rule Manin.Replay.Test.tree () h fun x => 1) ≠
          Manin.Replay.run Manin.Replay.Test.rule Manin.Replay.Test.tree () g fun x => 1
~~~
