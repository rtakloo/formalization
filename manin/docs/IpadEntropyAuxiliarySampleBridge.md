# §30 auxiliary sample and weight bridge (issue #38)


The sample and normalization sources are pinned to bootstrap
`f338f0191ee2b13516a2a85f7a1993d012f1138c`. The indexed tail and transport
are from iPad `7f1b7fa1458fdfc9fce1bf39ada8b30dec5ca8f5`.

## Coordinates and mass

Write L for the length of `entropyLeaves T n`. The sample takes a family
over `Fin L`. Its original tail and T copies therefore each have L slots.
The external tuple has type `Fin n → Fin T`, even when L differs from n.
The inverse reads the earlier datum, all tails in order, the current
integer, and the entire external tuple. No equality test on block values
enters this reindexing.

The stage contributes one factor 1/T inside `entropyAuxiliaryWeight`.
The remaining n factors give (1/T)^n outside it. The pointwise real identity
uses no finiteness of E or W and no sign assumption. It also makes sense
under Lean's total division when T = 0. A probability interpretation requires
T positive. Nonnegative early and raw weights suffice for nonnegativity.
The two observable sums use finite E and finite W d for each d, and take
arbitrary real observables pulled back by the indicated inverse maps.

For normalization assume the early weights sum to one and the block weights
sum to one at each enumerated slot. The latter follows from normalization at
each destination by applying that assumption to the slot's target. The
external tuple has T^n possibilities, so its total weight is one, including
the empty tuple when n = 0. This leaves exactly the sum in
`entropy_auxiliary_weight_sum`. Nonnegativity is separate from the total
mass calculation.

The collision test uses T = 1, n = 2 and values in Fin 3. Each tail has
one initial value 1 and two paths ending in 2. Under value plus one the
product is 18 per tail, hence 324 across the original and one copy.
These are test weights without probability normalization.

## Proposed bootstrap integration

Import `Manin.EntropyAuxiliarySampleBridge` after the sample, normalization
and law transport modules. Proposed register entries follow.

| §30 step | Declarations | Scope |
| --- | --- | --- |
| Repack the coordinates | entropySampleBridge, entropy_sample_coordinates, entropy_sample_inverse | Indexed tails and separate later integers |
| Transport real weights | entropy_sample_mass, entropy_sample_sum, entropy_nested_sample_sum | Pointwise and finite observable identities |
| Probability | entropy_sample_nonneg, entropy_sample_normalized | Sign and unit mass under the hypotheses above |
| Collision test | entropy_sample_collision | Equal values on distinct paths |

Arithmetic record replay, averaged excess increment, the grid bound and
Proposition 30.2 remain outside this bridge.

## Verification

Lean 4.19.0, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
In an isolated copy with the project manifest, the dependency build
`LEAN_NUM_THREADS=4 lake build +Mathlib:olean` succeeded. After comparing
the four imported sources byte for byte to their pins, the direct checks
below passed. Only the existing normalization module warned about an
unused hT at line 86. No full Manin build was run.

~~~bash
export LEAN_PATH=.
for name in EntropyAuxiliarySample EntropyAuxiliaryNormalization EntropyAuxiliaryFlattening EntropyAuxiliaryLawTransport EntropyAuxiliarySampleBridge
do
  lake env lean -o "Manin/$name.olean" "Manin/$name.lean"
done
{ echo 'import Manin.EntropyAuxiliarySampleBridge'
  sed -n 's/^#print axioms /#check Manin./p' Manin/EntropyAuxiliarySampleBridge.lean
} > Types38.lean
lake env lean Types38.lean
~~~

Two independent readers reviewed the proof steps and dependent types.
Both flagged the risk of expanding the source product sum in normalization.
The proof now expands the target after reindexing. The following output
records the nine axiom checks and exported types.

~~~text
'Manin.entropySampleBridge' does not depend on any axioms
'Manin.entropy_sample_coordinates' depends on axioms: [propext, Quot.sound]
'Manin.entropy_sample_inverse' depends on axioms: [Quot.sound]
'Manin.entropy_sample_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Manin.entropy_sample_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Manin.entropy_sample_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Manin.entropy_nested_sample_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Manin.entropy_sample_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'Manin.entropy_sample_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
Manin.entropySampleBridge (E : Type) (W : ℕ → Type) (T i n : ℕ) :
  Manin.EntropyLawSpace E (Manin.EntropyIndexedTail W T i n) T n ≃
    Manin.EntropyAuxiliarySample E (Manin.EntropySlot W T i n) T × (Fin n → Fin T)
Manin.entropy_sample_coordinates {E : Type} {W : ℕ → Type} {T i n : ℕ}
  (s : Manin.EntropyLawSpace E (Manin.EntropyIndexedTail W T i n) T n) :
  let y := (Manin.entropySampleBridge E W T i n) s;
  y.1.earlier = s.1 ∧
    y.1.tails 0 = s.2.1 0 ∧
      (∀ (a : Fin T), y.1.tails a.succ = s.2.1 a.succ) ∧ y.1.stage = s.2.2.1 ∧ ∀ (k : Fin n), y.2 k = s.2.2.2 k
Manin.entropy_sample_inverse {E : Type} {W : ℕ → Type} {T i n : ℕ}
  (y : Manin.EntropyAuxiliarySample E (Manin.EntropySlot W T i n) T × (Fin n → Fin T)) :
  (Manin.entropySampleBridge E W T i n).symm y = (y.1.earlier, y.1.tails, y.1.stage, y.2)
Manin.entropy_sample_mass {E : Type} {W : ℕ → Type} {T i n : ℕ} (early : E → ℝ) (w : (d : ℕ) → W d → ℝ)
  (s : Manin.EntropyLawSpace E (Manin.EntropyIndexedTail W T i n) T n) :
  Manin.entropyLawMass early (fun y => ∏ k, Manin.entropySlotMass T i n w k (y k)) (1 / ↑T) s =
    Manin.entropyAuxiliaryWeight early (Manin.entropySlotMass T i n w) ((Manin.entropySampleBridge E W T i n) s).1 *
      (1 / ↑T) ^ n
Manin.entropy_sample_nonneg {E : Type} {W : ℕ → Type} {T i n : ℕ} (early : E → ℝ) (w : (d : ℕ) → W d → ℝ)
  (he : ∀ (e : E), 0 ≤ early e) (hw : ∀ (d : ℕ) (x : W d), 0 ≤ w d x)
  (s : Manin.EntropyLawSpace E (Manin.EntropyIndexedTail W T i n) T n) :
  0 ≤ Manin.entropyLawMass early (fun y => ∏ k, Manin.entropySlotMass T i n w k (y k)) (1 / ↑T) s
Manin.entropy_sample_sum {E : Type} {W : ℕ → Type} {T i n : ℕ} (early : E → ℝ) (w : (d : ℕ) → W d → ℝ) [Fintype E]
  [(d : ℕ) → Fintype (W d)] (f : Manin.EntropyLawSpace E (Manin.EntropyIndexedTail W T i n) T n → ℝ) :
  ∑ s, Manin.entropyLawMass early (fun y => ∏ k, Manin.entropySlotMass T i n w k (y k)) (1 / ↑T) s * f s =
    ∑ y,
      Manin.entropyAuxiliaryWeight early (Manin.entropySlotMass T i n w) y.1 * (1 / ↑T) ^ n *
        f ((Manin.entropySampleBridge E W T i n).symm y)
Manin.entropy_nested_sample_sum {E : Type} {W : ℕ → Type} {T i n : ℕ} (early : E → ℝ) (w : (d : ℕ) → W d → ℝ)
  [Fintype E] [(d : ℕ) → Fintype (W d)] (f : Manin.EntropyLawSpace E (Manin.EntropyNested W T i n) T n → ℝ) :
  ∑ s, Manin.entropyLawMass early (Manin.entropyTreeMass w) (1 / ↑T) s * f s =
    ∑ y,
      Manin.entropyAuxiliaryWeight early (Manin.entropySlotMass T i n w) y.1 * (1 / ↑T) ^ n *
        f ((Manin.entropyLawEquiv E W T i n).symm ((Manin.entropySampleBridge E W T i n).symm y))
Manin.entropy_sample_normalized {E : Type} {W : ℕ → Type} {T i n : ℕ} (early : E → ℝ) (w : (d : ℕ) → W d → ℝ)
  [Fintype E] [(d : ℕ) → Fintype (W d)] (hT : 0 < T) (he : ∑ e, early e = 1)
  (hb : ∀ (k : Fin (Manin.entropyLeaves T n).length), ∑ x, Manin.entropySlotMass T i n w k x = 1) :
  ∑ s, Manin.entropyLawMass early (fun y => ∏ k, Manin.entropySlotMass T i n w k (y k)) (1 / ↑T) s = 1
Manin.entropy_sample_collision :
  let z := ((), fun x => Manin.entropyCollisionTree, 0, fun x => 0);
  let y :=
    (Manin.entropySampleBridge Unit (fun x => Fin 3) 1 0 2) ((Manin.entropyLawEquiv Unit (fun x => Fin 3) 1 0 2) z);
  Manin.entropyAuxiliaryWeight (fun x => 1) (Manin.entropySlotMass 1 0 2 fun x x => ↑↑x + 1) y.1 * (1 / 1) ^ 2 = 324
~~~
