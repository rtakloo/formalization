import Manin.EntropyAuxiliarySample

/-! A finite abstraction of the deterministic part of Proposition 30.2.
The list at stage `b` provides each later block and the reduction of the
current frame at that block's modulus. In an application `H` should be a
product of reachable local residue groups, not the full rational group
`G(F)`; `red w` should be its coordinate projection. The insertion output's
`H` component is the local-residue image of its frame increment. Its `M`
component may retain the
actual rational increment and test-prime residue. Coordinate reductions
therefore update multiplicatively in this model. Identifying the actual
manuscript insertion rule with this model remains open. -/

namespace Manin

variable {H W S M : Type*} [Group H]
  (Q : W → Type*) [∀ w, Monoid (Q w)]

/-- The later-block datum includes its block and the reduction of the
initial frame at its modulus. -/
abbrev EntropyRecordedBlock (Q : W → Type*) := (w : W) × Q w

/-- Recursive insertion, retaining the final state, accumulated local
residue increment, and emitted mark list. If the application needs every
intermediate state or rational increment, it must include them in `M`. -/
def entropyActualTrace (red : ∀ w, H →* Q w)
    (insert : ∀ w, S → Q w → H × S × M)
    (s : S) (base acc : H) : List W → S × H × List M
  | [] => (s, acc, [])
  | w :: ws =>
      let z := insert w s (red w (base * acc))
      let t := entropyActualTrace red insert z.2.1 base (acc * z.1) ws
      (t.1, t.2.1, z.2.2 :: t.2.2)

/-- The reconstruction using only the list's base reductions. -/
def entropyRecordedTrace (red : ∀ w, H →* Q w)
    (insert : ∀ w, S → Q w → H × S × M)
    (s : S) (acc : H) : List (EntropyRecordedBlock Q) → S × H × List M
  | [] => (s, acc, [])
  | ⟨w, r⟩ :: ws =>
      let z := insert w s (r * red w acc)
      let t := entropyRecordedTrace red insert z.2.1 (acc * z.1) ws
      (t.1, t.2.1, z.2.2 :: t.2.2)

def entropyRecordBase (red : ∀ w, H →* Q w)
    (base : H) : List W → List (EntropyRecordedBlock Q)
  | [] => []
  | w :: ws => ⟨w, red w base⟩ :: entropyRecordBase red base ws

/-- The recorded initial reductions determine the emitted marks, final
state, and accumulated local-residue increment without carrying the full
starting frame. -/
theorem entropy_recorded_trace_eq_actual
    (red : ∀ w, H →* Q w)
    (insert : ∀ w, S → Q w → H × S × M)
    (s : S) (base acc : H) (ws : List W) :
    entropyRecordedTrace (Q := Q) red insert s acc (entropyRecordBase (Q := Q) red base ws) =
      entropyActualTrace (Q := Q) red insert s base acc ws := by
  induction ws generalizing s acc with
  | nil => rfl
  | cons w ws ih =>
      simp only [entropyRecordBase, entropyRecordedTrace,
        entropyActualTrace]
      rw [map_mul]
      exact congrArg (fun t : S × H × List M =>
        (t.1, t.2.1, (insert w s (red w base * red w acc)).2.2 :: t.2.2))
        (ih (insert w s (red w base * red w acc)).2.1
          (acc * (insert w s (red w base * red w acc)).1))

/-- Two starting frames whose reductions agree at every listed modulus
produce the same emitted marks, final state, and accumulated local-residue
increment. They need not be equal as group elements. -/
theorem entropy_trace_determined_by_base_reductions
    (red : ∀ w, H →* Q w)
    (insert : ∀ w, S → Q w → H × S × M)
    (s : S) (base base' acc : H) (ws : List W)
    (h : ∀ w ∈ ws, red w base = red w base') :
    entropyActualTrace Q red insert s base acc ws =
      entropyActualTrace Q red insert s base' acc ws := by
  have hr : entropyRecordBase Q red base ws =
      entropyRecordBase Q red base' ws := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
        have htail : ∀ v ∈ ws, red v base = red v base' := by
          intro v hv
          exact h v (List.mem_cons_of_mem _ hv)
        simp only [entropyRecordBase, h w (List.mem_cons_self), ih htail]
  calc
    entropyActualTrace Q red insert s base acc ws =
        entropyRecordedTrace Q red insert s acc (entropyRecordBase Q red base ws) :=
      (entropy_recorded_trace_eq_actual Q red insert s base acc ws).symm
    _ = entropyRecordedTrace Q red insert s acc
          (entropyRecordBase Q red base' ws) := by rw [hr]
    _ = entropyActualTrace Q red insert s base' acc ws :=
      entropy_recorded_trace_eq_actual Q red insert s base' acc ws

/-- After exchanging the actual later tail with one auxiliary copy, the
recorded base reductions of that copy reconstruct the exchanged trace. -/
theorem entropy_auxiliary_copy_record_trace
    {n T : ℕ} {Earlier : Type*}
    (red : ∀ w, H →* Q w)
    (insert : ∀ w, S → Q w → H × S × M)
    (initial : Earlier → S) (base : Earlier → H)
    (sample : EntropyAuxiliarySample Earlier (fun _ : Fin n => W) T)
    (a : Fin T) :
    entropyRecordedTrace Q red insert (initial sample.earlier) 1
        (entropyRecordBase Q red (base sample.earlier)
          (List.ofFn (sample.tails (Fin.succ a)))) =
      entropyActualTrace Q red insert
        (initial (entropyAuxiliarySwap a sample).earlier)
        (base (entropyAuxiliarySwap a sample).earlier) 1
        (List.ofFn ((entropyAuxiliarySwap a sample).tails 0)) := by
  rw [entropy_auxiliary_swap_earlier, entropy_auxiliary_swap_original]
  exact entropy_recorded_trace_eq_actual Q red insert
    (initial sample.earlier) (base sample.earlier) 1
    (List.ofFn (sample.tails (Fin.succ a)))

#print axioms entropy_recorded_trace_eq_actual
#print axioms entropy_trace_determined_by_base_reductions
#print axioms entropy_auxiliary_copy_record_trace

end Manin
