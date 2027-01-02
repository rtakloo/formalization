import Manin.EntropyActualRecordComparison

/-! §30. Future auxiliary leaves require accurate localization even when
their raw block would cause a collision if inserted. -/
namespace Manin.Replay.Canonical
noncomputable section
open Arithmetic
open scoped Classical
attribute [local instance] Data.groupL Data.action Data.groupR

variable {W : ℕ → Type} {F S Cell A : Type} [Group F] {T i n B : ℕ}
    (d : Data W F S Cell A) (step : Step W S (Live d) Cell A)

/-- Coordinates required after stage i with n stages still to come.
Quantify over alternative raw blocks as well as those on the direct path. -/
def Remaining (i n : ℕ) (x : Live d) : Prop :=
  ∀ b : Sigma W, i < b.1 → b.1 ≤ i+n → ∀ p ∈ d.slots b, Accurate d x p

/-- A good direct insertion is away from all later ranges. Only at these
later places do we need the common representative and stabilizer condition. -/
def Separated (B : ℕ) : Prop :=
  ∀ b : Sigma W, 0 < b.1 → Good d b → ∀ c : Sigma W,
    b.1 < c.1 → c.1 ≤ B → ∀ p ∈ d.slots c, p ∉ d.slots b ∧ Outside d p

theorem remaining_one (B : ℕ) : Remaining d 0 B 1 := by
  intro b _ _ p _
  unfold Accurate
  simp

theorem remaining_good (sep : Separated d B) (endpt : i+(n+1) ≤ B)
    (v : W (i+1)) (hv : Good d ⟨i+1,v⟩) (s : S) (x : Live d)
    (hx : Remaining d i (n+1) x) (a : F × S)
    (ha : Fits d (target d ⟨i+1,v⟩ s x.1) a) :
    Remaining d (i+1) n (x * pad d a.1) := by
  intro c hlo hhi p hp
  obtain ⟨hd,ho⟩ := sep ⟨i+1,v⟩ (Nat.succ_pos _) hv c hlo (by omega) p hp
  exact live_mul d x a.1 p (hx c (by omega) (by omega) p hp)
    (later_integral d _ s x.1 a ha p hd ho)

theorem remaining_collision (x : Live d) (hx : Remaining d i (n+1) x) :
    Remaining d (i+1) n (x * 1) := by
  rw [mul_one]
  intro c hlo hhi p hp
  exact hx c (by omega) (by omega) p hp

/-- This local premise only uses a fitted increment. A minimum, state
uniqueness, and kernel stabilization are unnecessary for this invariant. -/
def FitsStep (b : Sigma W) (s : S) (x : Live d) : Prop :=
  if Good d b then
    ∃ a, Fits d (target d b s x.1) a ∧ (step b s x).1 = pad d a.1
  else (step b s x).1 = 1

theorem remaining_step (sep : Separated d B) (endpt : i+(n+1) ≤ B)
    (v : W (i+1)) (s : S) (x : Live d) (hx : Remaining d i (n+1) x)
    (hf : FitsStep d step ⟨i+1,v⟩ s x) :
    Remaining d (i+1) n (x * (step ⟨i+1,v⟩ s x).1) := by
  unfold FitsStep at hf
  split at hf
  · rename_i hv
    obtain ⟨a,ha,he⟩ := hf
    rw [he]
    exact remaining_good d sep endpt v hv s x hx a ha
  · rw [hf]
    exact remaining_collision d x hx

theorem fits_from_frames (v : W (i+1)) (c : Fin T → EntropyNested W T (i+1) n)
    (tail : EntropyNested W T (i+1) n) (s : S) (x : Live d)
    (hf : Frames d step (.step v c tail) s x) :
    FitsStep d step ⟨i+1,v⟩ s x := by
  simp only [Frames] at hf
  have h := hf.1
  unfold FitsStep
  split
  · rename_i hv
    rw [if_pos hv] at h
    obtain ⟨_,_,a,ha,he⟩ := h
    exact ⟨a,ha.1,congrArg Prod.fst he⟩
  · rename_i hv
    rw [if_neg hv] at h
    exact congrArg Prod.fst h

/-- The true rational component localized at the leaf's place. -/
def localized (x : Live d) (hx : Remaining d i n x) (z : EntropyNested W T i n)
    (j : EntropyLeaf T n) (p : Place d (raw z j)) : d.K p.val :=
  ⟨d.loc p.val x.1, by
    have h := hx (raw z j) (entropy_target_bounds j).1 (entropy_target_bounds j).2 p.val p.property
    unfold Accurate at h
    rw [← h]
    exact (x.2 p.val).property⟩

/-- The place subtype indexes distinct primes, but the exponent counts
all occurrences in this raw block, irrespective of collision status. -/
theorem full_depth (x : Live d) (hx : Remaining d i n x) (z : EntropyNested W T i n)
    (j : EntropyLeaf T n) (p : Place d (raw z j)) :
    (decorate (rule d) x z).2 j p =
      d.reduce p.val (d.e * (d.slots (raw z j)).count p.val) (localized d x hx z j p) := by
  rw [passive]
  apply congrArg (d.reduce p.val (d.e * (d.slots (raw z j)).count p.val))
  exact Subtype.ext (hx (raw z j) (entropy_target_bounds j).1 (entropy_target_bounds j).2
    p.val p.property)

def rationalDecor (x : Live d) (hx : Remaining d i n x)
    (z : EntropyNested W T i n) : Decor (rule d) T i n :=
  ⟨z, fun j p => d.reduce p.val (d.e * (d.slots (raw z j)).count p.val)
    (localized d x hx z j p)⟩

theorem decor_eq_rational (x : Live d) (hx : Remaining d i n x)
    (z : EntropyNested W T i n) :
    decorate (rule d) x z = rationalDecor d x hx z := by
  unfold decorate rationalDecor
  congr 1
  funext j p
  exact full_depth d x hx z j p

theorem selected_eq_rational (x : Live d) (hx : Remaining d i n x)
    (c : Fin T → EntropyNested W T i n) (a : Fin T) :
    selected (rule d) x c a =
      fun k => if k < a then some (rationalDecor d x hx (c k)) else none := by
  funext k
  simp only [selected, decor_eq_rational d x hx]

/-- Only direct blocks update the frame. -/
def FittedPath :
    {i n : ℕ} → EntropyNested W T i n → S → Live d → Prop
  | _, _, .done, _, _ => True
  | i, _, .step v _ tail, s, x =>
    let b : Sigma W := ⟨i+1,v⟩
    let z := step b s x
    FitsStep d step b s x ∧ FittedPath tail z.2.1 (x * z.1)

theorem fitted_of_frames (z : EntropyNested W T i n) (s : S) (x : Live d)
    (hf : Frames d step z s x) : FittedPath d step z s x := by
  induction z generalizing s x with
  | done => trivial
  | step v c tail _ ih =>
    have hh := fits_from_frames d step v c tail s x hf
    simp only [Frames] at hf
    exact ⟨hh, ih _ _ hf.2⟩

variable {w : ∀ i, W i → ℝ} [∀ i, Fintype (W i)] (l : Laws w T)

theorem remaining_seek {Ξ : Type} {ν : Ξ → ℝ}
    (sep : Separated d B) (endpt : i+n ≤ B)
    (c : Cursor w T ν (Log (rule d) T) S (Live d) i n) (x : Ξ) (b : Fin n)
    (hx : Remaining d i n (c.before (c.coords x).1).2.2)
    (hf : FittedPath d step ((c.coords x).2.1 0) (c.before (c.coords x).1).2.1
      (c.before (c.coords x).1).2.2) :
    let p := seek l (reader (rule d) T step) c b
    Remaining d p.i p.n (p.data (p.coords x).1).2.1 := by
  induction n generalizing i with
  | zero => exact Fin.elim0 b
  | succ n ih =>
    generalize hz : (c.coords x).2.1 0 = z at hf
    cases z with
    | step v copies tail =>
      simp only [FittedPath] at hf
      have hh := remaining_step d step sep endpt v _ _ hx hf.1
      cases b using Fin.cases with
      | zero =>
        rw [seek, Fin.cases_zero]
        simpa [visit, moveStage, splitStage, archive, hz, reader] using hh
      | succ j =>
        rw [seek, Fin.cases_succ]
        apply ih
        · omega
        · simpa [advance, moveStage, splitStage, archive, hz, reader] using hh
        · simpa [advance, moveStage, splitStage, archive, hz, reader] using hf.2

theorem remaining_actual (sep : Separated d B) (s : S) (x : Pool Unit W T 0 B)
    (hf : FittedPath d step (x.2.1 0) s 1) (b : Fin B) :
    let v := actual (rule d) l step s b
    Remaining d v.i v.n (v.base (v.coords x).1) :=
  remaining_seek d step l sep (by omega : 0+B ≤ B)
    (start (initial (rule d) T s)) x b (remaining_one d B) hf

/-- Exactly the current page's visible coordinate in #57. At every cut
this is the coordinate later prepended by the reader's save operation. -/
theorem record_full_depth (sep : Separated d B) (s : S) (x : Pool Unit W T 0 B)
    (hf : Frames d step (x.2.1 0) s 1) (b : Fin B) :
    let v := actual (rule d) l step s b
    let z := v.coords x
    let hh := remaining_actual d step l sep s x (fitted_of_frames d step _ _ _ hf) b
    (record (rule d) v x).2.2 = fun k : Fin T => if k < z.2.2.1 then
      some (rationalDecor d (v.base z.1) hh (z.2.1 k.succ)) else none := by
  exact selected_eq_rational d _ (remaining_actual d step l sep s x
    (fitted_of_frames d step _ _ _ hf) b)
    (fun k => ((actual (rule d) l step s b).coords x).2.1 k.succ) _

#print axioms remaining_one
#print axioms remaining_good
#print axioms remaining_collision
#print axioms remaining_step
#print axioms fits_from_frames
#print axioms full_depth
#print axioms decor_eq_rational
#print axioms selected_eq_rational
#print axioms fitted_of_frames
#print axioms remaining_seek
#print axioms remaining_actual
#print axioms record_full_depth

end
end Manin.Replay.Canonical
