import Manin.EntropyCanonicalStageViews

namespace Manin.Replay.Canonical
section
variable {W : ℕ → Type} {H S Dcell A : Type} [Group H] {T i n : ℕ}
    (g : Rule W H S (Dcell × A))

/-- Visible later record, without any test residues. -/
def Suffix (T : ℕ) : ℕ → ℕ → Type
  | _, 0 => Unit
  | b, k+1 => (S × Dcell × Fin T × (Fin T → Option (Decor g T (b+1) k))) ×
      Suffix T (b+1) k

/-- Read the direct continuation. Test residues are listed separately in stage order. -/
def finish : {b k : ℕ} → EntropyNested W T b k → S → H → (Fin k → Fin T) →
    Suffix g T b k × List A
  | _, _, .done, _, _, _ => ((), [])
  | b, _, .step w copies rest, s, h, u =>
    let z := insert g ⟨b+1,w⟩ s (g.red ⟨b+1,w⟩ h)
    let h' := h * z.1
    let tail := finish rest z.2.1 h' (fun k => u k.succ)
    (((z.2.1, z.2.2.1, u 0, fun j =>
      if j < u 0 then some (decorate g h' (copies j)) else none),
      tail.1), z.2.2.2 :: tail.2)

theorem run_eq_iff_finish (x y : EntropyNested W T i n) (s t : S) (h k : H)
    (u v : Fin n → Fin T) :
    run g x s h u = run g y t k v ↔ finish g x s h u = finish g y t k v := by
  induction x generalizing s t h k with
  | done => cases y; simp [run, finish]
  | @step b n w copies rest _ ih =>
    cases y with
    | step w' copies' rest' =>
      simp only [run, finish, History, Suffix, entropyActualTrace, mul_one, one_mul, Prod.mk.injEq,
        List.cons.injEq, ih, Prod.ext_iff, and_true]
      tauto

end
end Manin.Replay.Canonical
namespace Manin.Replay.Canonical
open scoped Classical
noncomputable section
section Transport
variable {Ω Ξ I J A : Type} [Fintype Ω] [Fintype Ξ] [DecidableEq I]
  [DecidableEq J] [DecidableEq A]

/-- Mass-preserving transport on equal fibers. The two sums agree separately,
including on zero-weight fibers. -/
theorem relative_transport (f : Ω ≃ Ξ) (μ : Ω → ℝ) (ν : Ξ → ℝ)
    (hm : ∀ x, μ x = ν (f x)) (F : Ω → I) (G : Ξ → J) (X : Ω → A) (Y : Ξ → A)
    (hf : ∀ x y, F x = F y ↔ G (f x) = G (f y)) (hx : ∀ x, X x = Y (f x)) (x : Ω) :
    entropyRelative μ F X (F x) (X x) = entropyRelative ν G Y (G (f x)) (Y (f x)) := by
  simp only [entropyRelative, Finset.sum_filter]
  apply congrArg₂ (· / ·)
  · apply Fintype.sum_equiv f
    intro y
    simp only [hf, hx, hm]
  · apply Fintype.sum_equiv f
    intro y
    simp only [hf, hm]

end Transport
section Labels
variable {Ω S H M A I J : Type} [Group H] {W : ℕ → Type} {T : ℕ}
    {w : ∀ d, W d → ℝ} {μ : Ω → ℝ}
    (g : Rule W H S M) (v : View w T μ A H S M)

def coarseLabel (x : Ω) :=
  gainCoarse (P g v.prev v.base) (named v.coords x)

def fineLabel (x : Ω) :=
  gainTag (gainFine (P g v.prev v.base) (D g v.prev v.base)) (named v.coords x)

attribute [local instance] View.fe

variable [Fintype Ω] [∀ d, Fintype (W d)] [DecidableEq A]

theorem transfer_bad (l : Laws w T) (F : Ω → I) (G : Ω → J) (X : Ω → A)
    (hF : ∀ x y, F x = F y ↔ coarseLabel g v x = coarseLabel g v y)
    (hG : ∀ x y, G x = G y ↔ fineLabel g v x = fineLabel g v y)
    (hX : ∀ x, X x = v.obs (v.coords x).1) (t : ℝ) (x : Ω) :
    (stage g v l.nn l.one).bad t x ↔
      Real.exp t * entropyRelative μ F X (F x) (X x) < entropyRelative μ G X (G x) (X x) := by
  have he := relative_transport (named v.coords) μ _ v.cut.weight F
    (gainCoarse (P g v.prev v.base)) X (fun z => v.obs z.1.earlier) hF hX x
  have hg := relative_transport (named v.coords) μ _ v.cut.weight G
    (gainTag (gainFine (P g v.prev v.base) (D g v.prev v.base))) X
    (fun z => v.obs z.1.earlier) hG hX x
  rw [he, hg]
  unfold GainStage.bad gainBad
  congr!
end Labels
end
end Manin.Replay.Canonical

namespace Manin.Replay.Canonical
noncomputable section
open scoped Classical

variable {W : ℕ → Type} {H S Cell A E Ω : Type} [Group H] {T B i n : ℕ}
  {w : ∀ i, W i → ℝ} {μ : Ω → ℝ}
  (g : Rule W H S (Cell × A))

abbrev Step (W : ℕ → Type) (S H Cell A : Type) :=
  Sigma W → S → H → H × S × Cell × A

abbrev Page (T : ℕ) :=
  Σ i n : ℕ, S × Cell × Fin T × (Fin T → Option (Decor g T i n))

abbrev Log (T : ℕ) := List (Page g T) × Cell

def selected (h : H) (c : Fin T → EntropyNested W T i n) (a : Fin T) :=
  fun j => if j < a then some (decorate g h (c j)) else none

/-- The previous pages are stored newest first. The current cell is
pending until its integer and visible lists are supplied. -/
def reader (T : ℕ) (ins : Step W S H Cell A) : Reader W T (Log g T) S H A where
  act s h b :=
    let z := ins b s h
    (z.2.1, h * z.1, z.2.2.2)
  mark old s h b := (old.1, (ins b s h).2.2.1)
  save i n old s h c a :=
    (⟨i,n,s,old.2,a,selected g h c a⟩ :: old.1, old.2)

def initial (T : ℕ) (s : S) : Seed Unit (Log g T) S H where
  e _ := 1
  pos _ := zero_le_one
  norm := by simp
  init _ := (([],(g.mark 0 s 1).1),s,1)

variable [∀ d, Fintype (W d)] (l : Laws w T) (ins : Step W S H Cell A) (s : S)

def actual (l : Laws w T) (ins : Step W S H Cell A) (s : S) (b : Fin B) :=
  family (Cell × A) l (reader g T ins) (initial g T s) b

section Labels
variable (v : View w T μ A H S (Cell × A))

def record (x : Ω) :=
  let z := v.coords x
  (v.prev z.1, z.2.2.1, selected g (v.base z.1) (fun j => z.2.1 j.succ) z.2.2.1)

def replayStep (b : Sigma W) (s : S) (h : H) := insert g b s (g.red b h)

def closeRecord (ins : Step W S H Cell A) :
    {i n : ℕ} → EntropyNested W T i n → S → H → (Fin n → Fin T) →
      Suffix g T i n × List A
  | _, _, .done, _, _, _ => ((), [])
  | i, _, .step v c tail, s, h, u =>
    let z := ins ⟨i+1,v⟩ s h
    let h' := h * z.1
    let rest := closeRecord ins tail z.2.1 h' (Fin.tail u)
    (((z.2.1,z.2.2.1,u 0,selected g h' c (u 0)),rest.1), z.2.2.2 :: rest.2)

def plus (ins : Step W S H Cell A) (x : Ω) :=
  let z := v.coords x
  let f := closeRecord g ins (z.2.1 0) (v.prev z.1).2 (v.base z.1) z.2.2.2
  ((record g v x,f.1),f.2)

/-- Agreement is required only along the direct future of this point. -/
def Correct (ins : Step W S H Cell A) :
    {i n : ℕ} → EntropyNested W T i n → S → H → Prop
  | _, _, .done, _, _ => True
  | i, _, .step v _ tail, s, h =>
    let b : Sigma W := ⟨i+1,v⟩
    let z := ins b s h
    z = replayStep g b s h ∧ Correct ins tail z.2.1 (h * z.1)

def Applicable (ins : Step W S H Cell A) (x : Ω) :=
  let z := v.coords x
  Correct g ins (z.2.1 0) (v.prev z.1).2 (v.base z.1)

omit [∀ d, Fintype (W d)] in
theorem close_eq (x : EntropyNested W T i n) (s : S) (h : H) (u : Fin n → Fin T)
    (hc : Correct g ins x s h) :
    closeRecord g ins x s h u = finish g x s h u := by
  induction x generalizing s h with
  | done => rfl
  | step v c tail _ ih =>
    simp only [Correct] at hc
    rw [closeRecord, finish]
    simp only [ih _ _ (Fin.tail u) hc.2]
    rw [hc.1]
    rfl

omit [∀ d, Fintype (W d)] in
theorem coarse_fibers (x y : Ω) :
    record g v x = record g v y ↔ coarseLabel g v x = coarseLabel g v y := by
  simp only [record, coarseLabel, gainCoarse, gainPoint, named, Equiv.trans_apply,
    entropySampleBridge, EntropyAuxiliarySample.mk.injEq, Equiv.coe_fn_mk,
    entropyLawEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.piCongrRight_apply, Pi.map,
    Prod.mk.injEq, Subtype.ext_iff, P, prefixRecord, min_eq_left (Fin.isLt _).le,
    Equiv.symm_apply_apply, selected, Fin.lt_def]
  unfold selected
  simp only [Fin.lt_def]
  tauto

omit [∀ d, Fintype (W d)] in
theorem fine_fibers (hc : ∀ x, Applicable g v ins x) (x y : Ω) :
    plus g v ins x = plus g v ins y ↔ fineLabel g v x = fineLabel g v y := by
  let extra := fun x : Ω => D g v.prev v.base (v.coords x).2.2.1
    (gainPoint (named v.coords x))
  change _ ↔ (_,_,extra x) = (_,_,extra y)
  rw [show ((named v.coords x).1.stage, P g v.prev v.base (named v.coords x).1.stage.val
        (gainPoint (named v.coords x)).1, extra x) =
      ((named v.coords y).1.stage, P g v.prev v.base (named v.coords y).1.stage.val
        (gainPoint (named v.coords y)).1, extra y) ↔
        coarseLabel g v x = coarseLabel g v y ∧ extra x = extra y by
        simp only [coarseLabel, gainCoarse, Prod.mk.injEq, and_assoc]]
  rw [← coarse_fibers]
  simp only [plus, close_eq g ins _ _ _ _ (hc x), close_eq g ins _ _ _ _ (hc y),
    extra, Subtype.ext_iff, D, later, gainPoint, named, Equiv.trans_apply, entropySampleBridge,
    Equiv.coe_fn_mk, entropyLawEquiv, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    Equiv.piCongrRight_apply, Pi.map, Equiv.symm_apply_apply, run_eq_iff_finish, Prod.mk.injEq]
  rw [and_assoc]
  exact and_congr_right fun _ => Prod.ext_iff.symm

end Labels

variable [Fintype A] [DecidableEq A]

def residue (ins : Step W S H Cell A) (s : S) (b : Fin B) (x : Pool Unit W T 0 B) :=
  direct (reader g T ins) s 1 (x.2.1 0) b

def event (l : Laws w T) (ins : Step W S H Cell A) (s : S) (b : Fin B) (t : ℝ)
    (x : Pool Unit W T 0 B) :=
  let v := actual g l ins s b
  let X := residue g ins s b
  let m := poolMass w (initial g T s).e
  Real.exp t * entropyRelative m (record g v) X (record g v x) (X x) <
    entropyRelative m (plus g v ins) X (plus g v ins x) (X x)

omit [Fintype A] in
theorem event_iff (b : Fin B) (hc : ∀ x, Applicable g (actual g l ins s b) ins x)
    (t : ℝ) (x : Pool Unit W T 0 B) :
    (stage g (actual g l ins s b) l.nn l.one).bad t x ↔ event g l ins s b t x := by
  unfold event
  convert transfer_bad g (actual g l ins s b) l _ _ (residue g ins s b)
    (coarse_fibers g _) (fine_fibers g ins _ hc)
    (fun y => (family_obs (M := Cell × A) l (reader g T ins) (initial g T s) b y).symm) t x using 1
  simp only [entropyRelative]
  congr!

theorem record_union (hc : ∀ (b : Fin B) x, Applicable g (actual g l ins s b) ins x)
    {L Q : ℝ} (hcard : Real.log (2 * (Fintype.card A : ℝ)) ≤ L * Real.log (2 * Q))
    {t : ℝ} (ht : 0 < t) :
    (∑ x : Pool Unit W T 0 B, if ∃ b : Fin B, event g l ins s b t x then
        poolMass w (initial g T s).e x else 0) ≤
      (B : ℝ) * 192 * L * Real.log (2 * Q) / (T * t * min t 1) := by
  have h := replay_union g l.nn l.one l.positive (pool_nn l (initial g T s))
    (fun b : Fin B => actual g l ins s b) hcard ht
  simpa only [Fintype.card_fin, event_iff g l ins s _ (hc _)] using h


section ArithmeticInput
open Arithmetic
variable {F : Type} [Group F] (d : Data W F S Cell A)
    (step : Step W S (Live d) Cell A)

/-- Geometric premises along the actual continuation. There is no equality
of records, replay implication or probability estimate among these inputs. -/
def Frames :
    {i n : ℕ} → EntropyNested W T i n → S → Live d → Prop
  | _, _, .done, _, _ => True
  | i, _, .step v _ tail, s, h =>
    let b : Sigma W := ⟨i+1,v⟩
    let z := step b s h
    let f := target d b s h.1
    (if Good d b then
      Reach d b h ∧ (∀ a c, Fits d f a → Fits d f c → a.2 = c.2) ∧
        ∃ a, Best d f a ∧ z = (pad d a.1,a.2,d.cell a.1,d.test a.1)
    else z = (1,s,d.cell 1,d.test 1)) ∧
    Frames tail z.2.1 (h * z.1)

omit [∀ d, Fintype (W d)] [Fintype A] [DecidableEq A] in
theorem frames_correct (hk : KernelFix d) (hr : Function.Injective d.rank)
    (x : EntropyNested W T i n) (s : S) (h : Live d) (hf : Frames d step x s h) :
    Correct (rule d) step x s h := by
  induction x generalizing s h with
  | done => trivial
  | @step i n v c tail _ ih =>
    simp only [Frames] at hf
    rw [Correct]
    refine ⟨?_, ih _ _ hf.2⟩
    have h0 := hf.1
    by_cases hb : Good d ⟨i+1,v⟩
    · rw [if_pos hb] at h0
      obtain ⟨hx,hs,a,ha,hz⟩ := h0
      exact hz.trans (step_correct d hk hr _ hb s h hx hs a ha).1.symm
    · rw [if_neg hb] at h0
      exact h0.trans (Arithmetic.collision d _ hb s h).symm

theorem frame_union (hk : KernelFix d) (hr : Function.Injective d.rank)
    (hf : ∀ (b : Fin B) (x : Pool Unit W T 0 B),
      let v := actual (rule d) l step s b
      let z := v.coords x
      Frames d step (z.2.1 0) (v.prev z.1).2 (v.base z.1))
    {L Q : ℝ} (hcard : Real.log (2 * (Fintype.card A : ℝ)) ≤ L * Real.log (2 * Q))
    {t : ℝ} (ht : 0 < t) :
    (∑ x : Pool Unit W T 0 B, if ∃ b : Fin B, event (rule d) l step s b t x then
        poolMass w (initial (rule d) T s).e x else 0) ≤
      (B : ℝ) * 192 * L * Real.log (2 * Q) / (T * t * min t 1) :=
  record_union (rule d) l step s
    (fun b x => frames_correct d step hk hr _ _ _ (hf b x)) hcard ht

omit [Fintype A] [DecidableEq A] in
theorem future_frames {Ξ : Type} {ν : Ξ → ℝ}
    (c : Cursor w T ν (Log (rule d) T) S (Live d) i n) (x : Ξ) (b : Fin n)
    (hf : Frames d step ((c.coords x).2.1 0) (c.before (c.coords x).1).2.1
      (c.before (c.coords x).1).2.2) :
    let p := seek l (reader (rule d) T step) c b
    let z := p.coords x
    Frames d step (z.2.1 0) (p.data z.1).1.2 (p.data z.1).2.1 := by
  induction n generalizing i with
  | zero => exact Fin.elim0 b
  | succ n ih =>
    cases b using Fin.cases with
    | zero =>
      rw [seek, Fin.cases_zero]
      generalize hz : (c.coords x).2.1 0 = z at hf
      cases z
      simp only [Frames] at hf
      simpa [visit, moveStage, splitStage, archive, hz, reader] using hf.2
    | succ j =>
      rw [seek, Fin.cases_succ]
      apply ih
      generalize hz : (c.coords x).2.1 0 = z at hf
      cases z
      simp only [Frames] at hf
      simpa [advance, moveStage, splitStage, archive, hz, reader] using hf.2

theorem full_frame_union (hk : KernelFix d) (hr : Function.Injective d.rank)
    (hf : ∀ z : EntropyNested W T 0 B, Frames d step z s 1)
    {L Q : ℝ} (hcard : Real.log (2 * (Fintype.card A : ℝ)) ≤ L * Real.log (2 * Q))
    {t : ℝ} (ht : 0 < t) :
    (∑ x : Pool Unit W T 0 B, if ∃ b : Fin B, event (rule d) l step s b t x then
        poolMass w (initial (rule d) T s).e x else 0) ≤
      (B : ℝ) * 192 * L * Real.log (2 * Q) / (T * t * min t 1) :=
  frame_union l s d step hk hr (fun b x =>
    future_frames l d step (start (initial (rule d) T s)) x b (hf (x.2.1 0))) hcard ht

#print axioms future_frames
#print axioms full_frame_union
end ArithmeticInput

#print axioms frames_correct
#print axioms frame_union
#print axioms run_eq_iff_finish
#print axioms relative_transport
#print axioms transfer_bad
#print axioms close_eq
#print axioms coarse_fibers
#print axioms fine_fibers
#print axioms event_iff
#print axioms record_union
end
end Manin.Replay.Canonical
