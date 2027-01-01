import Manin.EntropyPositiveSupport

/-! A finite, purely set-theoretic bridge from fiber invariance to a
projection on attained labels. The invariance hypothesis needed for the
arithmetic replay in §30 is deliberately explicit. -/

namespace Manin

open scoped Classical

/-- The coarse labels actually observed in a sample. -/
abbrev EntropyAttainedLabel {S C : Type*} (P : S → C) := {c : C // c ∈ Set.range P}

noncomputable instance entropyAttainedLabelFintype {S C : Type*}
    [Fintype C] (P : S → C) : Fintype (EntropyAttainedLabel P) :=
  Fintype.ofFinite _

/-- Select a representative in each attained coarse fiber and read its fine
label. Fiber invariance makes this independent of the selection. -/
noncomputable def entropyAttainedProjection {S C F : Type*}
    (P : S → C) (after : S → F)
    (_h : ∀ s t, P s = P t → after s = after t) :
    EntropyAttainedLabel P → F :=
  fun c => after (Classical.choose c.property)

theorem entropy_attained_projection_eq {S C F : Type*}
    (P : S → C) (after : S → F)
    (h : ∀ s t, P s = P t → after s = after t)
    (c : EntropyAttainedLabel P) (s : S) (hs : P s = c.val) :
    entropyAttainedProjection P after h c = after s := by
  exact h (Classical.choose c.property) s
    ((Classical.choose_spec c.property).trans hs.symm)

/-- The selected projection factors the fine record through the attained
coarse label, with no value assigned to an unattained coarse label. -/
theorem entropy_attained_fiber_factorization {S C F : Type*}
    (P : S → C) (after : S → F)
    (h : ∀ s t, P s = P t → after s = after t) (s : S) :
    entropyAttainedProjection P after h ⟨P s, ⟨s, rfl⟩⟩ = after s :=
  entropy_attained_projection_eq P after h _ s rfl

/-- A coarse-fiber invariant fine record has no more finite excess than the
attained coarse record. This follows from the existing refinement theorem;
the projection is constructed above, not assumed as extra data. -/
theorem entropy_attained_fiber_excess_mono
    {S A C F : Type*} [Fintype S] [Fintype A] [Fintype C] [Fintype F]
    [DecidableEq A] [DecidableEq C] [DecidableEq F]
    (w : S → ℝ) (hw : ∀ s, 0 < w s)
    (P : S → C) (after : S → F) (X : S → A)
    (h : ∀ s t, P s = P t → after s = after t) (u : ℝ) :
    entropyExcess w after X u ≤
      entropyExcess w (fun s => (⟨P s, ⟨s, rfl⟩⟩ : EntropyAttainedLabel P)) X u := by
  let Q : S → EntropyAttainedLabel P := fun s => ⟨P s, ⟨s, rfl⟩⟩
  let pi : EntropyAttainedLabel P → F := entropyAttainedProjection P after h
  have hfac : pi ∘ Q = after := by
    funext s
    exact entropy_attained_fiber_factorization P after h s
  rw [← hfac]
  exact entropy_refinement_mono hw Q X pi u

/-- The same comparison when the original finite law permits zero weights.
Only the positive-support sample enters the attained image and invariance
hypothesis. -/
theorem entropy_attained_positive_support_excess_mono
    {Ω A C F : Type*} [Fintype Ω] [Fintype A] [Fintype C] [Fintype F]
    [DecidableEq A] [DecidableEq C] [DecidableEq F]
    (w : Ω → ℝ) (hw : ∀ s, 0 ≤ w s)
    (P : Ω → C) (after : Ω → F) (X : Ω → A)
    (h : ∀ s t, 0 < w s → 0 < w t → P s = P t → after s = after t)
    (u : ℝ) :
    entropyExcess w after X u ≤
      entropyExcess (fun s : EntropyPositiveSupport w => w s.val)
        (fun s => (⟨P s.val, ⟨s, rfl⟩⟩ :
          EntropyAttainedLabel (fun z : EntropyPositiveSupport w => P z.val)))
        (fun s => X s.val) u := by
  rw [← entropy_excess_positive_support hw after X u]
  exact entropy_attained_fiber_excess_mono
    (fun s : EntropyPositiveSupport w => w s.val) (fun s => s.property)
    (fun s => P s.val) (fun s => after s.val) (fun s => X s.val)
    (fun s t hp => h s.val t.val s.property t.property hp) u

end Manin
