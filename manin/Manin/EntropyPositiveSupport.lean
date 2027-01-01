import Manin.EntropyRefinement
import Manin.EntropyAuxiliarySample

namespace Manin

open Finset Real
open scoped Classical

abbrev EntropyPositiveSupport {Ω : Type*} (w : Ω → ℝ) := {ω : Ω // 0 < w ω}

variable {Ω A I J : Type*} [Fintype Ω] [Fintype A] [Fintype I] [Fintype J]
  [DecidableEq A] [DecidableEq I] [DecidableEq J]

/-- Removing zero-weight sample points preserves total mass. -/
theorem entropy_positive_support_sum {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) :
    (∑ s : EntropyPositiveSupport w, w s.val) = ∑ ω, w ω := by
  have hz : (∑ s : {ω : Ω // ¬ 0 < w ω}, w s.val) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    exact le_antisymm (le_of_not_gt s.property) (hw s.val)
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun ω : Ω => 0 < w ω) w
  linarith

private theorem entropy_support_sum_zero {w g : Ω → ℝ}
    (hg : ∀ ω, ¬ 0 < w ω → g ω = 0) :
    (∑ s : EntropyPositiveSupport w, g s.val) = ∑ ω, g ω := by
  have hz : (∑ s : {ω : Ω // ¬ 0 < w ω}, g s.val) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    exact hg s.val s.property
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun ω : Ω => 0 < w ω) g
  linarith

private theorem entropy_support_fiber_sum {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {K : Type*} (F : Ω → K) (i : K) (g : Ω → ℝ)
    (hg : ∀ ω, g ω = 0 ∨ g ω = w ω) :
    (∑ s ∈ univ.filter (fun s : EntropyPositiveSupport w => F s.val = i), g s.val) =
      ∑ ω ∈ univ.filter (fun ω : Ω => F ω = i), g ω := by
  classical
  simp only [Finset.sum_filter]
  apply entropy_support_sum_zero (w := w)
    (g := fun ω => if F ω = i then g ω else 0)
  intro ω hω
  have hz : w ω = 0 := le_antisymm (le_of_not_gt hω) (hw ω)
  rcases hg ω with h | h <;> simp [h, hz]

omit [Fintype A] [Fintype I] in
/-- Frequencies in an occupied positive-weight fiber are unchanged when
zero-weight samples are removed. -/
theorem entropy_relative_positive_support {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (F : Ω → I) (X : Ω → A) (z : EntropyPositiveSupport w) (x : A) :
    entropyRelative (fun z : EntropyPositiveSupport w => w z.val)
      (fun z => F z.val) (fun z => X z.val) (F z.val) x =
    entropyRelative w F X (F z.val) x := by
  unfold entropyRelative
  congr 1
  · convert entropy_support_fiber_sum hw F (F z.val)
      (fun ω => if X ω = x then w ω else 0)
      (fun ω => by
        by_cases h : X ω = x
        · exact Or.inr (by simp [h])
        · exact Or.inl (by simp [h])) using 1 <;>
      (apply Finset.sum_congr <;> first | (ext a; simp) | (intro a ha; rfl))
  · convert entropy_support_fiber_sum hw F (F z.val) w
      (fun ω => Or.inr rfl) using 1 <;>
      (apply Finset.sum_congr <;> first | (ext a; simp) | (intro a ha; rfl))

/-- The excess functional is unchanged by deleting zero-weight samples. -/
theorem entropy_excess_positive_support {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (F : Ω → I) (X : Ω → A) (u : ℝ) :
    entropyExcess (fun z : EntropyPositiveSupport w => w z.val)
      (fun z => F z.val) (fun z => X z.val) u =
    entropyExcess w F X u := by
  unfold entropyExcess
  simp_rw [entropy_relative_positive_support hw F X]
  apply entropy_support_sum_zero (w := w)
    (g := fun ω => ∑ x, w ω * max (entropyRelative w F X (F ω) x - u) 0)
  intro ω hω
  have hz : w ω = 0 := le_antisymm (le_of_not_gt hω) (hw ω)
  simp [hz]

/-- The strict likelihood-ratio event has the same weighted mass on the
positive support as on the original nonnegative-weight sample. -/
theorem entropy_event_positive_support {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (F : Ω → I) (X : Ω → A) (pi : I → J) (t : ℝ) :
    (∑ z : EntropyPositiveSupport w,
      if exp t * entropyRelative (fun s : EntropyPositiveSupport w => w s.val)
          (fun s => (pi ∘ F) s.val) (fun s => X s.val) ((pi ∘ F) z.val) (X z.val) <
        entropyRelative (fun s : EntropyPositiveSupport w => w s.val)
          (fun s => F s.val) (fun s => X s.val) (F z.val) (X z.val)
      then w z.val else 0) =
    ∑ ω, if exp t * entropyRelative w (pi ∘ F) X (pi (F ω)) (X ω) <
        entropyRelative w F X (F ω) (X ω) then w ω else 0 := by
  simp_rw [entropy_relative_positive_support hw (pi ∘ F) X,
    entropy_relative_positive_support hw F X]
  apply entropy_support_sum_zero (w := w)
    (g := fun ω => if exp t * entropyRelative w (pi ∘ F) X (pi (F ω)) (X ω) <
      entropyRelative w F X (F ω) (X ω) then w ω else 0)
  intro ω hω
  have hz : w ω = 0 := le_antisymm (le_of_not_gt hω) (hw ω)
  simp [hz]

theorem entropy_positive_support_mass_one {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) :
    (∑ s : EntropyPositiveSupport w, w s.val) = 1 := by
  rw [entropy_positive_support_sum hw, hw1]

/-- A weight-preserving equivalence restricts to the positive-weight support. -/
noncomputable def entropy_positive_support_equiv {w : Ω → ℝ} (e : Ω ≃ Ω)
    (he : ∀ ω, w (e ω) = w ω) :
    EntropyPositiveSupport w ≃ EntropyPositiveSupport w where
  toFun s := ⟨e s.val, by rw [he]; exact s.property⟩
  invFun s := ⟨e.symm s.val, by
    have h := he (e.symm s.val)
    simp only [e.apply_symm_apply] at h
    rw [← h]
    exact s.property⟩
  left_inv := by intro s; apply Subtype.ext; simp
  right_inv := by intro s; apply Subtype.ext; simp

omit [Fintype Ω] in
theorem entropy_positive_support_equiv_weight {w : Ω → ℝ} (e : Ω ≃ Ω)
    (he : ∀ ω, w (e ω) = w ω) (s : EntropyPositiveSupport w) :
    w ((entropy_positive_support_equiv e he s).val) = w s.val := he _

/-- Lemma 30.1 applies to the finite sample with zero-weight points removed.
The record maps are restricted to that support. -/
theorem entropy_refinement_positive_support {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (F : Ω → I) (X : Ω → A) (pi : I → J) {t : ℝ} (ht : 0 < t) :
    let S := EntropyPositiveSupport w
    let ws : S → ℝ := fun s => w s.val
    let Fs : S → I := fun s => F s.val
    let Xs : S → A := fun s => X s.val
    t * (∑ s : S, if exp t * entropyRelative ws (pi ∘ Fs) Xs (pi (Fs s)) (Xs s) <
        entropyRelative ws Fs Xs (Fs s) (Xs s) then ws s else 0) ≤
      4 * ∑' k, (entropyExcess ws Fs Xs (entropyGrid t k) -
        entropyExcess ws (pi ∘ Fs) Xs (entropyGrid t k)) := by
  dsimp
  exact entropy_refinement (fun s : EntropyPositiveSupport w => s.property)
    (fun s => F s.val) (fun s => X s.val) pi
    (entropy_positive_support_mass_one hw hw1) ht

/-- Lemma 30.1 for nonnegative finite weights. Zero-weight sample points
are removed only inside the proof; the conclusion uses the original
sample and its original fiber frequencies and excess. -/
theorem entropy_refinement_nonneg {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (F : Ω → I) (X : Ω → A) (pi : I → J) {t : ℝ} (ht : 0 < t) :
    t * (∑ ω, if exp t * entropyRelative w (pi ∘ F) X (pi (F ω)) (X ω) <
        entropyRelative w F X (F ω) (X ω) then w ω else 0) ≤
      4 * ∑' k, (entropyExcess w F X (entropyGrid t k) -
        entropyExcess w (pi ∘ F) X (entropyGrid t k)) := by
  have h := entropy_refinement_positive_support hw hw1 F X pi ht
  dsimp at h
  have hcomp : (pi ∘ fun s : EntropyPositiveSupport w => F s.val) =
      (fun s : EntropyPositiveSupport w => (pi ∘ F) s.val) := rfl
  rw [hcomp] at h
  have hevent := entropy_event_positive_support hw F X pi t
  simp only [Function.comp_apply] at hevent
  have hevent' :
      (∑ s : EntropyPositiveSupport w,
        if exp t * entropyRelative (fun z : EntropyPositiveSupport w => w z.val)
            (fun z => (pi ∘ F) z.val) (fun z => X z.val) (pi (F s.val)) (X s.val) <
          entropyRelative (fun z : EntropyPositiveSupport w => w z.val)
            (fun z => F z.val) (fun z => X z.val) (F s.val) (X s.val)
        then w s.val else 0) =
      ∑ ω, if exp t * entropyRelative w (pi ∘ F) X (pi (F ω)) (X ω) <
          entropyRelative w F X (F ω) (X ω) then w ω else 0 := by
    convert hevent using 1
  rw [hevent'] at h
  simp_rw [entropy_excess_positive_support hw F X,
    entropy_excess_positive_support hw (pi ∘ F) X] at h
  exact h

end Manin
