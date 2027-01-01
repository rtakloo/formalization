import Manin.BigCritical
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! §12, relative Bruhat cells. Compare the adjoint boundary coefficients
on a smooth model and a smooth refinement. The existence of the models
and the pullback and discrepancy formulas are geometric inputs. -/

namespace Manin

variable {J I : Type*} [Fintype J] [Nonempty J] [Fintype I] [Nonempty I]
    {ℓ κ : J → ℝ} {ℓ' κ' : I → ℝ}

/-- At the old threshold a critical strict transform witnesses minimality.
Every exceptional coefficient is the sum of an effective pullback
coefficient and a positive discrepancy. -/
theorem schubert_refine_at (e : J ↪ I) (hℓ : ∀ j, 0 < ℓ j) (hℓ' : ∀ i, 0 < ℓ' i)
    (hs : ∀ j, bigA ℓ κ * ℓ' (e j) - κ' (e j) = bigSlack ℓ κ j)
    (hex : ∀ i ∉ Set.range e, ∃ p δ : ℝ, 0 ≤ p ∧ 0 < δ ∧
      bigA ℓ κ * ℓ' i - κ' i = p + δ) :
    bigA ℓ' κ' = bigA ℓ κ ∧ bigCritical ℓ' κ' = (bigCritical ℓ κ).map e ∧
      bigB ℓ' κ' = bigB ℓ κ := by
  have hpos (i : I) (hi : i ∉ Set.range e) : 0 < bigA ℓ κ * ℓ' i - κ' i := by
    obtain ⟨p,δ,hp,hδ,he⟩ := hex i hi
    rw [he]
    exact add_pos_of_nonneg_of_pos hp hδ
  have ha : bigA ℓ' κ' = bigA ℓ κ := by
    apply le_antisymm
    · apply (big_effective_iff κ' hℓ' _).mp
      intro i
      by_cases h : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := h
        rw [hs]
        exact bigSlack_nonneg κ hℓ j
      · exact (hpos i h).le
    · obtain ⟨j,hj⟩ := bigCritical_nonempty κ hℓ
      have hz := (hs j).trans ((bigSlack_zero_iff ℓ κ j).mpr hj)
      apply le_of_mul_le_mul_right _ (hℓ' (e j))
      rw [sub_eq_zero.mp hz]
      exact sub_nonneg.mp ((big_threshold κ' hℓ').1 (e j))
  have hcrit (i : I) : i ∈ bigCritical ℓ' κ' ↔ bigA ℓ κ * ℓ' i - κ' i = 0 := by
    rw [← bigSlack_zero_iff,bigSlack,ha]
  have he : bigCritical ℓ' κ' = (bigCritical ℓ κ).map e := by
    ext i
    rw [hcrit]
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      rw [hs,bigSlack_zero_iff,Finset.mem_map']
    · constructor
      · exact fun hz => ((hpos i h).ne' hz).elim
      · intro hm
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hm
        exact (h ⟨j,hj⟩).elim
  exact ⟨ha,he,by rw [bigB,he,Finset.card_map,bigB]⟩

theorem schubert_refine (e : J ↪ I) (hℓ : ∀ j, 0 < ℓ j) (hℓ' : ∀ i, 0 < ℓ' i)
    (hstrict : ∀ j, ℓ' (e j) = ℓ j ∧ κ' (e j) = κ j)
    (hex : ∀ i ∉ Set.range e, ∃ p δ : ℝ, 0 ≤ p ∧ 0 < δ ∧
      bigA ℓ κ * ℓ' i - κ' i = p + δ) :
    bigA ℓ' κ' = bigA ℓ κ ∧ bigCritical ℓ' κ' = (bigCritical ℓ κ).map e ∧
      bigB ℓ' κ' = bigB ℓ κ := by
  refine schubert_refine_at e hℓ hℓ' ?_ hex
  intro j
  rw [(hstrict j).1,(hstrict j).2,bigSlack]

/-- The same statement given the pullback multiplicities of each
exceptional divisor. The coefficients κ represent the anticanonical
class, so the discrepancy is subtracted in the formula for κ'. -/
theorem schubert_refine_matrix (e : J ↪ I) (hℓ : ∀ j, 0 < ℓ j) (hℓ' : ∀ i, 0 < ℓ' i)
    (hstrict : ∀ j, ℓ' (e j) = ℓ j ∧ κ' (e j) = κ j)
    (hex : ∀ i ∉ Set.range e, ∃ (m : J → ℝ) (δ : ℝ), (∀ j, 0 ≤ m j) ∧ 0 < δ ∧
      ℓ' i = (∑ j, m j * ℓ j) ∧ κ' i = (∑ j, m j * κ j) - δ) :
    bigA ℓ' κ' = bigA ℓ κ ∧ bigCritical ℓ' κ' = (bigCritical ℓ κ).map e ∧
      bigB ℓ' κ' = bigB ℓ κ := by
  refine schubert_refine e hℓ hℓ' hstrict ?_
  intro i hi
  obtain ⟨m,δ,hm,hδ,hL,hK⟩ := hex i hi
  refine ⟨∑ j, m j * bigSlack ℓ κ j,
    δ,Finset.sum_nonneg fun j _ => mul_nonneg (hm j) (bigSlack_nonneg κ hℓ j),hδ,?_⟩
  have hsub (a b c : ℝ) : a - (b - c) = a - b + c := by ring
  rw [hL,hK,hsub,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply congrArg (fun z : ℝ => z + δ)
  exact Finset.sum_congr rfl fun j _ => by unfold bigSlack; ring

/-- The equivalence sends each critical prime to its strict transform. -/
noncomputable def schubertCriticalEquiv (e : J ↪ I)
    (h : bigCritical ℓ' κ' = (bigCritical ℓ κ).map e) :
    ↥(bigCritical ℓ κ) ≃ ↥(bigCritical ℓ' κ') := by
  let f : ↥(bigCritical ℓ κ) → ↥(bigCritical ℓ' κ') := fun j =>
    ⟨e j.val,by rw [h]; exact Finset.mem_map_of_mem e j.property⟩
  refine Equiv.ofBijective f ⟨fun j k hj =>
    Subtype.ext (e.injective (congrArg Subtype.val hj)),?_⟩
  intro i
  have hi : i.val ∈ (bigCritical ℓ κ).map e :=
    (congrArg (fun s : Finset I => i.val ∈ s) h).mp i.property
  obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
  exact ⟨⟨j,hj⟩,Subtype.ext he⟩

theorem schubert_critical_equiv_val (e : J ↪ I)
    (h : bigCritical ℓ' κ' = (bigCritical ℓ κ).map e) (j : ↥(bigCritical ℓ κ)) :
    (schubertCriticalEquiv e h j).val = e j.val := rfl

/-- Compare two resolutions via a common refinement, retaining the
identity of the corresponding geometric prime on that refinement. -/
theorem schubert_common_critical {J' : Type*} [Fintype J'] [Nonempty J']
    {l k : J' → ℝ} (e : J ↪ I) (f : J' ↪ I)
    (he : bigCritical ℓ' κ' = (bigCritical ℓ κ).map e)
    (hf : bigCritical ℓ' κ' = (bigCritical l k).map f) :
    ∃ E : ↥(bigCritical ℓ κ) ≃ ↥(bigCritical l k), ∀ j, f (E j).val = e j.val := by
  let E := schubertCriticalEquiv e he
  let F := schubertCriticalEquiv f hf
  refine ⟨E.trans F.symm,fun j => ?_⟩
  change f (F.symm (E j)).val = e j.val
  rw [← schubert_critical_equiv_val f hf]
  exact congrArg Subtype.val (F.apply_symm_apply (E j))

end Manin
