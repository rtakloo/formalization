import Manin.UnitaryTailBound
import Manin.UnitarySieveLimit
import Mathlib.Data.Nat.Squarefree

namespace Manin
open Filter Topology IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)

abbrev UnitaryOutside (S : Finset ℕ) := {p : ℕ // p.Prime ∧ p ∉ S}

def unitaryFree (J : UnitaryTuple q) : Prop := Squarefree (unitaryTupleNorm q J)

variable {S : Finset ℕ}

theorem unitary_square_tail (hs : ∀ i, UnitaryRaySupport (q i) S)
    {C : ℝ} (hc : 0 < C) (h : UnitaryLinear q I C)
    (c : UnitaryLabels q) (X : ι → ℝ) (hx : ∀ i, 0 < X i)
    (T : Finset (UnitaryOutside S)) :
    let d := ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ)
    ∃ D : Finset (UnitaryOutside S), Disjoint T D ∧
      |unitaryPopulation q I (unitaryGood q (T.image Subtype.val)) c X / unitaryVolume X -
        unitaryPopulation q I (unitaryFree q) c X / unitaryVolume X| ≤
      ∑ p ∈ D, d * (d+1) * C * ((p.val : ℝ)^2)⁻¹ := by
  intro d
  let g := unitaryGood q (T.image Subtype.val)
  let B := unitaryBoxes q I c X
  let bad := fun (p : UnitaryOutside S) (J : UnitaryTuple q) => p.val^2 ∣ unitaryTupleNorm q J
  obtain ⟨D,hd,hw⟩ := unitary_sieve_cover B bad T
  have hsub : B.filter (unitaryFree q) ⊆ B.filter g := by
    intro J hJ
    obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hJ
    refine Finset.mem_filter.mpr ⟨hm, fun p hp => ?_⟩
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hp
    rw [pow_two]
    exact Nat.squarefree_iff_prime_squarefree.mp hf w.val w.property.1
  have hsub' : B.filter g ⊆ B.filter (unitaryFree q) ∪ D.biUnion (fun p => B.filter (bad p)) := by
    intro J hJ
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hJ
    by_cases he : unitaryFree q J
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,he⟩)
    apply Finset.mem_union_right
    unfold unitaryFree at he
    rw [Nat.squarefree_iff_prime_squarefree] at he
    push_neg at he
    obtain ⟨p,hp,h2⟩ := he
    have ho : p ∉ S := fun hs' => unitary_omitted_not_dvd q hs hp hs' J
      ((dvd_mul_right p p).trans h2)
    rw [← pow_two] at h2
    let w : UnitaryOutside S := ⟨p,hp,ho⟩
    obtain ⟨v,hv,hb⟩ := hw J hm ⟨w,fun he => hg p (Finset.mem_image_of_mem _ he) h2,h2⟩
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨hm,hb⟩⟩
  have hup := (Finset.card_le_card hsub').trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hm : unitaryPopulation q I (unitaryFree q) c X ≤ unitaryPopulation q I g c X :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hdiff : unitaryPopulation q I g c X - unitaryPopulation q I (unitaryFree q) c X ≤
      ∑ p ∈ D, unitaryPopulation q I (bad p) c X := by
    rw [sub_le_iff_le_add,add_comm]
    unfold unitaryPopulation
    rw [← Nat.cast_sum,← Nat.cast_add]
    apply Nat.cast_le.mpr
    convert hup using 1
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    congr 2
  have hvol := unitary_volume_pos hx
  refine ⟨D,hd,?_⟩
  rw [← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hm) hvol.le)]
  apply (div_le_div_of_nonneg_right hdiff hvol.le).trans
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun p _ => ?_
  apply (div_le_div_of_nonneg_right
    (unitary_square_bound q I hs p.property.1 p.property.2 h hc c X hx) hvol.le).trans_eq
  dsimp only [d]
  rw [div_right_comm,mul_div_cancel_right₀ _ hvol.ne',div_eq_mul_inv]

end Manin
