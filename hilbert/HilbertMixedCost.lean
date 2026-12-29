import HilbertMixedLoss
import HilbertWWDivisor
import HilbertMixedIdeal

/-! §25. Extract the square root of the Hecke norm and its divisor
loss. Extra places from the rational parameter have exponent zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Real Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F)) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
include bad

theorem mixed_cost_product (r : Places S K → ℕ) (t : Fˣ) :
    (∏ w ∈ mixedActive E r t, mixedCost r w) =
      (∏ j, ((r j:ℝ)+1)) * (Ideal.absNorm (idealIndex r):ℝ)^(1/2:ℝ) := by
  let T := (univ : Finset (Places S K)).image goodPlace
  have aux (w : FinitePlace F) (hw : w ∈ Function.mulSupport (mixedCost r)) :
      ∃ j : Places S K, r j ≠ 0 ∧ goodPlace j = w := by
    have hn : mixedPower r w ≠ 0 := by
      intro e
      apply hw
      simp [mixedCost,e]
    unfold mixedPower at hn
    split at hn
    · rename_i h
      exact ⟨h.choose,hn,h.choose_spec⟩
    exact (hn rfl).elim
  have ha : Function.mulSupport (mixedCost r) ⊆ (mixedActive E r t : Set (FinitePlace F)) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := aux w hw
    refine mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩),?_⟩
    exact fun h => disjoint_left.mp (good_disjoint E bad K) h (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  have ht : Function.mulSupport (mixedCost r) ⊆ (T : Set (FinitePlace F)) := by
    intro w hw
    obtain ⟨j,_,h⟩ := aux w hw
    exact mem_image.mpr ⟨j,mem_univ _,h⟩
  rw [← finprod_eq_prod_of_mulSupport_subset _ ha,finprod_eq_prod_of_mulSupport_subset _ ht,
    norm_index,size,← finset_prod_rpow univ (fun j => normP j ^ r j)
      (fun j _ => by unfold normP; positivity),← prod_mul_distrib]
  unfold T
  rw [prod_image good_inj.injOn]
  apply prod_congr rfl
  intro j _
  have hp : 0 ≤ normP j := le_trans (by norm_num) (normP_lower j)
  rw [mixedCost,mixed_power_index,show (goodPlace j).maximalIdeal.asIdeal = j.val from
    congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime j)),
    ← Real.rpow_natCast,← Real.rpow_mul hp]
  unfold normP
  ring_nf

theorem mixed_cost_bound (r : Places S K → ℕ) (t : Fˣ) {e : ℝ} (he : 0 < e) :
    (∏ w ∈ mixedActive E r t, mixedCost r w) ≤
      divisorCost F e * (Ideal.absNorm (idealIndex r):ℝ)^(1/2+e) := by
  have hp : 0 < (Ideal.absNorm (idealIndex r):ℝ) := by
    rw [norm_index,size]
    exact prod_pos fun j _ => pow_pos (lt_of_lt_of_le (by norm_num) (normP_lower j)) _
  rw [mixed_cost_product E bad,add_comm (1/2:ℝ) e,Real.rpow_add hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (divisor_global he r) (Real.rpow_nonneg hp.le _)

end QuadraticTwists.Hilbert.Hecke
