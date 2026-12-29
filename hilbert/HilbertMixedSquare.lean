import HilbertMixedPrime
import HilbertWWDivisor
import HilbertMixedIdeal

/-! §25. Recover the full Hecke norm on the active set. Extra places from the rational parameter have exponent zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Real Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F)) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
include bad

theorem mixed_active_norm (r : Places S K → ℕ) (t : Fˣ) :
    (∏ w ∈ mixedActive E r t, (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ^ mixedPower r w) =
      (Ideal.absNorm (idealIndex r):ℝ) := by
  let Q := fun w : FinitePlace F => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ^ mixedPower r w
  change (∏ w ∈ mixedActive E r t, Q w) = _
  let T := (univ : Finset (Places S K)).image goodPlace
  have aux (w : FinitePlace F) (hw : w ∈ Function.mulSupport Q) :
      ∃ j : Places S K, r j ≠ 0 ∧ goodPlace j = w := by
    have hn : mixedPower r w ≠ 0 := by
      intro e
      apply hw
      simp [Q,e]
    unfold mixedPower at hn
    split at hn
    · rename_i h
      exact ⟨h.choose,hn,h.choose_spec⟩
    exact (hn rfl).elim
  have ha : Function.mulSupport Q ⊆ (mixedActive E r t : Set (FinitePlace F)) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := aux w hw
    refine mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩),?_⟩
    exact fun h => disjoint_left.mp (good_disjoint E bad K) h (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  have ht : Function.mulSupport Q ⊆ (T : Set (FinitePlace F)) := by
    intro w hw
    obtain ⟨j,_,h⟩ := aux w hw
    exact mem_image.mpr ⟨j,mem_univ _,h⟩
  rw [← finprod_eq_prod_of_mulSupport_subset _ ha,finprod_eq_prod_of_mulSupport_subset _ ht,
    norm_index,size]
  unfold T
  rw [prod_image good_inj.injOn]
  apply prod_congr rfl
  intro j _
  unfold Q normP
  rw [mixed_power_index,show (goodPlace j).maximalIdeal.asIdeal = j.val from
    congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime j))]

theorem mixed_active_square (r : Places S K → ℕ) (t : Fˣ)
    (h : ∀ w : FinitePlace F, w ∉ E →
      w (t:F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ^ mixedPower r w) :
    mixedRadical (mixedActive E r t) * (∏ w ∈ mixedActive E r t, w (t:F)) ≤
      (Ideal.absNorm (idealIndex r):ℝ)^2 := by
  rw [← mixed_active_norm E bad r t, mixedRadical, ← prod_mul_distrib, ← prod_pow]
  apply prod_le_prod (fun w _ => mul_nonneg (by positivity) (w.val.nonneg _))
  intro w hw
  exact mixed_active_prime E r t w hw (h w (mem_sdiff.mp hw).2)

end QuadraticTwists.Hilbert.Hecke
