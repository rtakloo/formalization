import HilbertMixedRegular
import HilbertMixedLarge
import HilbertMixedTorus

/-! §25. A common finite set of scalar indices and the unramified unit case. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar

theorem mixed_candidates (t : K) (r : ℕ) :
    ∃ T : Finset ℕ, T.card ≤ 2*(r+1) ∧
      ∀ (b : K) (j : ℕ), ‖t‖ ≤ q^((r:ℝ)-j) → ‖b‖ ≤ q^j →
        ‖b*t+1‖ ≤ q^((r:ℝ)-j) → j ∈ T := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hm : StrictMono (fun x : ℝ => q^x) :=
    fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt hq h
  by_cases h : ∃ e : ℕ, ‖t‖ = q^(-(e:ℝ))
  · obtain ⟨e,he⟩ := h
    refine ⟨range (r+1) ∪ Icc e (e+r),?_,?_⟩
    · refine (card_union_le _ _).trans ?_
      rw [card_range,Nat.card_Icc]; omega
    intro b j ht hb hu
    by_cases hj : j ≤ r
    · exact mem_union_left _ (mem_range.mpr (by omega))
    obtain ⟨i,hi,hij,hji,_⟩ := mixed_large_range w b t r j (by omega) ht hb hu
    have eq : i = e := by exact_mod_cast neg_injective (hm.injective (hi.symm.trans he))
    subst i
    exact mem_union_right _ (mem_Icc.mpr ⟨hij,hji⟩)
  refine ⟨range (r+1),by rw [card_range]; omega,?_⟩
  intro b j ht hb hu
  rw [mem_range]
  by_contra! hj
  obtain ⟨e,he,_⟩ := mixed_large_range w b t r j (by omega) ht hb hu
  exact h ⟨e,he⟩

theorem mixed_regular_unit (z t b : K) (ht : ‖t‖ = 1) :
    integralMatrix w (mixedMatrix z (some t) b) 0 ↔ ‖z‖ = 1 ∧ ‖b‖ ≤ 1 := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  rw [mixed_regular_shell]
  constructor
  · rintro ⟨j,hz,hs,hb,_⟩
    rw [ht] at hs
    have hj : j = 0 := by
      by_contra e
      exact (not_lt_of_ge hs) (Real.rpow_lt_one_of_one_lt_of_neg hq
        (sub_neg.mpr (by exact_mod_cast Nat.pos_of_ne_zero e)))
    subst j
    exact ⟨by simpa using hz,by simpa using hb⟩
  rintro ⟨hz,hb⟩
  have hu := IsUltrametricDist.norm_add_le_max (b*t) 1
  rw [norm_mul,ht,mul_one,norm_one,max_eq_right hb] at hu
  exact ⟨0,by simpa using hz,by simp [ht],by simpa using hb,by simpa using hu⟩

theorem mixed_unit_volume (ν : Measure (fieldAt w)) (mass : ν (unitShell w) = 1)
    (t : K) (ht : ‖t‖ = 1) :
    (ν.prod (localHaar w.maximalIdeal)).real
      {p : K × K | integralMatrix w (mixedMatrix p.1 (some t) p.2) 0} = 1 := by
  have he : {p : K × K | integralMatrix w (mixedMatrix p.1 (some t) p.2) 0} =
      (unitShell w) ×ˢ Metric.closedBall (0:K) 1 := by
    ext p
    simp only [Set.mem_setOf_eq,mixed_regular_unit w _ _ _ ht,Set.mem_prod,
      unitShell,Metric.mem_closedBall,dist_zero_right]
  rw [he,measureReal_def,Measure.prod_prod,mass,one_mul]
  exact unit_radius w

end QuadraticTwists.Hilbert.Hecke
