import Manin.BigRetain
import Manin.BigCells

/-! Section 10. The discarded first contacts have a uniform power
saving. The rest of the discarded mass is bounded by the original
higher-contact error. -/

namespace Manin
open MeasureTheory Set IsDedekindDomain Filter Asymptotics
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (ℓ κ : J → ℝ)
    (F : J → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)

theorem big_discard_cell {X : Type} [MeasurableSpace X] (v : ℕ)
    (C : ContactCell F hcov v → Set X) {μ : Measure X} {u : X → J → ℝ}
    [IsFiniteMeasure (bigWeighted ℓ κ μ u)]
    (hc : ∀ i, MeasurableSet (C i))
    (hw : ∀ i, ∀ x ∈ C i, u x = cellShift F hcov v i)
    {D ε : ℝ} (hD : 0 ≤ D) (hm : ∀ p, μ.real (C (some p)) ≤ D * (placeNorm V v)⁻¹)
    (hg : ∀ j ∉ bigCritical ℓ κ, (placeNorm V v)⁻¹ *
      bigGain ℓ κ (Pi.single j (Real.log (placeNorm V v))) ≤ placeNorm V v ^ (-(1+ε)))
    (i : ContactCell F hcov v) :
    (bigWeighted ℓ κ μ u).real (C i \ ⋃ k, C (bigRetain ℓ κ F hcov v k)) ≤
      D * placeNorm V v ^ (-(1 + ε)) := by
  have hz : 0 ≤ D * placeNorm V v ^ (-(1+ε)) :=
    mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans (one_lt_placeNorm V v).le) _)
  by_cases hs : ∃ k, bigRetain ℓ κ F hcov v k = i
  · obtain ⟨k,rfl⟩ := hs
    rw [diff_eq_empty.mpr (subset_iUnion (fun t => C (bigRetain ℓ κ F hcov v t)) k),measureReal_empty]
    exact hz
  rcases i with _ | ⟨j,p⟩
  · exact (hs ⟨none,rfl⟩).elim
  have hj : j ∉ bigCritical ℓ κ := fun h => hs ⟨some ⟨⟨j,h⟩,p⟩,rfl⟩
  refine (measureReal_mono diff_subset).trans ?_
  rw [big_weighted_cell ℓ κ μ u (hc _) (hw _),cellShift]
  refine (mul_le_mul_of_nonneg_left (hm ⟨j,p⟩) (big_gain_pos _ _ _).le).trans ?_
  rw [mul_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg j hj) hD

variable {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    {u : ∀ v, X v → J → ℝ} (C : ∀ v, ContactCell F hcov v → Set (X v))

theorem big_discard_bound (hℓ : ∀ j, 0 < ℓ j)
    (hu : ∀ v x, 0 ≤ u v x) (hc : ∀ v i, MeasurableSet (C v i))
    (hw : ∀ v i, ∀ x ∈ C v i, u v x = cellShift F hcov v i)
    (ha : (fun v => (μ v).real (⋃ i, C v i)ᶜ) =O[atTop] (fun v => (placeNorm V v)⁻¹ ^ 2))
    {D : ℝ} (hD : 0 ≤ D)
    (hm : ∀ᶠ v in atTop, ∀ p, (μ v).real (C v (some p)) ≤ D * (placeNorm V v)⁻¹) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
      (fun v => (bigWeighted ℓ κ (μ v) (u v)).real
        (⋃ k, C v (bigRetain ℓ κ F hcov v k))ᶜ) =O[atTop]
          (fun v => placeNorm V v ^ (-(1+ε))) := by
  obtain ⟨δ,hδ,_,hg⟩ := big_gain_uniform κ hℓ
  let ε := min δ (1/2)
  refine ⟨ε,lt_min hδ (by norm_num),min_le_right _ _,?_⟩
  obtain ⟨A,hAnonneg,hA⟩ := (isBigO_placeNorm_of_inv_sq ha).exists_nonneg
  let N := (∑ j, Module.finrank K (F j)) + 1
  refine IsBigO.of_bound (A + (N : ℝ)*D) ?_
  filter_upwards [hm,hA.bound] with v hmv hAv
  let ω := bigWeighted ℓ κ (μ v) (u v)
  letI : IsFiniteMeasure ω := big_weighted_finite ℓ κ (μ v) (u v) hℓ (hu v)
  have hq := (one_lt_placeNorm V v).le
  have hp : 0 ≤ placeNorm V v ^ (-(1+ε)) := Real.rpow_nonneg (zero_le_one.trans hq) _
  have hg' (j) (hj : j ∉ bigCritical ℓ κ) := (hg _ hq _ hj).2.trans
    (Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg (add_le_add (le_refl (1 : ℝ)) (min_le_left δ (1/2)))))
  rw [Real.norm_of_nonneg measureReal_nonneg,Real.norm_of_nonneg hp,add_mul]
  refine (measureReal_mono (μ := ω) (big_retain_cover ℓ κ F hcov v (C v))).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · have hle : ω.real (⋃ i, C v i)ᶜ ≤ (μ v).real (⋃ i, C v i)ᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (big_weighted_le ℓ κ (μ v) (u v) hℓ (hu v) _)
    rw [Real.norm_of_nonneg measureReal_nonneg,Real.norm_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans hq) _)] at hAv
    refine (hle.trans hAv).trans (mul_le_mul_of_nonneg_left ?_ hAnonneg)
    exact Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg (add_le_add (le_refl (1 : ℝ)) (min_le_right _ _)))
  · refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
      big_discard_cell ℓ κ F hcov v (C v) (μ := μ v) (hc v) (hw v) hD hmv hg' i).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (contactCell_card_le F hcov v))
      (mul_nonneg hD hp)

end Manin
