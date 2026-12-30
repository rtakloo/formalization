import Manin.ContactCells
import Manin.CellVariation
import Manin.PlaceAsymptotics

/-! After Corollary 3.4. The untwisted local estimate and the reference
mass estimate control the local mass of nonintegral points. -/

namespace Manin
open MeasureTheory IsDedekindDomain Filter Asymptotics Set
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)

/-- Outside the reference atom, each degree-one prime contributes at most
one reciprocal residue cardinality. Higher degrees contribute zero. -/
theorem norm_firstContact_univ_sub_one_le (v : ℕ) :
    ‖firstContact (placeNorm V) (fun j => fieldRow (F j) hcov) v univ - 1‖ ≤
      ((∑ j, Module.finrank K (F j) : ℕ) : ℝ) * (placeNorm V v)⁻¹ := by
  let P := Σ j, (fieldRow (F j) hcov).primes v
  let t : ∀ j, IdealTwist (primeModulus (F j) S) := fun _ => .trivial
  have hq := zero_lt_one.trans (one_lt_placeNorm V v)
  have hcard : Fintype.card P ≤ ∑ j, Module.finrank K (F j) := by
    have h := contactCell_card_le F hcov v
    change Fintype.card (Option P) ≤ _ at h
    rw [Fintype.card_option] at h
    exact Nat.le_of_succ_le_succ h
  have hb (p : P) : ‖cellMass F hcov t v (some p)‖ ≤ (placeNorm V v)⁻¹ := by
    simp only [cellMass]
    split
    · simp only [t, branchPhase, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hq.le, le_refl]
    · rw [norm_zero]
      exact (inv_pos.mpr hq).le
  change ‖firstContact (placeNorm V) (fun j => twistRow hcov (t j)) v univ - 1‖ ≤ _
  rw [firstContact_cells F hcov t v, complexMeasure_sum_apply]
  simp only [atomMeasure_apply _ _ MeasurableSet.univ, indicator_univ, Fintype.sum_option,
    show cellMass F hcov t v none = 1 from rfl, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => hb p).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (inv_pos.mpr hq).le

variable {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    {u : ∀ v, X v → I → ℝ} {R : ∀ v, Set (X v)}

private theorem contact_scale_le_inv (V : ℕ → HeightOneSpectrum (𝓞 K)) :
    (fun v => placeNorm V v ^ (-(1 + (1 / 2 : ℝ)))) =O[atTop]
      (fun v => (placeNorm V v)⁻¹) := by
  refine isBigO_of_le atTop fun v => ?_
  have hq := (one_lt_placeNorm V v).le
  have hq' := zero_le_one.trans hq
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hq' _), Real.norm_of_nonneg (inv_nonneg.mpr hq'),
    ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)

/-- Test the untwisted measure on the entire height space. -/
theorem total_mass_of_localEstimate (hu : ∀ v, Measurable (u v))
    (he : LocalEstimate (placeNorm V) (1 / 2) (fun j => fieldRow (F j) hcov) μ u
      (fun _ _ => 1)) :
    (fun v => (μ v).real univ - 1) =O[atTop] (fun v => (placeNorm V v)⁻¹) := by
  let a := fun v => firstContact (placeNorm V) (fun j => fieldRow (F j) hcov) v univ
  obtain ⟨δ,hδ,ho⟩ := he
  have he' : (fun v => ((μ v).real univ : ℂ) - a v) =O[atTop] δ := by
    refine isBigO_of_le atTop fun v => ?_
    have h := hδ v 1 (fun _ => univ) (fun _ => MeasurableSet.univ)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    simp only [Fin.sum_univ_one, VectorMeasure.sub_apply, boxMeasure_apply (hu v)
      (integrable_const _) MeasurableSet.univ, indicator_univ, one_mul, integral_const,
      Complex.real_smul, mul_one] at h
    exact h.trans (Real.le_norm_self _)
  have ha : (fun v => a v - 1) =O[atTop] (fun v => (placeNorm V v)⁻¹) := by
    refine IsBigO.of_bound ((∑ j, Module.finrank K (F j) : ℕ) : ℝ) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (inv_pos.mpr (zero_lt_one.trans (one_lt_placeNorm V v))).le]
    exact norm_firstContact_univ_sub_one_le F hcov v
  have h := (he'.trans (ho.trans (contact_scale_le_inv V))).add ha
  simp only [sub_add_sub_cancel] at h
  have h' := isBigO_norm_left.mpr h
  rw [← isBigO_norm_left]
  exact h'.congr_left fun v => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]

/-- The local mass of nonintegral points is O(q⁻¹). -/
theorem nonintegral_mass_of_localEstimate (hu : ∀ v, Measurable (u v))
    (hR : ∀ v, MeasurableSet (R v))
    (href : (fun v => (μ v).real (R v) - 1) =O[atTop] (fun v => (placeNorm V v)⁻¹ ^ 2))
    (he : LocalEstimate (placeNorm V) (1 / 2) (fun j => fieldRow (F j) hcov) μ u
      (fun _ _ => 1)) :
    (fun v => (μ v).real (R v)ᶜ) =O[atTop] (fun v => (placeNorm V v)⁻¹) := by
  have hs := (isBigO_placeNorm_of_inv_sq href).trans (contact_scale_le_inv V)
  refine ((total_mass_of_localEstimate F hcov hu he).sub hs).congr_left fun v => ?_
  rw [sub_sub_sub_cancel_right, measureReal_compl (hR v)]

end Manin
