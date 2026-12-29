import HilbertMixedExcluded

/-! §25. Measurability of the translated exceptional regular integrand.
Work on the nonsingular locus before using the zero extension. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w

theorem mixed_excluded_measurable (hc : BallConductor (F:=F) w τ d) (t : K) :
    Measurable (mixedExcluded w L t) := by
  let S := {p : K × K | p.1 ≠ 0}
  have hs : MeasurableSet S := (isOpen_ne_fun continuous_fst continuous_const).measurableSet
  have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  apply measurable_of_restrict_of_restrict_compl hs
  · let M := fun p : S => mixedMatrix p.val.1 (some t) p.val.2 * rowScale L.Δ 1
    have hn (p : S) : (M p).det ≠ 0 := by
      unfold M
      rw [Matrix.det_mul,mixedMatrix_det]
      exact mul_ne_zero (inv_ne_zero p.property) (by simp [rowScale,Matrix.det_fin_two,hΔ])
    have hm : Continuous M := by
      unfold M mixedMatrix
      refine Continuous.mul (Continuous.mul (Continuous.mul ?_ continuous_const) ?_) continuous_const
      · have hi : Continuous (fun p : S => p.val.1⁻¹) :=
          (continuous_fst.comp continuous_subtype_val).inv₀ (fun p => p.property)
        apply continuous_matrix
        intro i j
        fin_cases i <;> fin_cases j <;> simp [rowScale,hi] <;> exact continuous_const
      · apply continuous_matrix
        intro i j
        fin_cases i <;> fin_cases j <;> simp [unip] <;> fun_prop
    let A : S → InvertibleAt w := fun p => ⟨M p,hn p⟩
    have ha : Continuous A := hm.subtype_mk _
    have hp : Continuous (projAt w) := continuous_coinduced_rng
    have he : S.restrict (mixedExcluded w L t) =
        fun p => τ p.val.2 * originalAt w L (projAt w (A p)) := by
      funext p
      change τ p.val.2 * mixedOriginal w L (M p) = _
      rw [mixedOriginal,dif_pos (hn p)]
    rw [he]
    exact (((conductor_character w hc).1.comp (continuous_snd.comp continuous_subtype_val)).mul
      ((original_regular w L).1.comp (hp.comp ha))).measurable
  · have he : (Sᶜ : Set (K × K)).restrict (mixedExcluded w L t) = fun _ => (0:ℂ) := by
      funext p
      have hz : p.val.1 = 0 := not_ne_iff.mp p.property
      change mixedExcluded w L t p.val = _
      simp [mixedExcluded,mixedOriginal,Matrix.det_mul,mixedMatrix_det,hz]
    rw [he]
    exact measurable_const

end QuadraticTwists.Hilbert.Hecke
