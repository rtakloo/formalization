import Manin.NilPresentation
import Manin.NilCoordinateModel
import Manin.NilMass
import Manin.OpenProbability

/-! Corollary 6.4. The contact estimates imply convergence of the local
mass product. The same presentation with the exceptional places enlarged
for a finite test gives the scalar volume limit by Lemma 3.3. -/
namespace Manin
open MeasureTheory Set IsDedekindDomain
open scoped NumberField NNReal

variable {K : Type} [Field K] [NumberField K] {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {X : NilPlace K T → Type} [∀ v, MeasurableSpace (X v)]
    {Y : NilPlace K T → Type*} [∀ v, MeasurableSpace (Y v)]
    {D : Type*} [MeasurableSpace D]
    [∀ v, TopologicalSpace (Y v)] [∀ v, BorelSpace (Y v)]
    {ρ : I → ℝ} {m : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (m v)] {η : ∀ v, X v → Y v}
    {w : ∀ v, X v → I → ℝ} {ν : Measure D} {u : D → I → ℝ}
    {y : D → (∀ v, Y v)}

omit [DecidableEq I] [Fintype T] [∀ v, TopologicalSpace (Y v)] [∀ v, BorelSpace (Y v)] in
theorem nil_corrected_finite (v : NilPlace K T) :
    IsFiniteMeasure (nilCorrected F m η v) := by
  unfold nilCorrected
  infer_instance

omit [DecidableEq I] [Fintype T] [∀ v, TopologicalSpace (Y v)] [∀ v, BorelSpace (Y v)]
    [∀ v, IsFiniteMeasure (m v)] in
noncomputable def nilLocalMass (m : ∀ v, Measure (X v)) (η : ∀ v, X v → Y v) : ℝ≥0 :=
  Real.toNNReal (∏' v, (nilCorrected F m η v).real univ)

theorem nil_mass_of_presentation (hm : ∀ v, nilCorrected F m η v ≠ 0)
    (hη : ∀ v, Measurable (η v)) (hw : ∀ v, Measurable (w v))
    (h : NilPresentation F ρ m η w ν u y ∅) :
    0 < nilLocalMass F m η ∧
      HasProd (fun v => (nilCorrected F m η v).real univ) (nilLocalMass F m η : ℝ) := by
  letI : ∀ v, IsFiniteMeasure (nilCorrected F m η v) := fun v => nil_corrected_finite F v
  obtain ⟨S,V,hV,hcov,R,hp,hR,hg,p,hc,_⟩ := h
  let e := nilPlaceEquiv T hV hcov
  have hlocal (n : ℕ) :
      ((nilCorrected F m η (e (.inr n))).real univ : ℂ) =
        (boundaryZeta (S := S) (T := T) (V := V) F (.inr n))⁻¹ *
          ∫ _x, (1 : ℂ) ∂m (e (.inr n)) := by
    have he := nil_factor_integral (ν := m (e (.inr n))) (hη (e (.inr n)))
      (1 : C(Y (e (.inr n)),ℂ)) (nilArtin_inverse hV hcov F (.inr n))
      (m := nilCorrected F m η (e (.inr n))) rfl
    simpa only [ContinuousMap.one_apply,integral_const,Complex.real_smul,mul_one] using he
  obtain ⟨M,hM,ht⟩ := nil_mass_of_places hm F hV hcov e hc
    (fun n => hw (e (.inr n))) hg hlocal
  have hEq : nilLocalMass F m η = M := by
    rw [nilLocalMass, ht.tprod_eq, Real.toNNReal_coe]
  rwa [hEq, and_iff_right hM]

variable [∀ v, Nonempty (X v)] [∀ v, TopologicalSpace (X v)] [∀ v, OpensMeasurableSpace (X v)]
    [∀ v, (m v).IsOpenPosMeasure] [∀ v, T2Space (Y v)] [∀ v, CompactSpace (Y v)]
    [BorelSpace (∀ v, Y v)]

omit [DecidableEq I] [Fintype T] [∀ v, IsFiniteMeasure (m v)] [∀ v, T2Space (Y v)]
    [∀ v, CompactSpace (Y v)] [BorelSpace (∀ v, Y v)] in
theorem nil_corrected_ne_zero (hη : ∀ v, Continuous (η v)) (v : NilPlace K T) :
    nilCorrected F m η v ≠ 0 :=
  openProbability_ne_zero (m v) (hη v) (inv_pos.mpr (nilArtin_pos F v))

theorem nil_volume_of_presentations (hρ : ∀ j, 0 < ρ j)
    (hη : ∀ v, Continuous (η v)) (hw : ∀ v, Measurable (w v))
    (hu : Measurable u) (hy : Measurable y)
    (h : ∀ s, NilPresentation F ρ m η w ν u y s) :
    letI : ∀ v, IsProbabilityMeasure (peyreProbability (nilCorrected F m η v)) :=
      fun v => @peyreProbability_isProbabilityMeasure _ _ _ (nil_corrected_finite F v)
        (nil_corrected_ne_zero F hη v)
    let pX := Real.toNNReal (∏ j, ρ j)
    0 < pX * nilLocalMass F m η ∧ VolumeBoxBound ν u ∧
      UntwistedLimit ν y u ((pX * nilLocalMass F m η) •
        Measure.infinitePi (fun v => peyreProbability (nilCorrected F m η v))) volume := by
  letI : ∀ v, IsFiniteMeasure (nilCorrected F m η v) := fun v => nil_corrected_finite F v
  have hm := nil_corrected_ne_zero F (m := m) hη
  letI : ∀ v, IsProbabilityMeasure (peyreProbability (nilCorrected F m η v)) :=
    fun v => peyreProbability_isProbabilityMeasure (hm v)
  let pX := Real.toNNReal (∏ j, ρ j)
  have hpos := Finset.prod_pos (s := Finset.univ) (fun j _ => hρ j)
  have hpX : (pX : ℝ) = ∏ j, ρ j := Real.coe_toNNReal _ hpos.le
  have hη' := fun v => (hη v).measurable
  obtain ⟨hM,hprod⟩ := nil_mass_of_presentation F hm hη' hw (h ∅)
  have ht := nil_volume_of_coordinate_models hm T F hprod hu hy
    (fun s => nil_model_of_presentation F hpX hη' hw (h s))
  rw [peyreMeasure_id] at ht
  exact ⟨mul_pos (Real.toNNReal_pos.mpr hpos) hM,ht⟩

end Manin
