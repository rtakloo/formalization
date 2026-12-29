import HilbertTTBadTriangular
import HilbertTTUniformLaurent

/-! §26, v1 lines 5848–5854, 5961–5969 and 5976–5978.
The exceptional diagonal and its right Weyl translate for the original
and conjugated tests. Conjugating the latter matrix changes y by Δ⁻²
after removal of a scalar Δ. Only the punctured multiplicative measures
are identified. The local Mellin quotient uses the self-dual additive
measure as in TTBadMellin. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter
open scoped Classical Topology
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))

section Local
variable (w : FinitePlace F) {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w

def ttDiagonalTest (shift : Bool) : ProjectiveAt w → ℂ :=
  if shift then placeTest w L else originalAt w L

def ttDiagShift (shift weyl : Bool) : K :=
  if shift && weyl then L.Δ⁻¹ ^ 2 else 1

def ttDiagValue (weyl : Bool) (y : K) : ℂ :=
  mixedOriginal w L (mixedMatrix y⁻¹ (if weyl then some 0 else none) 0)

theorem tt_diag_value (shift weyl : Bool) (y : Kˣ) :
    ttDiagonalTest w L shift (projAt w ⟨diagAt w y * (if weyl then mixed 0 else 1),by
      rw [Matrix.det_mul]
      cases weyl <;> simp [diagAt,mixed,Matrix.det_fin_two,y.ne_zero]⟩) =
    ttDiagValue w L weyl (ttDiagShift w L shift weyl * y) := by
  have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  let M : InvertibleAt w := ⟨diagAt w y * (if weyl then mixed 0 else 1),by
    rw [Matrix.det_mul]
    cases weyl <;> simp [diagAt,mixed,Matrix.det_fin_two,y.ne_zero]⟩
  let N := if shift then conjugateRep w L.Δ hΔ M else M
  have he : ttDiagonalTest w L shift (projAt w M) = mixedOriginal w L N.val := by
    rw [mixedOriginal,dif_pos N.property]
    cases shift <;> rfl
  refine he.trans ?_
  let a := if shift && weyl then L.Δ else 1
  have ha : a ≠ 0 := by unfold a; split <;> simp [hΔ]
  unfold ttDiagValue
  rw [← mixedOriginal_smul w L a ha (mixedMatrix _ _ _)]
  apply congrArg (mixedOriginal w L)
  ext i j
  cases shift <;> cases weyl <;> fin_cases i <;> fin_cases j <;>
    simp [N,M,conjugateRep,diagAt,mixed,Matrix.mul_apply,Fin.sum_univ_two,
      a,ttDiagShift,mixedMatrix_none,mixedMatrix_regular,hΔ] <;>
    field_simp
  all_goals ring

theorem tt_bad_diagonal (ν : Measure (fieldAt w)ˣ) [ν.IsHaarMeasure]
    (mass : ν (Units.val ⁻¹' unitShell w) = 1) (shift weyl : Bool) :
    ttSingularDiagonal w ν (ttDiagonalTest w L shift) weyl =
      ∫ y, ttDiagValue w L weyl y ∂L.P.ν := by
  let a := ttDiagShift w L shift weyl
  have ha : a ≠ 0 := by
    have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
    unfold a ttDiagShift
    split <;> simp [hΔ]
  let g := fun y : K => ttDiagValue w L weyl (a*y)
  have hz : g 0 = 0 := by simp [g,ttDiagValue,mixedOriginal,mixedMatrix_det]
  have hm : MeasurePreserving Units.val ν (L.P.ν.restrict {0}ᶜ) := by
    rw [← mixed_field_identification w ν mass L.P.ν L.H.inv (mixed_excluded_mass w L)]
    exact mixed_unit_transport ν
  calc
    _ = ∫ y : Kˣ, g y ∂ν :=
      integral_congr_ae (Eventually.of_forall (tt_diag_value w L shift weyl))
    _ = ∫ y in ({0}:Set K)ᶜ, g y ∂L.P.ν := hm.integral_comp (mixed_unit_embedding K) g
    _ = ∫ y, g y ∂L.P.ν := by
      rw [← integral_indicator (measurableSet_singleton (0:K)).compl]
      congr 1
      funext y
      by_cases hy : y = 0 <;> simp [hy,hz]
    _ = _ := (L.H.inv a ha).integral_comp
      (Homeomorph.mulLeft₀ a ha).measurableEmbedding (ttDiagValue w L weyl)

end Local
variable (E : Finset (FinitePlace F)) (ψ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (ψ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (mass : ∀ w ∈ E, ν w (Units.val ⁻¹' unitShell w) = 1)

def ttExceptionalQuotient (shift weyl lower : Bool) (w : E) : ℂ → ℂ :=
  ttBadFactor w.val ((ν w.val).map Units.val)
    (ttSingularAverage w.val (ν w.val)
      (ttDiagonalTest w.val (L w.val w.property) shift) lower weyl)

include mass in
theorem tt_exceptional_quotient (shift weyl lower : Bool) (w : E) :
    AnalyticAt ℂ (ttExceptionalQuotient E ψ L ν shift weyl lower w) 0 ∧
      ttExceptionalQuotient E ψ L ν shift weyl lower w 0 = ttBadAtZero E ψ L weyl w := by
  let N := L w.val w.property
  let f := ttDiagonalTest w.val N shift
  have hl : IsLocallyConstant f ∧ HasCompactSupport f := by
    cases shift
    · exact ⟨N.B.smooth.1.comp_continuous
        (IsHomeomorph.homeomorph N.H.e N.homeo).continuous,(original_regular w.val N).2⟩
    · exact ⟨N.B.smooth.1.comp_continuous (placeHomeo w.val N).continuous,
        (place_regular w.val N).2⟩
  obtain ⟨_,hf,hc⟩ := tt_singular_average w.val (ν w.val) f hl.1 hl.2 lower weyl
  obtain ⟨_,_,h⟩ := tt_bad_normalized w.val _ hf hc
  obtain ⟨ha,hv,_⟩ := h (ν w.val) (mass w.val w.property)
  refine ⟨ha,hv.trans ?_⟩
  unfold f
  rw [tt_singular_zero,tt_bad_diagonal w.val N _ (mass w.val w.property),
    ttBadAtZero,finiteDelta,dif_pos w.property,(L w.val w.property).hd]
  rfl

include mass in
theorem tt_exceptional_product (cover : ∀ w ∉ E, dF w = 0)
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (ψ w) (dF w))
    (D : ∀ w hw, MixedFamily w (L w hw)) (shift weyl lower : Bool) :
    let U := ttExceptionalQuotient E ψ L ν shift
    ∃ b : ℂ, HasDerivAt (ttBadMellin E U weyl lower)
        ((Real.sqrt (absDiscWW F) : ℂ) * b) 0 ∧
      ttBadMellin E U weyl lower 0 =
        (Real.sqrt (absDiscWW F) : ℂ) * mixedExceptionalSpectral E ψ L D weyl := by
  intro U
  have h := tt_exceptional_quotient E ψ L ν mass shift
  rw [← mixed_b_product E ψ L hexc D weyl]
  exact tt_bad_jet E ψ L cover U (fun i j w => (h i j w).1.differentiableAt)
    (fun i j w => (h i j w).2) weyl lower

end QuadraticTwists.Hilbert.Hecke
