import HilbertUpperCompact

/-! §25. The upper cylinder projects to a constant multiple of Lebesgue
measure. This constant is the mass of its unit window and is independent
of the diagonal ratio. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel

def upperProj : U →+ (V → ℝ) where
  toFun x j := archCoord j (x.1 j)
  map_zero' := funext fun j => map_zero (archCoord j)
  map_add' _ _ := funext fun j => map_add (archCoord j) _ _

theorem upper_proj_continuous : Continuous (upperProj (F:=F)) :=
  continuous_pi fun j =>
    (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal j)).continuous.comp
      ((continuous_apply j).comp continuous_fst)

theorem upper_proj_lift (a : 𝓞 F) (y : V → ℝ) :
    ∃ x ∈ upperDomain a, upperProj x = y := by
  refine ⟨((fun j => (archCoord j).symm (y j)),0),?_,funext fun j => (archCoord j).apply_symm_apply _⟩
  change algebraMap F (FiniteAdeleRing (𝓞 F) F) (a:F) * 0 ∈ integralAdeles F
  rw [mul_zero]
  exact fun _ => zero_mem _

set_option maxHeartbeats 900000 in
theorem upper_projection (μ : Measure U) [μ.IsAddHaarMeasure] (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
      MeasurePreserving upperProj (μ.restrict (upperDomain a)) (C • volume) := by
  let W := Set.univ.pi (fun _ : V => Set.Ioo (0:ℝ) 1)
  have ho : IsOpen W := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hn : W.Nonempty := ⟨fun _ => 1/2,fun _ _ => by constructor <;> norm_num⟩
  let C := μ (upperProj ⁻¹' W ∩ (upperDomain a : Set U))
  have hp : C ≠ 0 := by
    refine ((ho.preimage upper_proj_continuous |>.inter (upper_domain_open a)).measure_pos μ ?_).ne'
    obtain ⟨y,hy⟩ := hn
    obtain ⟨x,hx,rfl⟩ := upper_proj_lift a y
    exact ⟨x,hy,hx⟩
  let arch := fun y : V → ℝ => (fun j => (archCoord j).symm (y j) : InfiniteAdeleRing F)
  have hc : Continuous arch := continuous_pi fun j =>
    (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal j)).symm.continuous.comp
      (continuous_apply j)
  have hf : C ≠ ∞ := by
    have hl := (isCompact_univ_pi (fun _ : V => isCompact_Icc (a := (0:ℝ)) (b := 1))).image hc
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) ((hl.prod (upper_domain_compact a ha)).measure_lt_top))
    rintro x ⟨hr,hx⟩
    refine ⟨⟨upperProj x,fun j hj => Set.Ioo_subset_Icc_self (hr j hj),?_⟩,hx⟩
    exact funext fun j => (archCoord j).symm_apply_apply _
  letI : MeasurableAdd U := by
    constructor
    · intro x; exact (continuous_const.add continuous_id).measurable
    · intro x; exact (continuous_id.add continuous_const).measurable
  letI : (volume : Measure (V → ℝ)).IsAddLeftInvariant := by
    rw [volume_pi]; exact Measure.pi.isAddLeftInvariant _
  letI : SigmaFinite (C • volume : Measure (V → ℝ)) := by
    rw [← ENNReal.coe_toNNReal hf]
    change SigmaFinite (C.toNNReal • volume : Measure (V → ℝ))
    infer_instance
  have hW : (C • volume : Measure (V → ℝ)) W = C := by
    unfold W
    rw [Measure.smul_apply,smul_eq_mul,volume_pi,Measure.pi_pi]
    simp
  refine ⟨C,hp,hf,haar_projection μ _ _ _ upper_proj_continuous.measurable (upper_proj_lift a)
    W ho hn (by rw [hW]; exact hp) (by rw [hW]; exact hf) hW.symm⟩

end QuadraticTwists.Hilbert.Hecke
