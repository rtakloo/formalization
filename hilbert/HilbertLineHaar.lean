import HilbertUpperProjection

/-! §25. One copy of the adeles. The normalization is exactly the
adelic mass of stdBox, with finite local measures of unit volume. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar
variable (T : Finset (FinitePlace F))

def lineProj : A →+ ((∀ w : T, fieldAt w.val) × (V → ℝ)) where
  toFun z := (fun w => z.2 w.val.maximalIdeal,upperProj z)
  map_zero' := Prod.ext rfl (map_zero upperProj)
  map_add' x y := Prod.ext rfl (map_add upperProj x y)

theorem line_meas : Measurable (lineProj T) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr ?_) upper_proj_continuous.measurable
  intro w
  apply Continuous.measurable
  exact (continuous_apply w.val.maximalIdeal).comp (RestrictedProduct.continuous_coe.comp
    (continuous_snd : Continuous (fun z : A => z.2)))

theorem line_lift (y : (∀ w : T, fieldAt w.val) × (V → ℝ)) :
    ∃ x ∈ cylinder T, lineProj T x = y := by
  obtain ⟨a,ha,ea⟩ := finite_lift T y.1
  exact ⟨((fun j => (archCoord j).symm (y.2 j)),a),ha,Prod.ext (funext ea)
    (funext fun j => (archCoord j).apply_symm_apply _)⟩

def lineBox : Set ((∀ w : T, fieldAt w.val) × (V → ℝ)) :=
  (Set.univ.pi fun w : T => (w.val.maximalIdeal.adicCompletionIntegers F : Set (fieldAt w.val))) ×ˢ
  (Set.univ.pi fun _ : V => Set.Ioo (0:ℝ) 1)

omit [IsTotallyReal F] in
theorem line_open : IsOpen (lineBox T) := by
  apply IsOpen.prod
  · apply isOpen_set_pi Set.finite_univ
    intro w _
    rw [integral_ball]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

theorem line_preimage :
    lineProj T ⁻¹' lineBox T ∩ (cylinder T : Set A) = stdBox F := by
  ext z
  constructor
  · rintro ⟨⟨hf,hr⟩,ha⟩
    refine ⟨?_,fun j => hr j (Set.mem_univ _)⟩
    intro v
    by_cases h : FinitePlace.mk v ∈ T
    · have hh := hf ⟨_,h⟩ (Set.mem_univ _)
      exact Eq.mp (congrArg (fun u : HeightOneSpectrum (𝓞 F) =>
        z.2 u ∈ u.adicCompletionIntegers F) (FinitePlace.maximalIdeal_mk v)) hh
    exact ha v h
  rintro ⟨ha,hx⟩
  exact ⟨⟨fun w _ => ha w.val.maximalIdeal,fun j _ => hx j⟩,fun v _ => ha v⟩

def lineHaar : Measure ((∀ w : T, fieldAt w.val) × (V → ℝ)) :=
  (Measure.pi (fun w : T => localHaar w.val.maximalIdeal)).prod volume

omit [IsTotallyReal F] in
theorem line_volume : lineHaar T (lineBox T) = 1 := by
  unfold lineHaar lineBox
  rw [Measure.prod_prod,Measure.pi_pi,volume_pi,Measure.pi_pi]
  simp [unit_mass,Real.volume_Ioo]

set_option maxHeartbeats 1200000 in
theorem line_projection (μ : Measure A) [μ.IsAddHaarMeasure] :
    MeasurePreserving (lineProj T) (μ.restrict (cylinder T)) (μ (stdBox F) • lineHaar T) := by
  letI : MeasurableAdd A := by
    constructor
    · intro x; exact (continuous_const.add continuous_id).measurable
    · intro x; exact (continuous_id.add continuous_const).measurable
  letI : (Measure.pi (fun w : T => localHaar w.val.maximalIdeal)).IsAddLeftInvariant :=
    Measure.pi.isAddLeftInvariant _
  letI : (volume : Measure (V → ℝ)).IsAddLeftInvariant := by
    rw [volume_pi]; exact Measure.pi.isAddLeftInvariant _
  letI : (lineHaar T).IsAddLeftInvariant := by
    unfold lineHaar
    apply Measure.prod.instIsAddLeftInvariant
  letI : SigmaFinite (lineHaar T) := by unfold lineHaar; infer_instance
  obtain ⟨hp,hf⟩ := box_positive F μ
  letI : SigmaFinite (μ (stdBox F) • lineHaar T) := by
    rw [← ENNReal.coe_toNNReal hf]
    change SigmaFinite ((μ (stdBox F)).toNNReal • lineHaar T)
    infer_instance
  have hw : (μ (stdBox F) • lineHaar T) (lineBox T) = μ (stdBox F) := by
    rw [Measure.smul_apply,smul_eq_mul,line_volume,mul_one]
  have hn : (lineBox T).Nonempty := Set.nonempty_iff_ne_empty.mpr (fun h =>
    hp (hw.symm.trans (h ▸ measure_empty)))
  refine haar_projection μ _ _ _ (line_meas T) (line_lift T)
    (lineBox T) (line_open T) hn (by rw [hw]; exact hp) (by rw [hw]; exact hf) ?_
  rw [line_preimage,hw]

end QuadraticTwists.Hilbert.Hecke
