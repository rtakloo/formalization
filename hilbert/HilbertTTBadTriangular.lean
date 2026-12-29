import HilbertTTBadMellin
import HilbertMixedIdeleSigma

/-! §26, 5848–5854 and 5961–5969. Compactness of the two singular
triangular pullbacks, including their right Weyl translates. Ratios of
quadratic expressions to the determinant recover all three coordinates
z, y and y⁻¹ on any scalar lift. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical Topology
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

def ttSingularRep (lower weyl : Bool) (z : K) (y : Kˣ) : InvertibleAt w :=
  ⟨(if lower then !![(y:K),0;z*y,1] else !![(y:K),z;0,1]) *
    (if weyl then mixed 0 else 1),by
      rw [Matrix.det_mul]
      cases lower <;> cases weyl <;> simp [mixed,Matrix.det_fin_two,y.ne_zero]⟩

theorem tt_singular_cont (lower weyl : Bool) :
    Continuous (fun p : K × Kˣ => projAt w (ttSingularRep w lower weyl p.1 p.2)) := by
  apply (continuous_quotient_mk' (s := scalarRel w)).comp
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hy : Continuous (fun p : K × Kˣ => (p.2:K)) := Units.continuous_val.comp continuous_snd
  cases lower <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;> fun_prop

def ttStripRight (weyl : Bool) (M : M₂) : M₂ :=
  M * (if weyl then -(mixed 0) else 1)

theorem tt_strip_right (lower weyl : Bool) (z : K) (y : Kˣ) (a : K) :
    ttStripRight w weyl (a • (ttSingularRep w lower weyl z y).val) =
      a • (if lower then !![(y:K),0;z*y,1] else !![(y:K),z;0,1]) := by
  have he : mixed (0:K) * -(mixed 0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mixed]
  unfold ttStripRight ttSingularRep
  rw [Matrix.smul_mul,Matrix.mul_assoc]
  cases weyl <;> simp only [if_false,if_true,Bool.false_eq_true,he,mul_one]

theorem tt_singular_compact (f : ProjectiveAt w → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) (lower weyl : Bool) :
    ∃ (Z : Set K) (Y : Set Kˣ), IsCompact Z ∧ IsCompact Y ∧
      ∀ z y, f (projAt w (ttSingularRep w lower weyl z y)) ≠ 0 → z ∈ Z ∧ y ∈ Y := by
  obtain ⟨T,hT⟩ := projective_fixed w f hf hc
  let C := ttStripRight w weyl '' T.C
  have hC : IsCompact C := T.compact.image (by
    apply continuous_matrix
    intro i j
    simp only [ttStripRight,Matrix.mul_apply,Fin.sum_univ_two]
    fun_prop)
  have hn (M : M₂) (h : M ∈ C) : M.det ≠ 0 := by
    obtain ⟨N,hN,rfl⟩ := h
    rw [ttStripRight,Matrix.det_mul]
    exact mul_ne_zero (T.invertible _ hN) (by cases weyl <;> simp [mixed,Matrix.det_fin_two])
  let g := fun M : M₂ => (if lower then M 1 0 * M 1 1 else M 0 1 * M 0 0) / M.det
  let b := fun M : M₂ => (M 0 0 ^ 2 / M.det,M 1 1 ^ 2 / M.det)
  have hd : Continuous (fun M : M₂ => M.det) := by simp only [Matrix.det_fin_two]; fun_prop
  have hg : ContinuousOn g C := by
    apply ContinuousOn.div _ hd.continuousOn hn
    cases lower <;> simp <;> fun_prop
  have hb : ContinuousOn b C := by
    apply ContinuousOn.prodMk
    · apply ContinuousOn.div _ hd.continuousOn hn; fun_prop
    · apply ContinuousOn.div _ hd.continuousOn hn; fun_prop
  refine ⟨_,_,hC.image_of_continuousOn hg,
    (mixed_units_closed (M:=K)).isCompact_preimage (hC.image_of_continuousOn hb),?_⟩
  intro z y hy
  obtain ⟨a,ha⟩ := (hT _).2 hy
  have hne : a ≠ 0 := by
    intro h
    exact T.invertible _ ha (by simp [h])
  let M := ttStripRight w weyl (a • (ttSingularRep w lower weyl z y).val)
  have hm : M ∈ C := ⟨_,ha,rfl⟩
  refine ⟨⟨M,hm,?_⟩,⟨M,hm,?_⟩⟩
  · unfold g M
    rw [tt_strip_right]
    cases lower <;> simp [Matrix.det_fin_two] <;> field_simp [y.ne_zero] <;> ring
  · unfold b M
    rw [tt_strip_right]
    cases lower <;> simp [Matrix.det_fin_two,Units.val_inv_eq_inv_val] <;>
      constructor <;> field_simp [y.ne_zero] <;> ring

def ttSingularAverage (ν : Measure Kˣ) (f : ProjectiveAt w → ℂ) (lower weyl : Bool)
    (z : K) : ℂ := ∫ y, f (projAt w (ttSingularRep w lower weyl z y)) ∂ν

theorem tt_singular_average (ν : Measure (fieldAt w)ˣ) [ν.IsHaarMeasure]
    (f : ProjectiveAt w → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f)
    (lower weyl : Bool) :
    (∀ z, Integrable (fun y => f (projAt w (ttSingularRep w lower weyl z y))) ν) ∧
    IsLocallyConstant (ttSingularAverage w ν f lower weyl) ∧
    HasCompactSupport (ttSingularAverage w ν f lower weyl) := by
  obtain ⟨Z,Y,hZ,hY,hs⟩ := tt_singular_compact w f hf.continuous hc lower weyl
  let g := fun p : K × Kˣ => f (projAt w (ttSingularRep w lower weyl p.1 p.2))
  have hg : IsLocallyConstant g := hf.comp_continuous (tt_singular_cont w lower weyl)
  have h0 (y : Kˣ) (hy : y ∉ Y) (z : K) : g (z,y) = 0 :=
    by_contra fun h => hy (hs z y h).2
  refine ⟨?_,?_,?_⟩
  · intro z
    have h : Continuous (fun y : Kˣ => g (z,y)) :=
      hg.continuous.comp (continuous_const.prodMk continuous_id)
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.intro hY (fun y hy => h0 y hy z))
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    let A := {p : K × Kˣ | g p = g (z,p.2)}
    have ha : IsOpen A := by
      have h := hg.comp_continuous (show Continuous (fun p : K × Kˣ => (z,p.2)) from
        continuous_const.prodMk continuous_snd)
      simpa only [A,Pi.sub_apply,Function.comp_apply,sub_eq_zero] using (hg.sub h).isOpen_fiber 0
    have hsub : ({z}:Set K) ×ˢ Y ⊆ A := by
      rintro ⟨x,y⟩ ⟨hx,_⟩
      change x = z at hx
      subst x
      exact rfl
    obtain ⟨U,V,hu,_,hz,hy,hA⟩ := generalized_tube_lemma isCompact_singleton hY ha hsub
    filter_upwards [hu.mem_nhds (Set.singleton_subset_iff.mp hz)] with x hx
    change (∫ y, g (x,y) ∂ν) = ∫ y, g (z,y) ∂ν
    exact integral_congr_ae (Eventually.of_forall fun y => by
      by_cases h : y ∈ Y
      · exact hA (a:=(x,y)) ⟨hx,hy h⟩
      exact (h0 y h x).trans (h0 y h z).symm)
  · apply HasCompactSupport.intro hZ
    intro z hz
    have he (y : Kˣ) : g (z,y) = 0 := by_contra fun h => hz (hs z y h).1
    change (∫ y, g (z,y) ∂ν) = 0
    simp [he]

def ttSingularDiagonal (ν : Measure Kˣ) (f : ProjectiveAt w → ℂ) (weyl : Bool) : ℂ :=
  ∫ y : Kˣ, f (projAt w ⟨diagAt w y * (if weyl then mixed 0 else 1),by
    rw [Matrix.det_mul]
    cases weyl <;> simp [diagAt,mixed,Matrix.det_fin_two,y.ne_zero]⟩) ∂ν

theorem tt_singular_zero (ν : Measure Kˣ) (f : ProjectiveAt w → ℂ) (lower weyl : Bool) :
    ttSingularAverage w ν f lower weyl 0 = ttSingularDiagonal w ν f weyl := by
  unfold ttSingularAverage ttSingularDiagonal
  apply integral_congr_ae
  filter_upwards with y
  apply congrArg f
  apply congrArg (projAt w)
  apply Subtype.ext
  cases lower <;> simp [ttSingularRep,diagAt]

local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "d" => localExponent (differentIdeal ℤ (𝓞 F))
theorem tt_bad_triangular (ν : Measure (fieldAt w)ˣ) [ν.IsHaarMeasure]
    {τ : fieldAt w → ℂ} {n : ℕ} (L : TracePlace w τ n) (lower weyl : Bool) :
    let J := ttSingularAverage w ν (placeTest w L) lower weyl
    IsLocallyConstant J ∧ HasCompactSupport J ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : Measure (fieldAt w)ˣ) [ρ.IsHaarMeasure],
      ρ (Units.val ⁻¹' unitShell w) = 1 →
      AnalyticAt ℂ (ttBadFactor w (ρ.map Units.val) J) 0 ∧
      ttBadFactor w (ρ.map Units.val) J 0 =
        (Real.sqrt (q^(d w)) : ℂ) * ttSingularDiagonal w ν (placeTest w L) weyl ∧
      ‖deriv (ttBadFactor w (ρ.map Units.val) J) 0‖ ≤ C := by
  intro J
  have hl : IsLocallyConstant (placeTest w L) :=
    L.B.smooth.1.comp_continuous (placeHomeo w L).continuous
  obtain ⟨_,hf,hc⟩ := tt_singular_average w ν _ hl (place_regular w L).2 lower weyl
  obtain ⟨C,hC,h⟩ := tt_bad_normalized w J hf hc
  refine ⟨hf,hc,C,hC,?_⟩
  intro ρ _ hm
  obtain ⟨ha,hv,hd⟩ := h ρ hm
  rw [show J 0 = _ from tt_singular_zero w ν (placeTest w L) lower weyl] at hv
  exact ⟨ha,hv,hd⟩

end QuadraticTwists.Hilbert.Hecke
