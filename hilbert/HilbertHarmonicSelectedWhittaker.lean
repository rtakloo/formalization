import HilbertHarmonicRightNorm

/-! §24, v1 lines 5418–5436. Compare the actual Whittaker expansion
of one vector with its selected factors, placing the coefficient on
any chosen real component. The completed norm input concerns only
the original factors of this vector. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel
  localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
variable (E : Finset (FinitePlace F)) (α : ℕ → ι → FinitePlace F → ℂˣ)
    (k : ℕ) (i : ι) (pol : FinitePlace F → ℂ → ℂ)
local notation "D" => harmonicMVFactor E α k i pol

omit [Countable F] [IsTotallyReal F] in
/-- The self-dual product survives refactorization. Nonvanishing also
excludes zeros of the exceptional polynomials at the evaluation points. -/
theorem harmonic_selected_product
    (μ : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (T : Finset P) (sub : E ⊆ T)
    (U W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (Z Y : V → RealPGL → ℂ)
    (tail : ∀ᶠ w in cofinite, MixedSphericalTable w (U w) (α k i w))
    (table : ∀ w ∉ T, MixedSphericalTable w (W w) (α k i w))
    (B : V → ℂ)
    (arch : (∏ v, (↑(∫ a : ℝˣ, ‖Z v (mellinDiag a.val a.ne_zero)‖^2
      ∂mixedRealUnitsMeasure) : ℂ) / B v) ≠ 0)
    (fin : (∏' w, adjointSelectedRatio w (U w) (D w) (μ w)) ≠ 0)
    (same : ∀ (r : FinitePGL F) (s : V → RealPGL),
      (∏ᶠ w, U w (r w)) * (∏ v, Z v (s v)) = (∏ᶠ w, W w (r w)) * ∏ v, Y v (s v)) :
    (∀ w ∈ E, harmonicDenAtOne pol w ≠ 0) ∧
    (∃ z : TraceGroup F, (∏ᶠ w, U w (z.1 w)) * (∏ v, Z v (z.2 v)) ≠ 0) ∧
    (∏ v, (↑(∫ a : ℝˣ, ‖Z v (mellinDiag a.val a.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) / B v) *
      (∏' w, adjointSelectedRatio w (U w) (D w) (μ w)) =
    (∏ v, (↑(∫ a : ℝˣ, ‖Y v (mellinDiag a.val a.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) / B v) *
      (∏' w, adjointSelectedRatio w (W w) (D w) (μ w)) := by
  choose ν hν mass using fun w : P => mixed_local_haar_exists w
  letI : ∀ w, (ν w).IsHaarMeasure := hν
  let S := T ∪ (Filter.eventually_cofinite.mp tail).toFinset
  have inc : E ⊆ S := subset_trans sub subset_union_left
  have good (w) (hw : w ∉ S) : MixedSphericalTable w (U w) (α k i w) :=
    Classical.byContradiction fun h => hw (mem_union_right _
      ((Filter.eventually_cofinite.mp tail).mem_toFinset.mpr h))
  have hs := harmonic_spherical_product E α k i pol ν mass unit U S inc good
  rw [harmonic_unit_product μ ν mass hμ U (D) _ hs] at fin
  have ne := right_ne_zero_of_mul fin
  have nz : (∏' w, adjointSelectedRatio w (U w) (D w) (ν w)) ≠ 0 := hs.tprod_eq.trans_ne ne
  obtain ⟨z,hz⟩ := harmonic_norm_evaluation E α k i pol ν mass unit U Z tail B arch nz
  refine ⟨?_,⟨z,hz⟩,?_⟩
  · intro w hw zero
    apply prod_ne_zero_iff.mp ne w (inc hw)
    have h : D w = 0 := by
      simp only [harmonicMVFactor,if_pos hw]
      exact inv_eq_zero.mpr zero
    simp [adjointSelectedRatio,h]
  have hx : {w | z.1 w ∉ unitAt w}.Finite := z.1.2
  let J := S ∪ hx.toFinset
  have sj : S ⊆ J := subset_union_left
  have tj : T ⊆ J := subset_trans subset_union_left sj
  have ej : E ⊆ J := subset_trans inc sj
  have hu := fun w (h : w ∉ J) => good w (mt (@sj w) h)
  have hw := fun w (h : w ∉ J) => table w (mt (@tj w) h)
  have he := harmonic_whittaker_product J U W Z Y (α k i) hu hw z.1
    (fun w h => Classical.byContradiction fun e => h (mem_union_right _ (hx.mem_toFinset.mpr e)))
    z.2 hz same ν (D) B
  have hu' := harmonic_spherical_product E α k i pol ν mass unit U J ej hu
  have hw' := harmonic_spherical_product E α k i pol ν mass unit W J ej hw
  rw [harmonic_unit_product μ ν mass hμ U (D) _ hu',
    harmonic_unit_product μ ν mass hμ W (D) _ hw']
  exact (mul_left_comm _ _ _).trans
    ((congrArg (fun a : ℂ => (↑((Real.sqrt (absDiscWW F))⁻¹) : ℂ) * a) he).trans
      (mul_left_comm _ _ _))

/-- Apply the completed Michel–Venkatesh formula to just the given
vector with its genuine factors U,Z. The selected factors W,R need
only describe the same Whittaker function. The deletion set stays E
even when T contains additional shell places. -/
theorem harmonic_selected_whittaker (h : V → ℕ) (hh : ∀ v, 2 ≤ h v)
    (T : Finset P) (sub : E ⊆ T)
    (L : ∀ w ∈ T, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ T), (L w hw).D.Ω)
    (g : ∀ w : P, w ∉ E → AdjointGoodData w)
    (agree : ∀ w hw, (g w hw).α = α k i w)
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (φ : TraceQuotient F → ℂ) (cont : Continuous φ)
    (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (fac : adjointEndpointFactors T L σ ξ s φ (fun v => 2*h v-1) (α k i) W R)
    (η₀ η₁ : Measure (TraceGroup F)) [η₀.IsHaarMeasure] [η₁.IsHaarMeasure]
    (norm : (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) = 1)
    (m : V → Measure ℝˣ) [∀ v, (m v).IsHaarMeasure]
    (μ : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (U : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (Z : V → RealPGL → ℂ)
    (tail : ∀ᶠ w in cofinite, MixedSphericalTable w (U w) (α k i w))
    (expand : ∀ z : TraceGroup F, whittakerAxis ψ ξ s φ z =
      (∏ᶠ w, U w (z.1 w)) * ∏ v, Z v (z.2 v))
    (Λ : ℂ)
    (mv : (↑(∫ u, ‖φ u‖^2 ∂leftVolume Γ η₁) : ℂ) =
      2 * ↑(adjointCompleteTwo F) * ↑(Real.sqrt (absDiscWW F)) * Λ *
      (∏ v, (↑(∫ y : ℝˣ, ‖Z v (mellinDiag y.val y.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) /
        ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*h v : ℕ))))) *
      (∏' w, adjointSelectedRatio w (U w) (D w) (μ w)) /
      harmonicPoleValue (harmonicCompletedGerm F))
    (j : V) :
    ttLineCoefficient T L ξ s φ ≠ 0 ∧
    adjointEndpointCompleted E T L g ξ s φ (fun v => 2*h v-1) η₁ (idealClassResidue F) m μ j
      (Λ / adjointGammaFactor (fun v => 2*h v-1+1) 1 * ∏ w ∈ E, harmonicDenAtOne pol w)
      (fun w => (harmonicDenAtOne pol w)⁻¹) W R := by
  let ρ := ttLineCoefficient T L ξ s φ
  let Y := fun (v : V) (t : RealPGL) => (if v = j then ρ else 1) * R v t
  have same (r : FinitePGL F) (a : V → RealPGL) :
      (∏ᶠ w, U w (r w)) * (∏ v, Z v (a v)) = (∏ᶠ w, W w (r w)) * ∏ v, Y v (a v) := by
    have one : (∏ v : V, if v = j then ρ else 1) = ρ := by simp
    refine (expand (r,a)).symm.trans ((fac.1 (r,a)).trans ?_)
    simp only [Y,prod_mul_distrib,one]
    exact mul_left_comm _ _ _
  have unit (w : P) (hw : w ∉ E) : ‖(α k i w : ℂ)‖ = 1 := by
    rw [← agree w hw]
    exact (g w hw).ha
  have hp := leftVolume_preserving Γ η₁
  have pull := integral_map (μ:=η₁.restrict (leftDomain Γ)) hp.measurable.aemeasurable
    (cont.norm.pow 2).aestronglyMeasurable
  rw [hp.map_eq] at pull
  rw [pull] at mv
  have nz : (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) ≠ 0 := by
    rw [adjoint_haar_domain η₀ η₁,norm,mul_one]
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure η₁ η₀).ne'
  have num {a b : ℂ} (hn : a / b ≠ 0) : a ≠ 0 := fun e => hn (by rw [e,zero_div])
  obtain ⟨left,fin⟩ := mul_ne_zero_iff.mp (num (mv.symm.trans_ne (Complex.ofReal_ne_zero.mpr nz)))
  have arch := (mul_ne_zero_iff.mp left).2
  obtain ⟨den,⟨z,hz⟩,eq⟩ := harmonic_selected_product E α k i pol μ hμ unit T sub U W Z Y
    tail fac.2.2.2 (fun v => (Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
      (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*h v : ℕ)))) arch fin same
  refine ⟨?_,?_⟩
  · intro zero
    apply hz
    rw [← expand z,fac.1,zero,zero_mul]
  have loc : adjointSelectedValue E g (fun w => (harmonicDenAtOne pol w)⁻¹) = D := by
    funext w
    by_cases hw : w ∈ E
    · simp only [adjointSelectedValue,harmonicMVFactor,if_pos hw,harmonicDenAtOne]
    rw [adjointSelectedValue,if_neg hw,adjoint_norm_local_value E g _ w hw]
    simp only [harmonicMVFactor,if_neg hw,adjointQ,Complex.ofReal_natCast,agree,mul_inv,inv_pow]
    ac_rfl
  have cancel :
      (Λ / adjointGammaFactor (fun v => 2*h v-1+1) 1 * ∏ w ∈ E, harmonicDenAtOne pol w) *
      (∏ w ∈ E, (harmonicDenAtOne pol w)⁻¹) *
      adjointGammaFactor (fun v => 2*h v-1+1) 1 = Λ := by
    rw [prod_inv_distrib,mul_assoc _ (∏ w ∈ E, harmonicDenAtOne pol w),
      mul_inv_cancel₀ (prod_ne_zero_iff.mpr den),mul_one,
      div_mul_cancel₀ _ (adjoint_arch_pole (fun v => 2*h v-1)).2]
  have sh (v : V) : 1 + (↑(2*h v-1+1:ℕ) : ℂ) - 1 = ↑(2*h v:ℕ) := by
    rw [show 2*h v-1+1 = 2*h v from by have := hh v; omega]
    ring
  have realEq (v : V) : m v = mixedRealUnitsMeasure := mixed_real_unit_window_unique _ (hm v)
  obtain ⟨mz,pz,zeta⟩ := harmonic_completed_germ F
  have res : harmonicPoleValue (harmonicCompletedGerm F) = (idealClassResidue F : ℂ) :=
    harmonic_zeta_normalization _ mz pz zeta
  rw [res,mul_assoc (2 * (↑(adjointCompleteTwo F) : ℂ) * ↑(Real.sqrt (absDiscWW F)) * Λ),eq] at mv
  unfold adjointEndpointCompleted
  rw [cancel,loc,(adjoint_complete_two F).2]
  simp only [realEq,sh,one_add_one_eq_two]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    mul_assoc (2 * (↑(adjointCompleteTwo F) : ℂ) * ↑(Real.sqrt (absDiscWW F)) * Λ)]
  exact mv

end QuadraticTwists.Hilbert.Hecke
