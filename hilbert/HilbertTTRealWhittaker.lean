import HilbertTTLocalProduct
import HilbertMixedRealFourier
import HilbertRealFourierOne
import HilbertRealRotation

/-! §24, v1 lines 5438–5440. Normalize the real Whittaker functional
by the Fourier integral of the lowest matrix coefficient. The input
coefficient uses the Knightly–Li conventions of HilbertRealCoefficient.
The transform for the projector has to be conjugated here. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Filter Topology NumberField
open scoped Classical InnerProductSpace ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 200000

section Real
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {μ : Measure RealPGL} {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X}
    (H : LowestInput μ n ρ v)
local notation "N" => fun b : ℝ => realClass (axisUnit b)

def ttRealIntegrand (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (v z : X) (b : ℝ) : ℂ :=
  conj (charOne b) * ⟪v,ρ (N b) z⟫_ℂ

def ttRealScale (n : ℕ) : ℂ :=
  (realDegree n:ℂ) / (↑(projMass n * Real.exp (-2*Real.pi)) : ℂ)

def ttRealW (n : ℕ) (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (v : X) (g : RealPGL) : ℂ :=
  ttRealScale n * ∫ b : ℝ, ttRealIntegrand ρ v (ρ g v) b

include H
theorem tt_real_projector_axis (y : ℝ) (hy : y ≠ 0) (b : ℝ) :
    (realDegree n:ℂ) * ttRealIntegrand ρ v (ρ (mellinDiag y hy) v) b =
      conj (charOne b * realProjector n (mixedMatrix y none b)) := by
  have eq : realTestPGL n H.even (N b * mellinDiag y hy) =
      realProjector n (mixedMatrix y none b) := by
    dsimp only [mellinDiag]
    rw [← map_mul,realTest_lift]
    have e : (axisUnit b * detUnit (K:=ℝ) ⟨!![y,0;0,1],by simp [Matrix.det_fin_two,hy]⟩).val =
        !![y,b;0,1] := by
      change !![(1:ℝ),b;0,1] * !![y,0;0,1] = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    rw [e,mixed_real_identity]
    split
    · rename_i hp
      rw [← upper_profile_eq n hp,neg_neg]
    · rename_i hn
      simp [realProjector,Matrix.det_fin_two,hn]
  rw [← eq,lowest_projector H,map_mul,map_mul,conj_ofReal,starRingEnd_self_apply,
    ttRealIntegrand,← H.rep,lowestCoeff,mul_left_comm]

theorem tt_real_profile (y : ℝ) (hy : y ≠ 0) :
    ttRealW n ρ v (mellinDiag y hy) = lowestWhittaker ((n+1)/2) y := by
  have hd := H.weight
  have hn : 0 < n := by omega
  have hm : 0 < projMass n := by unfold projMass; positivity
  rw [ttRealW,ttRealScale,div_mul_eq_mul_div,← integral_const_mul]
  simp_rw [tt_real_projector_axis H y hy]
  rw [integral_conj,mixed_real_fourier n (mixed_fourier_law real_fourier_one n (by omega)) H.even,
    mixedRealValue,lowestWhittaker]
  split
  · rw [conj_ofReal,← ofReal_div,mul_div_cancel_left₀ _ (by positivity : projMass n * Real.exp (-2*Real.pi) ≠ 0)]
    simp only [neg_mul]
  · simp

theorem tt_real_rotate (g : RealPGL) (θ : ℝ) :
    ttRealW n ρ v (g * realClass (klRotation θ)) =
      exp (θ*I)^(n+1) * ttRealW n ρ v g := by
  unfold ttRealW ttRealIntegrand
  rw [H.rep,lowest_rotation_vector H θ,map_smul]
  simp_rw [map_smul,inner_smul_right,mul_left_comm (conj (charOne _)) (exp (θ*I)^(n+1)) _]
  rw [integral_const_mul,mul_left_comm]

theorem tt_real_translate (z : X) (t : ℝ) :
    (∫ b : ℝ, ttRealIntegrand ρ v (ρ (N t) z) b) =
      charOne t * ∫ b : ℝ, ttRealIntegrand ρ v z b := by
  rw [← integral_add_right_eq_self (ttRealIntegrand ρ v z) t,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  have ht : charOne t * conj (charOne t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [charOne,freq,Complex.norm_exp]
  have he : charOne (b+t) = charOne b * charOne t := by
    simp [charOne,mul_add,add_mul,exp_add]
  simp only [ttRealIntegrand,← H.rep,axisUnit_add,map_mul,he]
  linear_combination -(conj (charOne b) * ⟪v,ρ (N b * N t) z⟫_ℂ) * ht

theorem tt_real_trunc (k : ℕ) :
    ∃ L : X →L[ℂ] ℂ, ∀ z, L z =
      ∫ b in Set.Icc (-(k:ℝ)) k, ttRealIntegrand ρ v z b := by
  let S := Set.Icc (-(k:ℝ)) k
  have h : IsCompact S := isCompact_Icc
  have hi (z : X) : IntegrableOn (ttRealIntegrand ρ v z) S := by
    apply ContinuousOn.integrableOn_compact h
    apply Continuous.continuousOn
    have hc : Continuous (N) := QuotientGroup.continuous_mk.comp axisUnit_cont
    exact (Complex.continuous_conj.comp (show Continuous charOne by unfold charOne; fun_prop)).mul
      (continuous_const.inner ((H.cont z).comp hc))
  let L : X →ₗ[ℂ] ℂ := {
    toFun := fun z => ∫ b in S, ttRealIntegrand ρ v z b
    map_add' := by
      intro z w
      rw [← integral_add (hi z) (hi w)]
      simp only [ttRealIntegrand,map_add,inner_add_right,mul_add]
    map_smul' := by
      intro a z
      simp only [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with b
      simp only [ttRealIntegrand,map_smul,inner_smul_right]
      ring }
  suffices hb : ∀ z, ‖L z‖ ≤ volume.real S * ‖z‖ from
    ⟨L.mkContinuous _ hb,fun _ => rfl⟩
  intro z
  rw [mul_comm]
  refine norm_setIntegral_le_of_norm_le_const h.measure_lt_top ?_
  intro b _
  rw [ttRealIntegrand,norm_mul,RCLike.norm_conj]
  have hc : ‖charOne b‖ = 1 := by simp [charOne,freq,Complex.norm_exp]
  rw [hc,one_mul]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [H.unit,one_mul,LinearIsometryEquiv.norm_map])

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] [UniformSpace Z]
    [IsUniformAddGroup Z] [ContinuousSMul ℂ Z] [BaireSpace Z]
    (T : Z →ₗ[ℂ] X) (ht : Continuous T)
    (hi : ∀ z, Integrable (ttRealIntegrand ρ v (T z)))

include ht hi in
theorem tt_real_form :
    ∃ L : Z →L[ℂ] ℂ, ∀ z, L z = ttRealScale n * ∫ b : ℝ, ttRealIntegrand ρ v (T z) b := by
  choose L hL using tt_real_trunc H
  let D : Z →L[ℂ] X := ⟨T,ht⟩
  let f := fun z => ∫ b : ℝ, ttRealIntegrand ρ v (T z) b
  have hf : Tendsto (fun k z => ((L k).comp D) z) atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro z
    simp only [ContinuousLinearMap.comp_apply,hL]
    let S := fun k : ℕ => Set.Icc (-(k:ℝ)) k
    have hs : Monotone S := fun _ _ h => Set.Icc_subset_Icc (neg_le_neg (by exact_mod_cast h))
      (by exact_mod_cast h)
    have he : ⋃ k, S k = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨k,hk⟩ := exists_nat_gt |x|
      exact Set.mem_iUnion.mpr ⟨k,abs_le.mp hk.le⟩
    have ha : IntegrableOn (ttRealIntegrand ρ v (T z)) (⋃ k, S k) := by
      rw [he,integrableOn_univ]
      exact hi z
    have hb := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hs ha
    rw [he,setIntegral_univ] at hb
    exact hb
  let A : Z →L[ℂ] ℂ := (norm_withSeminorms ℂ ℂ).continuousLinearMapOfTendsto (σ₁₂:=RingHom.id ℂ) (f:=f)
    (fun k => (L k).comp D) hf
  exact ⟨ttRealScale n • A,fun _ => rfl⟩
end Real
section Realization
attribute [local instance] finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff
  finiteGroupCompact finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable
  traceQuotientHausdorff traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right
  trace_product_haar localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
    (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
    (j : InfinitePlace F) {h : ℕ}
local notation "Ω" => traceVolume (finitePGLHaar F) η
local notation "N" => fun b : ℝ => realClass (axisUnit b)
local notation "act" => continuousRight (finitePGLHaar F) η
local notation "ins" => fun g : RealPGL => ((1,Pi.mulSingle j g) : TraceGroup F)

/-- Local uniqueness is used in the rank-at-most-one form, without
designating any functional. Nonvanishing on the prescribed vector is
proved by the transform. -/
theorem tt_real_realization (D : RealVector (η j) (2*h-1))
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [UniformSpace Z] [IsUniformAddGroup Z]
    [ContinuousSMul ℂ Z] [BaireSpace Z] [FirstCountableTopology Z]
    (σ : RealPGL →* Module.End ℂ Z) (e : Z)
    (T : Z →ₗ[ℂ] D.X) (ht : Continuous T) (he : T e = D.v)
    (eq : ∀ g z, T (σ g z) = D.ρ g (T z))
    (hi : ∀ z, Integrable (ttRealIntegrand D.ρ D.v (T z)))
    (J : Z →ₗ[ℂ] continuousClasses Ω) (hj : Continuous J)
    (inter : ∀ g z, J (σ g z) = act (ins g) (J z))
    (uniq : ∀ d f : Z →L[ℂ] ℂ,
      (∀ b z, d (σ (N b) z) = charOne b * d z) →
      (∀ b z, f (σ (N b) z) = charOne b * f z) →
      ∀ z w, d z * f w = d w * f z) :
    ∃ W : RealPGL → ℂ, TTPlaceRealization η ins (fun b : ℝ => localClass (axisUnit b))
      charOne (J e).val W ∧
      (∀ y hy, W (mellinDiag y hy) = lowestWhittaker h y) ∧
      (∀ g θ, W (g * realClass (klRotation θ)) = exp (θ*I)^(2*h) * W g) := by
  have hw := D.data.weight
  have hn : 2*h-1+1 = 2*h := by omega
  obtain ⟨L,hL⟩ := tt_real_form D.data T ht hi
  let W := ttRealW (2*h-1) D.ρ D.v
  have ha (b z) : L (σ (N b) z) = charOne b * L z := by
    rw [hL,hL,eq,tt_real_translate D.data,mul_left_comm]
  have hv (g) : W g = L (σ g e) := by rw [hL,eq,he]; rfl
  have hp (y hy) : W (mellinDiag y hy) = lowestWhittaker h y := by
    unfold W
    rw [tt_real_profile D.data,show (2*h-1+1)/2 = h by omega]
  have hz : L e ≠ 0 := by
    have t := hp 1 one_ne_zero
    rw [mellinDiag_one,hv,map_one,Module.End.one_apply,lowest_whittaker_one] at t
    rw [t]
    exact ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  refine ⟨W,?_,hp,fun g θ => ?_⟩
  · refine ⟨Z,_,_,σ,e,L.toLinearMap,J,rfl,inter,hv,ha,
      Or.inr ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hj,L.continuous,?_⟩⟩
    intro d hd hd'
    refine ⟨d e / L e,?_⟩
    apply LinearMap.ext
    intro z
    change d z = d e / L e * L z
    rw [div_mul_eq_mul_div,eq_div_iff hz]
    exact uniq ⟨d,hd⟩ L hd' ha z e
  · unfold W
    rw [tt_real_rotate D.data,hn]

end Realization
end QuadraticTwists.Hilbert.Hecke
