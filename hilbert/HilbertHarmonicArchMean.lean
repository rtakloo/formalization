import HilbertHarmonicArchSmoothing
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-! §24, v1 lines 5512–5519. Compact averaging of normalized
holomorphic orbits at infinity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Complex Set
open scoped Classical InnerProductSpace Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable
  traceQuotientHausdorff traceQuotientOpens trace_product_haar trace_product_right
  traceVolume_finite traceVolume_openPos

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

theorem harmonic_disk_mean (G : ℂ → X) (hd : DifferentiableOn ℂ G harmonicUpper)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ((2 * Real.pi : ℂ)⁻¹ • ∫ θ in (0:ℝ)..2*Real.pi, G (circleMap 0 r θ)) = G 0 := by
  have h : DifferentiableOn ℂ G (Metric.closedBall 0 r) := by
    apply hd.mono
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    change 0 < 1 + z.im
    linarith [(abs_le.mp (abs_im_le_norm z)).1]
  have hc := h.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
  have he (θ : ℝ) : deriv (circleMap 0 r) θ •
      ((circleMap 0 r θ - 0)⁻¹ • G (circleMap 0 r θ)) = I • G (circleMap 0 r θ) := by
    rw [deriv_circleMap,sub_zero,smul_smul,mul_comm _ I,mul_assoc,
      mul_inv_cancel₀ (circleMap_ne_center hr.ne'),mul_one]
  simp only [circleIntegral,he,intervalIntegral.integral_smul,mul_comm _ I,mul_smul] at hc
  have ht := smul_right_injective X I_ne_zero hc
  have hp : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [ht,← mul_smul,← mul_smul,mul_assoc,inv_mul_cancel₀ hp,one_smul]

theorem harmonic_affine_origin : harmonicAffine 0 = 1 := by
  rw [harmonicAffine,dif_pos (by simp)]
  convert map_one realClass using 2
  apply Units.ext
  change harmonicAffineMat 0 = (1 : RealMat)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [harmonicAffineMat]

def harmonicPolarWeight (n : ℕ) (β : ℝ) (s : ℂ) :=
  ((Real.sqrt (1+s.im):ℂ)^(n+1))⁻¹ * (exp (β*I)^(n+1))⁻¹

def harmonicPolarPoint (β : ℝ) (s : ℂ) :=
  (harmonicAffine s)⁻¹ * realClass (klRotation β)

theorem harmonic_polar_mean (n : ℕ) (ρ : RealPGL → X ≃ₗᵢ[ℂ] X)
    (rep : ∀ g b x, ρ (g*b) x = ρ g (ρ b x)) (v : X)
    (rot : ∀ β : ℝ, ρ (realClass (klRotation β)) v = exp (β*I)^(n+1) • v)
    (hol : DifferentiableOn ℂ (harmonicHolOrbit n ρ v) harmonicUpper)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (β : ℝ) :
    ((2 * Real.pi : ℂ)⁻¹ • ∫ θ in (0:ℝ)..2*Real.pi,
      harmonicPolarWeight n β (circleMap 0 r θ) •
        ρ (harmonicPolarPoint β (circleMap 0 r θ)) v) = v := by
  have hid : ρ 1 v = v := (ρ 1).injective (by rw [← rep,one_mul])
  have he (s : ℂ) : harmonicPolarWeight n β s • ρ (harmonicPolarPoint β s) v =
      harmonicHolOrbit n ρ v s := by
    rw [harmonicPolarWeight,harmonicPolarPoint,rep,rot,map_smul,smul_smul,mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (exp_ne_zero _)),mul_one,harmonicHolOrbit]
  simp only [he,harmonic_disk_mean _ hol hr hr']
  simp [harmonicHolOrbit,harmonic_affine_origin,hid]


/-- A change of variables in a local polar Iwasawa patch. The radius and
rotation have a joint probability law, the disk argument is uniform.
The identity concerns arbitrary continuous tests, independent of the orbit. -/
def harmonicPolarChart (μ : Measure RealPGL) (n : ℕ) (b : RealPGL → ℂ)
    (P : Measure (ℝ × ℝ)) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop :=
  ∀ G : RealPGL → Y, Continuous G →
    (∫ g, b g • G g ∂μ) =
      ∫ p, (2 * Real.pi : ℂ)⁻¹ • (∫ θ in (0:ℝ)..2*Real.pi,
        harmonicPolarWeight n p.2 (circleMap 0 p.1 θ) •
          G (harmonicPolarPoint p.2 (circleMap 0 p.1 θ))) ∂P

theorem harmonic_polar_recover (μ : Measure RealPGL) (n : ℕ) (b : RealPGL → ℂ)
    (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]
    (sub : ∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < 1)
    (chart : harmonicPolarChart μ n b P X)
    (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (rep : ∀ g t x, ρ (g*t) x = ρ g (ρ t x))
    (v : X) (hc : Continuous fun g => ρ g v)
    (rot : ∀ β : ℝ, ρ (realClass (klRotation β)) v = exp (β*I)^(n+1) • v)
    (hol : DifferentiableOn ℂ (harmonicHolOrbit n ρ v) harmonicUpper) :
    (∫ g, b g • ρ g v ∂μ) = v := by
  rw [chart _ hc]
  refine Eq.trans (integral_congr_ae ?_) (integral_const (μ:=P) v |>.trans (by simp))
  filter_upwards [sub] with p hp
  exact harmonic_polar_mean n ρ rep v rot hol hp.1 hp.2 p.2

theorem harmonic_mean_aux (μ : Measure RealPGL) [μ.IsHaarMeasure] :
    ∃ c : RealPGL → ℂ, Integrable c μ ∧ (∫ t, c t ∂μ) = 1 := by
  obtain ⟨K,hk,ho,_⟩ := exists_compact_subset isOpen_univ (mem_univ (1 : RealPGL))
  have h : 0 < μ.real K := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.mp ho)).ne'
    (hk.measure_lt_top (μ:=μ)).ne
  refine ⟨K.indicator (fun _ => (μ.real K : ℂ)⁻¹), ?_, ?_⟩
  · rw [integrable_indicator_iff hk.measurableSet]
    exact continuous_const.continuousOn.integrableOn_compact hk
  rw [integral_indicator hk.measurableSet,setIntegral_const,Complex.real_smul,
    mul_inv_cancel₀ (ofReal_ne_zero.mpr h.ne')]
end

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "A" => InfinitePlace F → RealPGL
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_fiber_compare {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (j : InfinitePlace F) (G G' : A → X)
    (hi : Integrable G (Measure.pi ν)) (hi' : Integrable G' (Measure.pi ν))
    (eq : ∀ a : A, (∫ t, G (Function.update a j t) ∂ν j) =
      ∫ t, G' (Function.update a j t) ∂ν j) :
    (∫ a, G a ∂Measure.pi ν) = ∫ a, G' a ∂Measure.pi ν := by
  let J := {k : InfinitePlace F // k = j}
  letI : Unique J := ⟨⟨⟨j,rfl⟩⟩,fun k => Subtype.ext k.property⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : InfinitePlace F => RealPGL) (fun k => k = j)
  have hp := (measurePreserving_piEquivPiSubtypeProd
    (α:=fun _ : InfinitePlace F => RealPGL) ν (fun k => k = j)).symm
  letI : Fintype J := Subtype.fintype (fun k : InfinitePlace F => k = j)
  have hq := (measurePreserving_piUnique (X:=fun _ : J => RealPGL)
    (fun k => ν k.val)).symm
  have ht := (hp.integrable_comp_emb e.symm.measurableEmbedding (g:=G)).mpr hi
  have ht' := (hp.integrable_comp_emb e.symm.measurableEmbedding (g:=G')).mpr hi'
  refine (hp.integral_comp' G).symm.trans ((integral_prod_symm _ ht).trans ?_)
  refine Eq.trans ?_ ((integral_prod_symm _ ht').symm.trans (hp.integral_comp' G'))
  apply integral_congr_ae
  filter_upwards with y
  rw [← hq.integral_comp', ← hq.integral_comp']
  let d := MeasurableEquiv.piUnique (fun _ : J => RealPGL)
  have he (t) : e.symm (d.symm t,y) = Function.update (e.symm (1,y)) j t := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · funext k
      change d.symm t k = Function.update (e.symm (1,y)) j t k.val
      have hd : d.symm t = fun _ => t := by
        apply d.injective
        rw [d.apply_symm_apply]
        rfl
      rw [hd,k.property,Function.update_self]
    funext k
    change y k = Function.update (e.symm (1,y)) j t k.val
    rw [Function.update_of_ne k.property]
    exact congrArg (fun p => p.2 k) (e.apply_symm_apply (1,y)).symm
  change (∫ t, G (e.symm (d.symm t,y)) ∂ν j) = ∫ t, G' (e.symm (d.symm t,y)) ∂ν j
  simp only [he,eq]

theorem harmonic_product_mean (z : H) (b : InfinitePlace F → RealPGL → ℂ)
    (hb : ∀ j, Integrable (b j) (ν j))
    (mean : ∀ j, (∫ t, b j t • R (1,Pi.mulSingle j t) z ∂ν j) = z) :
    (∫ a, (∏ j, b j (a j)) • R (1,a) z ∂Measure.pi ν) = z := by
  choose c hc hc' using fun j => harmonic_mean_aux (ν j)
  let B := fun (S : Finset (InfinitePlace F)) (j : InfinitePlace F) => if j ∈ S then b j else c j
  let mask := fun (S : Finset (InfinitePlace F)) (a : A) (j : InfinitePlace F) => if j ∈ S then a j else 1
  let G := fun (S : Finset (InfinitePlace F)) (a : A) => (∏ j, B S j (a j)) • R (1,mask S a) z
  have hs : ∀ j, SigmaFinite (ν j) := fun _ => inferInstance
  have hi (S) : Integrable (G S) (Measure.pi ν) := by
    have hm : Continuous (mask S) := by
      apply continuous_pi
      intro j
      by_cases h : j ∈ S
      · simp only [mask,if_pos h]
        exact continuous_apply j
      simp only [mask,if_neg h]
      exact continuous_const
    have ha : Continuous (fun a => R (1,mask S a) z) :=
      (traceRight_continuous (finitePGLHaar F) ν z).comp (continuous_const.prodMk hm)
    have hB : Integrable (fun a : A => ∏ j, B S j (a j)) (Measure.pi ν) := by
      refine @Integrable.fintype_prod_dep ℂ _ (InfinitePlace F) _ (fun _ => RealPGL)
        (B S) (fun j => ⟨ν j⟩) hs ?_
      intro j
      change Integrable (B S j) (ν j)
      unfold B
      split
      · exact hb j
      exact hc j
    refine (hB.norm.mul_const ‖z‖).mono' (hB.aestronglyMeasurable.smul ha.aestronglyMeasurable) ?_
    filter_upwards with a
    change ‖(∏ j, B S j (a j)) • R (1,mask S a) z‖ ≤ ‖∏ j, B S j (a j)‖ * ‖z‖
    rw [norm_smul,LinearIsometryEquiv.norm_map]
  have hall (S : Finset (InfinitePlace F)) : (∫ a, G S a ∂Measure.pi ν) = z := by
    induction S using Finset.induction_on with
    | empty =>
      have eh : ∀ a : A, G ∅ a = (∏ j, c j (a j)) • z := by
        intro a
        have ee : mask ∅ a = 1 := by funext j; simp [mask]
        unfold G
        rw [ee,show ((1,1) : TraceGroup F) = 1 from rfl,traceRight_one]
        simp [B]
      simp only [eh,integral_smul_const]
      have hprod : (∫ a : A, (∏ j, c j (a j)) ∂Measure.pi ν) =
          ∏ j, ∫ t, c j t ∂ν j :=
        @integral_fintype_prod_eq_prod ℂ _ (InfinitePlace F) _ (fun _ => RealPGL)
          c (fun j => ⟨ν j⟩) hs
      simp [hprod,hc']
    | @insert j S hj ih =>
      refine Eq.trans (harmonic_fiber_compare ν j _ _ (hi (insert j S)) (hi S) ?_) ih
      intro a
      let d := ∏ k ∈ Finset.univ.erase j, B S k (a k)
      let U := R (1,mask S a)
      have e1 (t) : G (insert j S) (Function.update a j t) =
          d • U (b j t • R (1,Pi.mulSingle j t) z) := by
        have hm : mask (insert j S) (Function.update a j t) = mask S a * Pi.mulSingle j t := by
          funext k
          by_cases h : k = j
          · subst k
            simp [mask,hj]
          simp [mask,h,Function.update_of_ne h,Pi.mulSingle_eq_of_ne h]
        have ep : (∏ k, B (insert j S) k (Function.update a j t k)) = d * b j t := by
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
          congr 1
          · apply Finset.prod_congr rfl
            intro k hk
            have h := (Finset.mem_erase.mp hk).1
            simp [B,h,Function.update_of_ne h]
          simp [B]
        unfold G U
        rw [ep,hm,map_smul,← traceRight_mul,Prod.mk_mul_mk,one_mul,mul_smul]
      have e0 (t) : G S (Function.update a j t) = d • (c j t • U z) := by
        have hm : mask S (Function.update a j t) = mask S a := by
          funext k
          by_cases h : k = j
          · subst k
            simp [mask,hj]
          simp [mask,Function.update_of_ne h]
        have ep : (∏ k, B S k (Function.update a j t k)) = d * c j t := by
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
          congr 1
          · apply Finset.prod_congr rfl
            intro k hk
            rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
          simp [B,hj]
        unfold G U
        rw [ep,hm,mul_smul]
      have hu : (∫ t, U (b j t • R (1,Pi.mulSingle j t) z) ∂ν j) =
          U (∫ t, b j t • R (1,Pi.mulSingle j t) z ∂ν j) :=
        U.toLinearIsometry.integral_comp_comm (μ:=ν j)
          (fun t => b j t • R (1,Pi.mulSingle j t) z)
      simp only [e1,e0,integral_smul,hu,mean,integral_smul_const,hc',one_smul]
  simpa [G,B,mask] using hall Finset.univ

theorem harmonic_arch_mean (n : InfinitePlace F → ℕ)
    (chart : ∀ j, ∃ (b : RealPGL → ℂ) (P : Measure (ℝ × ℝ)),
      Continuous b ∧ HasCompactSupport b ∧ IsProbabilityMeasure P ∧
      (∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < 1) ∧ harmonicPolarChart (ν j) (n j) b P (H)) :
    harmonicArchSpace ν n ≤ harmonicArchSmooth ν := by
  choose b P hc hk hp hsub hchart using chart
  intro z hz
  refine Submodule.subset_span ⟨fun a => ∏ j, b j (a j),?_,?_,z,?_⟩
  · exact continuous_finset_prod _ fun j _ => (hc j).comp (continuous_apply j)
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi (s:=fun j => tsupport (b j)) hk) ?_
    intro a ha k _
    apply subset_tsupport
    intro he
    exact ha (Finset.prod_eq_zero (Finset.mem_univ k) he)
  apply harmonic_product_mean ν z b (fun j => (hc j).integrable_of_hasCompactSupport (hk j))
  intro j
  letI := hp j
  let e := fun g : RealPGL => ((1,Pi.mulSingle j g) : TraceGroup F)
  have he : Continuous e := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro k
    by_cases h : k = j
    · subst k
      simp only [Pi.mulSingle_eq_same]
      exact continuous_id
    simp only [Pi.mulSingle_eq_of_ne h]
    exact continuous_const
  apply harmonic_polar_recover (ν j) (n j) (b j) (P j) (hsub j) (hchart j)
    (fun g => R (e g)) _ z ((traceRight_continuous (finitePGLHaar F) ν z).comp he)
    (hz j).1 (hz j).2
  intro g t x
  have hm : e (g*t) = e g * e t := by
    apply Prod.ext
    · exact (one_mul _).symm
    funext k
    change Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j (g*t) k =
      (Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j g *
        Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j t) k
    by_cases h : k = j
    · subst k
      simp only [Pi.mul_apply,Pi.mulSingle_eq_same]
    simp only [Pi.mul_apply,Pi.mulSingle_eq_of_ne h,one_mul]
  change R (e (g*t)) x = R (e g) (R (e t) x)
  rw [hm,traceRight_mul]

theorem harmonic_polar_reps (n : InfinitePlace F → ℕ)
    (chart : ∀ j, ∃ (b : RealPGL → ℂ) (P : Measure (ℝ × ℝ)),
      Continuous b ∧ HasCompactSupport b ∧ IsProbabilityMeasure P ∧
      (∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < 1) ∧ harmonicPolarChart (ν j) (n j) b P (H)) :
    ∀ N : Ideal (𝓞 F), N ≠ 0 → ContinuousReps (KLFixed ν (harmonicArchSpace ν n) N) := by
  apply harmonic_arch_reps ν n
  intro N _ z hz
  exact harmonic_arch_mean ν n chart hz.1

end QuadraticTwists.Hilbert.Hecke
