import HilbertHarmonicPolarPatch
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! §24, v1 line 5517. Convert chart Haar integration to the
uniform angular average and the joint radial and rotation law.
Use the inverse squared height once and the radial Jacobian once. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Real
open scoped Classical Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
set_option maxHeartbeats 1200000
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem harmonic_angle_shift (f : ℂ → Y) (r : ℝ) :
    (∫ θ in Ioo (-π) π, r • f (Complex.polarCoord.symm (r,θ))) =
      r • ∫ θ in (0:ℝ)..2*π, f (circleMap 0 r θ) := by
  have h (θ : ℝ) : Complex.polarCoord.symm (r,θ) = circleMap 0 r θ := by
    simp only [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I,
      Complex.ofReal_cos,Complex.ofReal_sin]
  simp_rw [h]
  rw [integral_smul,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  have e := ((periodic_circleMap 0 r).comp f).intervalIntegral_add_eq (-π) 0
  rw [show -π+2*π = π by ring,zero_add] at e
  exact congrArg (fun y : Y => r • y) e

theorem harmonic_polar_fiber (f : ℂ → Y) (hc : Continuous f)
    (hs : ∀ s, 1 ≤ ‖s‖ → f s = 0) :
    (∫ s, f s) = ∫ r in Ioo (0:ℝ) 1, r • ∫ θ in (0:ℝ)..2*π, f (circleMap 0 r θ) := by
  let F := fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)
  let A := Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π
  have sub : A ⊆ Complex.polarCoord.target := fun _ h => ⟨h.1.1,h.2⟩
  have cut : (∫ p in A, F p) = ∫ p in Complex.polarCoord.target, F p := by
    have h : ∀ p ∉ A, F p = 0 ∨ p ∉ Complex.polarCoord.target := by
      intro p hp
      by_cases e : p ∈ Complex.polarCoord.target
      · have h1 : 0 < p.1 := e.1
        have h2 : 1 ≤ p.1 := le_of_not_gt (fun hh => hp ⟨⟨h1,hh⟩,e.2⟩)
        left
        simp only [F,smul_zero,hs _ (by rw [Complex.norm_polarCoord_symm,abs_of_pos h1]; exact h2 :
          1 ≤ ‖Complex.polarCoord.symm p‖)]
      exact Or.inr e
    rw [← integral_indicator (show MeasurableSet A from measurableSet_Ioo.prod measurableSet_Ioo),
      ← integral_indicator Complex.polarCoord.open_target.measurableSet]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp,indicator_of_mem (sub hp)]
    rw [indicator_of_not_mem hp]
    rcases h p hp with hz|hn
    · by_cases hm : p ∈ Complex.polarCoord.target <;> simp [hm,hz]
    rw [indicator_of_not_mem hn]
  have hc' : Continuous F := by
    unfold F
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hi : IntegrableOn F A (volume.prod volume) :=
    (hc'.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← Complex.integral_comp_polarCoord_symm f]
  change (∫ p in Complex.polarCoord.target, F p) = _
  rw [← cut,Measure.volume_eq_prod,setIntegral_prod F hi]
  exact integral_congr_ae (Filter.Eventually.of_forall (harmonic_angle_shift f))

def harmonicRadialMean (F : ℂ × ℝ → Y) (p : ℝ × ℝ) :=
  p.1 • ∫ θ in (0:ℝ)..2*π, F (circleMap 0 p.1 θ,p.2)

theorem harmonic_polar_product (F : ℂ × ℝ → Y) (hc : Continuous F)
    (hs : ∀ p, F p ≠ 0 → 1/4 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3/4 ∧ |p.2| ≤ 1/4) :
    (∫ p, F p) = ∫ p in Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ), harmonicRadialMean F p := by
  have hK : HasCompactSupport F := by
    apply HasCompactSupport.intro ((isCompact_closedBall (0:ℂ) (3/4)).prod
      (isCompact_Icc (a:=-(1/4:ℝ)) (b:=1/4)))
    intro p hp
    by_contra h
    exact hp ⟨by simpa using (hs p h).2.1,abs_le.mp (hs p h).2.2⟩
  have hd : Continuous (harmonicRadialMean F) := by
    refine continuous_fst.smul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun p : ℝ × ℝ => fun θ => F (circleMap 0 p.1 θ,p.2)) ?_ _ _)
    unfold Function.uncurry circleMap
    fun_prop
  have hL : HasCompactSupport (harmonicRadialMean F) := by
    apply HasCompactSupport.intro ((isCompact_Icc (a:=-(3/4:ℝ)) (b:=3/4)).prod
      (isCompact_Icc (a:=-(1/4:ℝ)) (b:=1/4)))
    intro p hp
    have hz (θ) : F (circleMap 0 p.1 θ,p.2) = 0 := by
      by_contra h
      obtain ⟨_,hr,hb⟩ := hs _ h
      rw [norm_circleMap_zero] at hr
      exact hp ⟨abs_le.mp hr,abs_le.mp hb⟩
    simp [harmonicRadialMean,hz]
  have ha := hc.integrable_of_hasCompactSupport hK (μ:=volume.prod volume)
  have hb := hd.integrable_of_hasCompactSupport hL (μ:=volume.prod volume)
  have hr : Integrable (harmonicRadialMean F)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
    have e : IntegrableOn (harmonicRadialMean F)
        (Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ)) (volume.prod volume) := hb.integrableOn
    rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at e
    exact e
  rw [Measure.volume_eq_prod ℂ ℝ,integral_prod_symm _ ha,Measure.volume_eq_prod ℝ ℝ,
    ← Measure.prod_restrict,Measure.restrict_univ,integral_prod_symm _ hr]
  apply integral_congr_ae
  filter_upwards with β
  refine harmonic_polar_fiber (fun s => F (s,β)) (hc.comp (continuous_id.prodMk continuous_const)) ?_
  intro s h
  by_contra e
  have a : ‖s‖ ≤ 3/4 := (hs (s,β) e).2.1
  linarith

def harmonicPlaneTest (n : ℕ) (d : ℝ × ℝ → ℝ) (G : RealPGL → Y) (p : ℂ × ℝ) :=
  (d (‖p.1‖,p.2) : ℂ) • harmonicPolarWeight n p.2 p.1 • G (harmonicPatchMap p)

theorem harmonic_plane_test (n : ℕ) (d : ℝ × ℝ → ℝ) (G : RealPGL → Y)
    (hd : Continuous d) (hG : Continuous G)
    (hs : ∀ r β, d (r,β) ≠ 0 → 1/4 ≤ r ∧ r ≤ 3/4 ∧ |β| ≤ 1/4) :
    Continuous (harmonicPlaneTest n d G) ∧
    (∀ p, harmonicPlaneTest n d G p ≠ 0 → 1/4 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3/4 ∧ |p.2| ≤ 1/4) ∧
    (∀ p ∉ harmonicPatch, harmonicPlaneTest n d G p = 0) := by
  let K := Metric.closedBall (0:ℂ) (3/4) ×ˢ Icc (-(1/4:ℝ)) (1/4)
  have sub : K ⊆ harmonicPatch := by
    intro p hp
    have h : ‖p.1‖ ≤ 3/4 := by simpa using hp.1
    refine ⟨?_,?_,?_⟩
    · change 0 < 1+p.1.im
      linarith [(abs_le.mp (Complex.abs_im_le_norm p.1)).1]
    · linarith [pi_gt_three,hp.2.1]
    linarith [pi_gt_three,hp.2.2]
  have aux (p) (hp : harmonicPlaneTest n d G p ≠ 0) :
      1/4 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 3/4 ∧ |p.2| ≤ 1/4 := by
    apply hs
    intro h
    exact hp (by simp [harmonicPlaneTest,h])
  have zero (p) (hp : p ∉ K) : harmonicPlaneTest n d G p = 0 := by
    by_contra e
    exact hp ⟨by simpa using (aux p e).2.1,abs_le.mp (aux p e).2.2⟩
  refine ⟨continuous_iff_continuousAt.mpr ?_,aux,fun p hp => zero p (fun h => hp (sub h))⟩
  intro p
  by_cases h : p ∈ K
  · have hg := harmonic_patch_cont.continuousAt
      (show harmonicPatch ∈ 𝓝 p from harmonicPatchHomeomorph.open_source.mem_nhds (sub h))
    have hy : 0 < 1+p.1.im := (sub h).1
    unfold harmonicPlaneTest harmonicPolarWeight
    have hgp : ContinuousAt (fun q => G (harmonicPatchMap q)) p := hG.continuousAt.comp hg
    exact (Complex.continuous_ofReal.comp (hd.comp (continuous_fst.norm.prodMk continuous_snd))).continuousAt.smul
      ((((show Continuous fun q : ℂ × ℝ => (Real.sqrt (1+q.1.im):ℂ)^(n+1) by fun_prop).continuousAt.inv₀
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'))).mul
        ((show Continuous fun q : ℂ × ℝ => Complex.exp (q.2*Complex.I)^(n+1) by fun_prop).continuousAt.inv₀
          (pow_ne_zero _ (Complex.exp_ne_zero _)))).smul hgp)
  have hc : IsClosed K := Metric.isClosed_closedBall.prod isClosed_Icc
  exact (continuousAt_const (y:=(0:Y))).congr (Filter.eventuallyEq_of_mem
    (hc.isOpen_compl.mem_nhds h) fun q hq => (zero q hq).symm)

theorem harmonic_chart_assembly (μ : Measure RealPGL) (n : ℕ) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C : ℝ) (haar : ∀ f : RealPGL → Y, Continuous f → HasCompactSupport f →
      tsupport f ⊆ harmonicPatchTarget →
      (∫ g, f g ∂μ) = C • ∫ p in harmonicPatch,
        ((1+p.1.im)^2 : ℝ)⁻¹ • f (harmonicPatchMap p))
    (d : ℝ × ℝ → ℝ) (P : Measure (ℝ × ℝ)) (hd : Continuous d)
    (hs : ∀ r β, d (r,β) ≠ 0 → 1/4 ≤ r ∧ r ≤ 3/4 ∧ |β| ≤ 1/4)
    (law : ∀ f : ℝ × ℝ → Y, (∫ p, ((C*p.1*d p : ℝ) : ℂ) • f p) =
      ∫ p, (2*π : ℂ)⁻¹ • f p ∂P) :
    ∃ b, Continuous b ∧ HasCompactSupport b ∧ harmonicPolarChart μ n b P Y := by
  let D := fun p => (d p : ℂ)
  let b := harmonicPatchExtend (harmonicPatchKernel n D)
  have supp (r β) (h : D (r,β) ≠ 0) : r ≤ 3/4 ∧ |β| ≤ 1/4 :=
    (hs _ _ (Complex.ofReal_ne_zero.mp h)).2
  obtain ⟨hc,hk,ht⟩ := harmonic_patch_kernel n D (Complex.continuous_ofReal.comp hd)
    (by norm_num : (3:ℝ)/4 < 1) (by linarith [pi_gt_three] : (1:ℝ)/4 < π/2) supp
  refine ⟨b,hc,hk,?_⟩
  intro G hG
  have ha := haar (fun g => b g • G g) (hc.smul hG) (hk.smul_right (f':=G))
    ((tsupport_smul_subset_left b G).trans ht)
  let F := harmonicPlaneTest n d G
  obtain ⟨hf,hf',hz⟩ := harmonic_plane_test n d G hd hG hs
  have eq : (∫ p in harmonicPatch, ((1+p.1.im)^2 : ℝ)⁻¹ •
      b (harmonicPatchMap p) • G (harmonicPatchMap p)) = ∫ p, F p := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    apply setIntegral_congr_fun harmonicPatchHomeomorph.open_source.measurableSet
    intro p hp
    have hy : 0 < 1+p.1.im := hp.1
    unfold b
    dsimp only
    rw [harmonic_patch_value _ hp,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_pow,
      smul_smul,harmonicPatchKernel,← mul_assoc,← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy.ne')),one_mul,mul_smul]
    rfl
  let A := fun p : ℝ × ℝ => ∫ θ in (0:ℝ)..2*π,
    harmonicPolarWeight n p.2 (circleMap 0 p.1 θ) •
      G (harmonicPolarPoint p.2 (circleMap 0 p.1 θ))
  have zero (p : ℝ × ℝ) (hp : p ∉ Ioo (0:ℝ) 1 ×ˢ (univ : Set ℝ)) :
      ((C*p.1*d p : ℝ) : ℂ) • A p = 0 := by
    have h : d p = 0 := by
      apply Classical.byContradiction
      intro e
      obtain ⟨h₁,h₂,_⟩ := hs p.1 p.2 e
      exact hp ⟨⟨by linarith,by linarith⟩,mem_univ _⟩
    simp [h]
  rw [ha,eq,harmonic_polar_product F hf hf',← integral_smul,← law A,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  apply setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ)
  intro p hp
  have hr : 0 < p.1 := hp.1.1
  have hθ (θ : ℝ) : F (circleMap 0 p.1 θ,p.2) = D p •
      harmonicPolarWeight n p.2 (circleMap 0 p.1 θ) •
        G (harmonicPolarPoint p.2 (circleMap 0 p.1 θ)) := by
    simp only [F,harmonicPlaneTest,D,harmonicPatchMap,norm_circleMap_zero,abs_of_pos hr]
  unfold harmonicRadialMean
  simp_rw [hθ]
  rw [intervalIntegral.integral_smul,← Complex.coe_smul,← Complex.coe_smul,
    Complex.ofReal_mul,Complex.ofReal_mul,mul_smul,mul_smul]

theorem harmonic_polar_assembly (μ : Measure RealPGL) (n : ℕ) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (haar : ∃ C : ℝ, 0 < C ∧ ∀ f : RealPGL → Y, Continuous f → HasCompactSupport f →
      tsupport f ⊆ harmonicPatchTarget →
      (∫ g, f g ∂μ) = C • ∫ p in harmonicPatch,
        ((1+p.1.im)^2 : ℝ)⁻¹ • f (harmonicPatchMap p))
    (bump : ∀ C : ℝ, 0 < C → ∃ (d : ℝ × ℝ → ℝ) (P : Measure (ℝ × ℝ)),
      Continuous d ∧ (∀ p, 0 ≤ d p) ∧
      (∀ r β, d (r,β) ≠ 0 → 1/4 ≤ r ∧ r ≤ 3/4 ∧ |β| ≤ 1/4) ∧
      IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < 1) ∧
      ∀ f : ℝ × ℝ → Y, (∫ p, ((C*p.1*d p : ℝ) : ℂ) • f p) =
        ∫ p, (2*π : ℂ)⁻¹ • f p ∂P) :
    ∃ (b : RealPGL → ℂ) (P : Measure (ℝ × ℝ)), Continuous b ∧ HasCompactSupport b ∧
      IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < 1) ∧ harmonicPolarChart μ n b P Y := by
  obtain ⟨C,hC,h⟩ := haar
  obtain ⟨d,P,hd,_,hs,hP,hr,law⟩ := bump C hC
  obtain ⟨b,hc,hk,chart⟩ := harmonic_chart_assembly μ n Y C h d P hd hs law
  exact ⟨b,P,hc,hk,hP,hr,chart⟩

end QuadraticTwists.Hilbert.Hecke
