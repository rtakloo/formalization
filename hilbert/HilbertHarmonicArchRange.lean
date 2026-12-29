import HilbertKLFixed

/-! §24, v1 lines 5512–5519. Reduce Knightly–Li's operator law to
the archimedean image assertion alone. The finite test is arbitrary.
Use the actual quotient action, commuting factors, level translations
and the inverse adjoint test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable
  trace_product_haar trace_product_right
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_real_adjoint (n : ℕ) (even : Even (n+1)) (g : RealPGL) :
    realTestPGL n even g⁻¹ = conj (realTestPGL n even g) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  rw [show QuotientGroup.mk a = realClass a from rfl,← map_inv,realTest_lift,realTest_lift,
    Matrix.coe_units_inv,Matrix.inv_def,Ring.inverse_eq_inv,real_scalar n even _
      (inv_ne_zero (real_det_ne a))]
  have hd : a.val.adjugate.det = a.val.det := by
    simp [Matrix.adjugate_fin_two,Matrix.det_fin_two,mul_comm]
  have he : realDen a.val.adjugate = -conj (realDen a.val) := by
    simp [realDen,Matrix.adjugate_fin_two]
    ring
  unfold realDen at he
  rw [realProjector,realProjector,hd,he]
  split
  · simp only [map_div₀,map_mul,map_pow,Complex.conj_ofReal,map_natCast,map_ofNat,
      Complex.conj_I,even.neg_pow]
    rw [mul_neg,even.neg_pow]
  simp

variable {F : Type} [Field F] [NumberField F]

theorem harmonic_kl_one (N : Ideal (𝓞 F)) : 1 ∈ KLLevelSet N := by
  intro w
  rw [kOneImage_eq]
  let m : InvertibleAt w := ⟨1,by simp⟩
  refine ⟨m,?_,?_⟩
  · change levelRep w _ m
    simp [m,levelRep,Matrix.one_apply]
  change localClass (detUnit m) = 1
  rw [show detUnit m = 1 from Units.ext rfl,map_one]

variable [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "m" => finitePGLHaar F
local notation "dg" => Measure.prod (finitePGLHaar F) (Measure.pi ν)
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
variable (W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (n : InfinitePlace F → ℕ) (even : ∀ j, Even (n j+1))
    (f : FinitePGL F → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j))
local notation "T" => traceIntegral (finitePGLHaar F) ν f hf hs n even kl

theorem harmonic_arch_factor (v : H) :
    T v = ∫ a, (∏ j, realTestPGL (n j) (even j) (a j)) •
      R (1,a) (∫ b, f b • R (b,1) v ∂m) ∂Measure.pi ν := by
  have hi := orbit_smul_integrable (R) (traceRight_continuous m ν)
    (product_test_cont hf n even) (product_test_integrable (μ:=m) (ν:=ν) hf hs n even kl) v
  change (∫ g, productTest f n even g • R g v ∂dg) = _
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with a
  have eq : R (1,a) (∫ b, f b • R (b,1) v ∂m) =
      ∫ b, R (1,a) (f b • R (b,1) v) ∂m :=
    ((R (1,a)).toLinearIsometry.integral_comp_comm (μ:=m) (fun b => f b • R (b,1) v)).symm
  rw [eq,← integral_smul]
  apply integral_congr_ae
  filter_upwards with b
  rw [map_smul,← traceRight_mul,show ((1,a) : TraceGroup F) * (b,1) = (b,a) by simp,
    productTest,mul_smul,smul_comm]

theorem harmonic_kl_range
    (arch : ∀ v : H, (∫ a, (∏ j, realTestPGL (n j) (even j) (a j)) •
      R (1,a) v ∂Measure.pi ν) ∈ W)
    (N : Ideal (𝓞 F)) (left : ∀ u ∈ KLLevelSet N, ∀ b, f (u*b) = f b) :
    LinearMap.range T ≤ KLFixed ν W N := by
  rintro _ ⟨v,rfl⟩
  refine ⟨?_,?_⟩
  · rw [harmonic_arch_factor]
    apply arch
  intro u hu
  change R (u,1) (∫ g, productTest f n even g • R g v ∂dg) =
    ∫ g, productTest f n even g • R g v ∂dg
  have eq : R (u,1) (∫ g, productTest f n even g • R g v ∂dg) =
      ∫ g, R (u,1) (productTest f n even g • R g v) ∂dg :=
    ((R (u,1)).toLinearIsometry.integral_comp_comm (μ:=dg)
      (fun g => productTest f n even g • R g v)).symm
  rw [eq,← integral_mul_left_eq_self (μ:=dg)
    (fun g => productTest f n even g • R g v) (u,1)]
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul,← traceRight_mul]
  simp only [productTest,Prod.fst_mul,Prod.snd_mul,left u hu,one_mul]


omit [IsTotallyReal F] in
theorem harmonic_inverse_zero (p : TraceGroup F → ℂ) (hp : Continuous p)
    (hz : (∫ g, p g ∂dg) = 0) : (∫ g, p g⁻¹ ∂dg) = 0 := by
  letI : (dg).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have h := Measure.isMulLeftInvariant_eq_smul_of_regular (dg).inv (dg)
  rw [← integral_map measurable_inv.aemeasurable hp.aestronglyMeasurable]
  change (∫ g, p g ∂(dg).inv) = 0
  rw [h,integral_smul_nnreal_measure,hz,smul_zero]

theorem harmonic_adjoint_pair (u v : H) (q : FinitePGL F → ℂ)
    (hq : Continuous q) (hc : HasCompactSupport q)
    (eq : ∀ g, q g = conj (f g⁻¹))
    (hz : ⟪v,traceIntegral m ν q hq hc n even kl u⟫_ℂ = 0) :
    ⟪u,T v⟫_ℂ = 0 := by
  let p : TraceGroup F → ℂ := fun g => productTest q n even g * ⟪v,R g u⟫_ℂ
  have hp : Continuous p := (product_test_cont hq n even).mul
    (continuous_const.inner (traceRight_continuous m ν u))
  have hi : (∫ g, p g ∂dg) = 0 := by
    unfold traceIntegral at hz
    rwa [isometricIntegral_pair] at hz
  have e (g : TraceGroup F) : conj (p g⁻¹) = productTest f n even g * ⟪u,R g v⟫_ℂ := by
    have h : ⟪R g⁻¹ u,v⟫_ℂ = ⟪u,R g v⟫_ℂ := by
      rw [← (R g).inner_map_map (R g⁻¹ u) v,← traceRight_mul,mul_inv_cancel,traceRight_one]
    simp only [p,productTest,Prod.fst_inv,Prod.snd_inv,Pi.inv_apply,eq,inv_inv,
      harmonic_real_adjoint,map_mul,map_prod,starRingEnd_self_apply,inner_conj_symm,h]
  have h := congrArg (conj : ℂ → ℂ) (harmonic_inverse_zero ν p hp hi)
  rw [← integral_conj,map_zero] at h
  simp_rw [e] at h
  unfold traceIntegral
  rw [isometricIntegral_pair]
  exact h

theorem harmonic_kl_law
    (arch : ∀ v : H, (∫ a, (∏ j, realTestPGL (n j) (even j) (a j)) •
      R (1,a) v ∂Measure.pi ν) ∈ W) :
    KLOperatorLaw ν W n even := by
  intro _ N _ b hb hs bi hreal
  have one := harmonic_kl_one N
  have left (u) (hu : u ∈ KLLevelSet N) (y) : b (u*y) = b y := by
    simpa only [mul_one] using bi u hu 1 one y
  refine ⟨harmonic_kl_range ν W n even b hb.continuous hs hreal arch N left,?_⟩
  let q := fun g => conj (b g⁻¹)
  have hq : Continuous q := Complex.continuous_conj.comp (hb.continuous.comp continuous_inv)
  have hc : HasCompactSupport q :=
    (hs.comp_homeomorph (Homeomorph.inv (FinitePGL F))).comp_left (g:=conj) (map_zero _)
  have hleft (u) (hu : u ∈ KLLevelSet N) (y) : q (u*y) = q y := by
    have h := bi 1 one u hu (y⁻¹*u⁻¹)
    rw [one_mul,inv_mul_cancel_right] at h
    unfold q
    rw [mul_inv_rev,h]
  have hr := harmonic_kl_range ν W n even q hq hc hreal arch N hleft
  intro v hv
  rw [Submodule.mem_orthogonal] at hv
  apply LinearMap.mem_ker.mpr
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  refine harmonic_adjoint_pair ν n even b hb.continuous hs hreal _ v q hq hc
    (fun _ => rfl) ?_
  rw [← inner_conj_symm,hv _ (hr ⟨_,rfl⟩),map_zero]


/- Disintegrate at one real place with its original Haar measure.
The auxiliary map fills the chosen coordinate by the identity. -/
omit [IsTotallyReal F] [Countable F] in
theorem harmonic_real_split {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (j : InfinitePlace F)
    (G : (InfinitePlace F → RealPGL) → X) (hi : Integrable G (Measure.pi ν)) :
    ∃ b : ({k : InfinitePlace F // k ≠ j} → RealPGL) → InfinitePlace F → RealPGL,
      (∀ y, b y j = 1) ∧
      (∫ a, G a ∂Measure.pi ν) =
        ∫ t, ∫ y, G (Pi.mulSingle j t * b y)
          ∂Measure.pi (fun k : {k : InfinitePlace F // k ≠ j} => ν k.val) ∂(ν j) := by
  let J := {k : InfinitePlace F // k = j}
  letI : Unique J := ⟨⟨⟨j,rfl⟩⟩,fun k => Subtype.ext k.property⟩
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : InfinitePlace F => RealPGL) (fun k => k = j)
  let b := fun y => e.symm (1,y)
  have hp := (measurePreserving_piEquivPiSubtypeProd
    (α:=fun _ : InfinitePlace F => RealPGL) ν (fun k => k = j)).symm
  letI : Fintype J := Subtype.fintype (fun k : InfinitePlace F => k = j)
  have hq := (measurePreserving_piUnique (X:=fun _ : J => RealPGL)
    (fun k => ν k.val)).symm
  have eb (y) : e (b y) = (1,y) := e.apply_symm_apply _
  refine ⟨b,fun y => congrArg (fun a => a.1 (⟨j,rfl⟩ : J)) (eb y),?_⟩
  have he (t : RealPGL) (y) : e.symm ((fun _ => t),y) = Pi.mulSingle j t * b y := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · funext k
      change t = Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j t k.val * (e (b y)).1 k
      rw [eb]
      change t = Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j t k.val * 1
      rw [mul_one,k.property,Pi.mulSingle_eq_same]
    funext k
    change y k = Pi.mulSingle (f:=fun _ : InfinitePlace F => RealPGL) j t k.val * (e (b y)).2 k
    rw [eb,Pi.mulSingle_eq_of_ne k.property,one_mul]
  have ht := (hp.integrable_comp_emb e.symm.measurableEmbedding (g:=G)).mpr hi
  refine (hp.integral_comp' G).symm.trans ((integral_prod _ ht).trans ?_)
  refine (hq.integral_comp' (fun x => ∫ y, G (e.symm (x,y))
    ∂Measure.pi (fun k : {k : InfinitePlace F // k ≠ j} => ν k.val))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with y
  let d := MeasurableEquiv.piUnique (fun _ : J => RealPGL)
  have hd : d.symm t = fun _ => t := by
    apply d.injective
    rw [d.apply_symm_apply]
    rfl
  change G (e.symm (d.symm t,y)) = _
  rw [hd,he]

include kl in
theorem harmonic_arch_local (v : H) (j : InfinitePlace F) :
    ∃ w : H, (∫ a, (∏ k, realTestPGL (n k) (even k) (a k)) •
      R (1,a) v ∂Measure.pi ν) =
      ∫ t, realTestPGL (n j) (even j) t • R (1,Pi.mulSingle j t) w ∂(ν j) := by
  let G := fun a : InfinitePlace F → RealPGL =>
    (∏ k, realTestPGL (n k) (even k) (a k)) • R (1,a) v
  have hi : Integrable G (Measure.pi ν) := by
    have hs : ∀ k, SigmaFinite (ν k) := fun _ => inferInstance
    exact orbit_smul_integrable (fun a => R (1,a))
      (fun z => (traceRight_continuous m ν z).comp (continuous_const.prodMk continuous_id))
      (real_product_cont n even)
      (@Integrable.fintype_prod_dep ℂ _ (InfinitePlace F) _ (fun _ => RealPGL)
        (fun k => realTestPGL (n k) (even k)) (fun k => ⟨ν k⟩) hs kl) v
  obtain ⟨b,eb,h⟩ := harmonic_real_split ν j G hi
  let ρ := Measure.pi (fun k : {k : InfinitePlace F // k ≠ j} => ν k.val)
  let B := fun y => (∏ k ∈ Finset.univ.erase j,
    realTestPGL (n k) (even k) (b y k)) • R (1,b y) v
  refine ⟨∫ y, B y ∂ρ,h.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with t
  have eq : R (1,Pi.mulSingle j t) (∫ y, B y ∂ρ) =
      ∫ y, R (1,Pi.mulSingle j t) (B y) ∂ρ :=
    ((R (1,Pi.mulSingle j t)).toLinearIsometry.integral_comp_comm (μ:=ρ) B).symm
  rw [eq,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  unfold G B
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Pi.mul_apply,Pi.mulSingle_eq_same,
    eb,mul_one,map_smul,← traceRight_mul,Prod.mk_mul_mk,one_mul,mul_smul]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  rw [Pi.mul_apply,Pi.mulSingle_eq_of_ne (Finset.mem_erase.mp hk).1,one_mul]

theorem harmonic_kl_local
    (joint : ∀ z : H, (∀ j, ∃ w : H,
      z = ∫ t, realTestPGL (n j) (even j) t • R (1,Pi.mulSingle j t) w ∂(ν j)) →
      z ∈ W) : KLOperatorLaw ν W n even := by
  by_cases h : ∀ j, Integrable (realTestPGL (n j) (even j)) (ν j)
  · apply harmonic_kl_law ν W n even
    intro v
    exact joint _ (harmonic_arch_local ν n even h v)
  intro _ _ _ _ _ _ _ hh
  exact (h hh).elim

end QuadraticTwists.Hilbert.Hecke
