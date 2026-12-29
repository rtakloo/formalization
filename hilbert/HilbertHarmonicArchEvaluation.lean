import HilbertHarmonicArchWeight
import HilbertWhittakerAction
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! §24, v1 lines 5512–5519. Recover pointwise holomorphic weight
identities at fixed finite level from their Hilbert norm versions.
Use local averages, never a bounded evaluation on the ambient L². -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Set
open scoped Classical InnerProductSpace Topology
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
section
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [T2Space Y] [LocallyCompactSpace Y]
  (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {U : Set ℂ} (v : ℂ → Lp ℂ 2 μ) (f : ℂ → Y → ℂ)
  (joint : Continuous (fun p : Y × U => f p.2 p.1))
  (rep : ∀ z ∈ U, ⇑(v z) =ᵐ[μ] f z)

include joint rep in
theorem harmonic_eval_average (y : Y) {K : Set ℂ} (hk : IsCompact K) (hu : K ⊆ U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : Lp ℂ 2 μ →L[ℂ] ℂ, ∀ z ∈ K, dist (f z y) (L (v z)) ≤ ε := by
  letI := isCompact_iff_compactSpace.mp hk
  let e : K → U := Set.inclusion hu
  have hc : Continuous e := continuous_subtype_val.subtype_mk _
  let G : Y × K → ℝ := fun p => ‖f p.2 y - f p.2 p.1‖
  have hg : Continuous G :=
    ((joint.comp (continuous_const.prodMk (hc.comp continuous_snd))).sub
      (joint.comp (continuous_fst.prodMk (hc.comp continuous_snd)))).norm
  have hs : ({y} : Set Y) ×ˢ (univ : Set K) ⊆ G ⁻¹' Iio ε := by
    rintro ⟨a,b⟩ ⟨ha,_⟩
    change a = y at ha
    simp [G,ha,he]
  obtain ⟨S,T,hS,_,hy,ht,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_Iio.preimage hg) hs
  obtain ⟨C,hC,hyC,hCS⟩ := exists_compact_subset hS (singleton_subset_iff.mp hy)
  have hf := hC.measure_lt_top (μ:=μ)
  have hp : 0 < μ.real C := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds μ (mem_interior_iff_mem_nhds.mp hyC)).ne' hf.ne
  let B := indicatorConstLp 2 hC.measurableSet hf.ne (1:ℂ)
  refine ⟨((μ.real C:ℂ)⁻¹) • innerSL ℂ B,?_⟩
  intro z hz
  have hz' : Continuous (f z) := joint.comp (continuous_id.prodMk
    (continuous_const (y:=(⟨z,hu hz⟩ : U))))
  have hbound : ‖∫ a in C, f z y - f z a ∂μ‖ ≤ ε * μ.real C := by
    apply norm_setIntegral_le_of_norm_le_const hf
    intro a ha
    exact (show G (a,⟨z,hz⟩) < ε from h ⟨hCS ha,ht (mem_univ _)⟩).le
  rw [integral_sub (continuous_const.continuousOn.integrableOn_compact hC)
    (hz'.continuousOn.integrableOn_compact hC),setIntegral_const,Complex.real_smul] at hbound
  have ea : (∫ a in C, v z a ∂μ) = ∫ a in C, f z a ∂μ :=
    integral_congr_ae (ae_restrict_of_ae (rep z (hu hz)))
  change dist (f z y) ((μ.real C:ℂ)⁻¹ * ⟪B,v z⟫_ℂ) ≤ ε
  rw [dist_eq_norm,L2.inner_indicatorConstLp_one hC.measurableSet hf.ne,ea]
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  apply (mul_le_mul_iff_of_pos_left hp).mp
  rw [mul_comm _ ε,← show ‖(μ.real C:ℂ)‖ = μ.real C by rw [Complex.norm_real,Real.norm_of_nonneg hp.le],← norm_mul]
  simp only [Complex.norm_real,Real.norm_of_nonneg hp.le,mul_sub,mul_inv_cancel_left₀ hn]
  exact hbound

include joint rep in
theorem harmonic_eval_hol (y : Y) (ho : IsOpen U) (hd : DifferentiableOn ℂ v U) :
    DifferentiableOn ℂ (fun z => f z y) U := by
  intro z hz
  obtain ⟨K,hK,hzK,hKU⟩ := exists_compact_subset ho hz
  choose L hL using fun n : ℕ =>
    harmonic_eval_average μ v f joint rep y hK hKU (show (0:ℝ) < 1/(n+1) by positivity)
  have ht : TendstoUniformlyOn (fun n x => L n (v x)) (fun x => f x y) atTop (interior K) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)]
      with n hn x hx
    exact (hL n x (interior_subset hx)).trans_lt hn
  have h := ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (L n).differentiable.comp_differentiableOn
      (hd.mono (interior_subset.trans hKU))) isOpen_interior
  exact (h.differentiableAt (isOpen_interior.mem_nhds hzK)).differentiableWithinAt
end

def harmonicUpper : Set ℂ := {s : ℂ | 0 < 1+s.im}

theorem harmonic_affine_cont : Continuous (fun z : ↥harmonicUpper => harmonicAffine z.val) := by
  let a := fun z : ↥harmonicUpper => Matrix.GeneralLinearGroup.mkOfDetNeZero (harmonicAffineMat z.val)
    (by rw [harmonic_affine_det]; exact (show 0 < 1+z.val.im from z.property).ne')
  have hv : Continuous (fun z => (a z).val) := by
    change Continuous (fun z : ↥harmonicUpper => harmonicAffineMat z.val)
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [harmonicAffineMat] <;> fun_prop
  have ha : Continuous a := by
    refine Units.continuous_iff.mpr ⟨hv,?_⟩
    simp only [Matrix.coe_units_inv]
    apply continuous_iff_continuousAt.mpr
    intro z
    have hi : ContinuousAt Ring.inverse (a z).val.det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (real_det_ne _)
    exact (continuousAt_matrix_inv _ hi).comp (f:=fun y => (a y).val) hv.continuousAt
  have h : Continuous realClass := continuous_quot_mk
  apply (h.comp ha).congr
  intro z
  rw [harmonicAffine,dif_pos (show 0 < 1+z.val.im from z.property)]
  rfl


attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable
  traceQuotientHausdorff traceQuotientOpens trace_product_haar trace_product_right
  traceVolume_finite traceVolume_openPos

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Ω" => traceVolume (finitePGLHaar F) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "Λ" => MonoidHom.range (diagonalPGL F)
local notation "Q" => TraceQuotient F
variable (n : InfinitePlace F → ℕ)

def harmonicArchPoint (φ : Q → ℂ) : Prop :=
  ∀ j : InfinitePlace F, ∀ y : Q,
    (∀ θ : ℝ, φ (quotientRight Λ (1,Pi.mulSingle j (realClass (klRotation θ))) y) =
      Complex.exp (θ*Complex.I)^(n j+1) * φ y) ∧
    DifferentiableOn ℂ (fun s : ℂ => (((Real.sqrt (1+s.im):ℂ)^(n j+1))⁻¹) *
      φ (quotientRight Λ (1,Pi.mulSingle j (harmonicAffine s)⁻¹) y)) harmonicUpper

def harmonicArchSpace : Submodule ℂ H where
  carrier := {z | ∀ j : InfinitePlace F,
    (∀ θ : ℝ, R (1,Pi.mulSingle j (realClass (klRotation θ))) z =
      Complex.exp (θ*Complex.I)^(n j+1) • z) ∧
    DifferentiableOn ℂ (harmonicHolOrbit (n j) (fun g => R (1,Pi.mulSingle j g)) z)
      harmonicUpper}
  zero_mem' := by
    intro j
    constructor
    · simp
    unfold harmonicHolOrbit
    simp
  add_mem' := by
    intro z w hz hw j
    refine ⟨fun θ => by rw [map_add,(hz j).1 θ,(hw j).1 θ,smul_add],?_⟩
    unfold harmonicHolOrbit
    simpa only [harmonicHolOrbit,map_add,smul_add,Pi.add_def] using
      ((hz j).2.add (hw j).2)
  smul_mem' := by
    intro c z hz j
    refine ⟨fun θ => by rw [map_smul,(hz j).1 θ,smul_comm],?_⟩
    have h := (hz j).2.const_smul c
    unfold harmonicHolOrbit
    simpa only [harmonicHolOrbit,map_smul,smul_comm _ c,Pi.smul_def] using h

theorem harmonic_arch_point (z : H) (hz : z ∈ harmonicArchSpace ν n)
    (φ : Q → ℂ) (hc : Continuous φ) (ha : ⇑z =ᵐ[Ω] φ) :
    harmonicArchPoint n φ := by
  have trans (g : TraceGroup F) :
      ⇑(R g z) =ᵐ[Ω] fun y => φ (quotientRight Λ g y) := by
    have hp : MeasurePreserving (quotientRight Λ g) Ω Ω :=
      quotientRight_preserving Λ ((finitePGLHaar F).prod (Measure.pi ν)) g
    filter_upwards [traceRight_ae (finitePGLHaar F) ν g z,hp.quasiMeasurePreserving.ae ha] with y h h₁
    exact h.trans h₁
  intro j y
  constructor
  · intro θ
    let a := ((1,Pi.mulSingle j (realClass (klRotation θ))) : TraceGroup F)
    have eq := trans a
    rw [show R a z = _ from (hz j).1 θ] at eq
    exact congrFun (Measure.eq_of_ae_eq
      (eq.symm.trans ((Lp.coeFn_smul _ z).trans (ha.const_smul (Complex.exp (θ*Complex.I)^(n j+1)))))
      (hc.comp ((quotientRight_joint Λ).comp (continuous_const.prodMk continuous_id)))
      (continuous_const.smul hc)) y
  let A := fun s : ℂ => ((1,Pi.mulSingle j (harmonicAffine s)⁻¹) : TraceGroup F)
  let b := fun s : ℂ => (((Real.sqrt (1+s.im):ℂ)^(n j+1))⁻¹)
  let f := fun (s : ℂ) y => b s * φ (quotientRight Λ (A s) y)
  have hA : Continuous (fun s : ↥harmonicUpper => A s) := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro k
    by_cases h : k = j
    · subst k
      simp only [Pi.mulSingle_eq_same]
      exact harmonic_affine_cont.inv
    simp only [Pi.mulSingle_eq_of_ne h]
    exact continuous_const
  have hb : Continuous (fun s : ↥harmonicUpper => b s) := by
    apply Continuous.inv₀
    · fun_prop
    exact fun s => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (show 0 < 1+s.val.im from s.property)).ne')
  have ho : IsOpen harmonicUpper := isOpen_lt continuous_const
    (continuous_const.add Complex.continuous_im)
  refine harmonic_eval_hol Ω _ f ?_ ?_ y ho (hz j).2
  · exact (hb.comp continuous_snd).mul (hc.comp ((quotientRight_joint Λ).comp
      ((hA.comp continuous_snd).prodMk continuous_fst)))
  intro s _
  exact (Lp.coeFn_smul (b s) (R (A s) z)).trans ((trans (A s)).const_smul (b s))


/-- Only vectors at a fixed finite level need a continuous realization.
The arithmetic identification tests a pointwise holomorphic function
on the quotient with its prescribed rotation and level invariance. -/
theorem harmonic_kl_point (W : Submodule ℂ H) (ev : ∀ j, Even (n j+1))
    (reps : ∀ N : Ideal (𝓞 F), N ≠ 0 → ContinuousReps (KLFixed ν (harmonicArchSpace ν n) N))
    (identify : ∀ N : Ideal (𝓞 F), N ≠ 0 → ∀ (φ : Q → ℂ), Continuous φ →
      harmonicArchPoint n φ →
      (∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight Λ (a,1) y) = φ y) →
      ∀ z : H, ⇑z =ᵐ[Ω] φ → z ∈ W) :
    KLOperatorLaw ν W n ev := by
  have law := harmonic_kl_weight ν (harmonicArchSpace ν n) n ev (fun _ h => h)
  intro hn N hN b hb hc bi hi
  have inc : KLFixed ν (harmonicArchSpace ν n) N ≤ KLFixed ν W N := by
    intro z hz
    refine ⟨?_,hz.2⟩
    let V := KLFixed ν (harmonicArchSpace ν n) N
    let h := reps N hN
    let φ := fun y => evaluation V h y ⟨z,hz⟩
    have cont : Continuous φ := evaluation_cont V h _
    have ae : ⇑z =ᵐ[Ω] φ := evaluation_ae V h ⟨z,hz⟩
    refine identify N hN φ cont (harmonic_arch_point ν n z hz.1 φ cont ae) ?_ z ae
    intro a ha y
    have e := rightEvaluation_ae (finitePGLHaar F) ν V h ⟨z,hz⟩ (a,1)
    change ⇑(R (a,1) z) =ᵐ[Ω] _ at e
    rw [hz.2 a ha] at e
    exact congrFun (Measure.eq_of_ae_eq (e.symm.trans ae)
      (rightEvaluation_cont (finitePGLHaar F) ν V h ⟨z,hz⟩ (a,1)) cont) y
  obtain ⟨hr,hk⟩ := law hn N hN b hb hc bi hi
  refine ⟨hr.trans inc,fun z hz => hk ?_⟩
  rw [Submodule.mem_orthogonal] at hz ⊢
  exact fun w hw => hz w (inc hw)

end QuadraticTwists.Hilbert.Hecke
