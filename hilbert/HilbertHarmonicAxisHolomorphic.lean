import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.TaylorSeries
import HilbertHarmonicAxisDecay
import HilbertHarmonicDilationGrowth
import HilbertHarmonicConstantTranslate

/-! §30, v1 lines 7022–7035. The classical holomorphic function
of the rational adelic vector, with period one and the normalization
used on the Fricke axis. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Set Complex
open scoped Classical Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
local notation "G" => TraceGroup ℚ
local notation "Q" => TraceQuotient ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

def harmonicRealLift (s : ℂ) : G := (1,fun _ => (harmonicAffine s)⁻¹)
def harmonicRealShift (x : ℝ) : G := (1,fun _ => realClass (axisUnit x))
def harmonicUpperAxis (n : ℕ) (φ : Q → ℂ) (z : ℂ) :=
  ((Real.sqrt z.im : ℂ)^(2*n+1+1))⁻¹ * φ (q (harmonicRealLift (z-I)))

theorem harmonic_real_lift_single (j : InfinitePlace ℚ) (s : ℂ) :
    harmonicRealLift s = (1,Pi.mulSingle j (harmonicAffine s)⁻¹) := by
  apply Prod.ext
  · rfl
  funext k
  rw [Subsingleton.elim k j]
  simp [harmonicRealLift]

theorem harmonic_real_lift_add (s : ℂ) (hs : s ∈ harmonicUpper) (x : ℝ) :
    harmonicRealLift (s+x) = harmonicRealShift x * harmonicRealLift s := by
  simp only [harmonicRealLift,harmonicRealShift,harmonic_translate_affine s hs x,
    Prod.mk_mul_mk,one_mul]
  rfl

theorem harmonic_real_lift_axis (t : ℝ) (ht : 0 < t) :
    harmonicRealLift (t*I-I) = harmonicAxisPoint t := by
  have he : 1+(t*I-I).im = t := by simp
  apply Prod.ext
  · rfl
  funext k
  change (harmonicAffine (t*I-I))⁻¹ = if h : 0 < t then mellinDiag t h.ne' else 1
  rw [dif_pos ht,inv_eq_iff_mul_eq_one,harmonicAffine,dif_pos (show 0 < 1+(t*I-I).im by rwa [he]),
    mellinDiag,← map_mul]
  apply (QuotientGroup.eq_one_iff (N:=realScalars) _).mpr
  refine ⟨Units.mk0 t ht.ne',?_⟩
  rw [Units.val_mul]
  change harmonicAffineMat (t*I-I) * !![t,0;0,1] = t • (1 : RealMat)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [harmonicAffineMat,Matrix.mul_apply,Fin.sum_univ_two]

theorem harmonic_axis_unipotent_level (N : Ideal (𝓞 ℚ)) :
    finiteDiagonal ℚ (localClass (axisUnit (1:ℚ))) ∈ KLLevelSet N := by
  intro w
  rw [kOneImage_eq]
  let a : InvertibleAt w := ⟨(axisUnit (1:fieldAt w)).val,by simp [axisUnit,Matrix.det_fin_two]⟩
  refine ⟨a,?_,?_⟩
  · change levelRep w _ a
    simp [levelRep,a,axisUnit,Matrix.det_fin_two]
  change localClass (detUnit a) = localClass (mapUnits₂ (finiteEmbedding w) (axisUnit (1:ℚ)))
  rw [axisUnit_map,map_one]
  exact congrArg localClass (Units.ext rfl)

theorem harmonic_axis_period (n : ℕ) (φ : Q → ℂ) (N : Ideal (𝓞 ℚ))
    (lev : ∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight (diagonalPGL ℚ).range (a,1) y) = φ y) :
    Function.Periodic (harmonicUpperAxis n φ) 1 := by
  let γ := localClass (axisUnit (1:ℚ))
  let a := finiteDiagonal ℚ γ
  have hγ (s : ℂ) : diagonalPGL ℚ γ * harmonicRealLift s =
      harmonicRealShift 1 * harmonicRealLift s * (a,1) := by
    apply Prod.ext
    · change a * 1 = 1 * 1 * a
      simp
    funext j
    change realClass (mapUnits₂ (realEmbedding j) (axisUnit (1:ℚ))) * (harmonicAffine s)⁻¹ =
      realClass (axisUnit 1) * (harmonicAffine s)⁻¹ * 1
    rw [axisUnit_map,map_one,mul_one]
  intro z
  unfold harmonicUpperAxis
  rw [add_im,one_im,add_zero,show z+1-I = z-I+(↑(1:ℝ):ℂ) by simp; ring]
  by_cases h : z-I ∈ harmonicUpper
  · rw [harmonic_real_lift_add _ h]
    have e := leftProjection_smul (diagonalPGL ℚ).range ⟨_,⟨γ,rfl⟩⟩ (harmonicRealLift (z-I))
    have hd : q (diagonalPGL ℚ γ * harmonicRealLift (z-I)) = q (harmonicRealLift (z-I)) := e
    have ha := lev a (harmonic_axis_unipotent_level N)
      (q (harmonicRealShift 1 * harmonicRealLift (z-I)))
    rw [quotientRight_project,← hγ,hd] at ha
    rw [ha]
  have hn : ¬ 0 < 1+(z-I).im := h
  simp at hn
  simp [Real.sqrt_eq_zero_of_nonpos hn]

theorem harmonic_upper_hol (n : ℕ) (φ : Q → ℂ)
    (hp : harmonicArchPoint (fun _ => 2*n+1) φ) :
    DifferentiableOn ℂ (harmonicUpperAxis n φ) {z | 0 < z.im} := by
  let j := Classical.arbitrary (InfinitePlace ℚ)
  have hd := (hp j (q 1)).2
  simp only [quotientRight_project,one_mul,← harmonic_real_lift_single] at hd
  have hsub : MapsTo (fun z => z-I) {z : ℂ | 0 < z.im} harmonicUpper := by
    intro z hz
    change 0 < 1+(z-I).im
    simpa using (show 0 < z.im from hz)
  simpa [harmonicUpperAxis,Function.comp_def] using
    hd.comp ((differentiable_id.sub_const I).differentiableOn) hsub

theorem harmonic_upper_axis (n : ℕ) (φ : Q → ℂ) {t : ℝ} (ht : 0 < t) :
    harmonicUpperAxis n φ (t*I) =
      ((t:ℂ)^(n+1))⁻¹ * φ (q (harmonicAxisPoint t)) := by
  rw [harmonicUpperAxis,harmonic_real_lift_axis t ht,show (t*I).im = t by simp,
    show 2*n+1+1 = 2*(n+1) by omega,pow_mul,← ofReal_pow,Real.sq_sqrt ht.le]

theorem harmonic_real_shift_cont : Continuous harmonicRealShift := by
  have hu : Continuous (fun x : ℝ => (axisUnit x).val) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [axisUnit] <;> fun_prop
  have hv : Continuous (fun x : ℝ => axisUnit x) := by
    refine Units.continuous_iff.mpr ⟨hu,?_⟩
    change Continuous (fun x : ℝ => (axisUnit (-x)).val)
    exact hu.comp continuous_neg
  have hc : Continuous realClass := continuous_quot_mk
  apply continuous_const.prodMk
  exact continuous_pi fun _ => hc.comp hv

theorem harmonic_strip_lift (j : InfinitePlace ℚ) {z : ℂ} (hz : 0 < z.im) :
    harmonicRealLift (z-I) = harmonicRealShift z.re * harmonicDilation j (Real.sqrt z.im) := by
  let s := (((z.im-1:ℝ):ℂ)*I)
  have e : z-I = s + (z.re:ℂ) := by apply Complex.ext <;> simp [s]
  have hs : s ∈ harmonicUpper := by
    change 0 < 1+s.im
    simpa [s] using hz
  rw [e,harmonic_real_lift_add s hs,harmonic_real_lift_single j,harmonicDilation,Real.sq_sqrt hz.le]

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure] (n : ℕ)
local notation "V" => harmonicFiniteSmooth ν (fun _ => 2*n+1)

theorem harmonic_upper_strip (v : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.im → |z.re| ≤ 1 →
      ‖harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) v) z‖ ≤ C / Real.sqrt z.im := by
  let j := Classical.arbitrary (InfinitePlace ℚ)
  obtain ⟨C,hC,hg⟩ := harmonic_realization_growth ν (fun _ => 2*n+1) v j
    ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).image harmonic_real_shift_cont)
  refine ⟨C,hC,fun z hz hx => ?_⟩
  have hy : 1 ≤ Real.sqrt z.im := by simpa using Real.sqrt_le_sqrt hz
  have hp : 0 < Real.sqrt z.im := zero_lt_one.trans_le hy
  rw [harmonicUpperAxis,harmonic_strip_lift j (zero_lt_one.trans_le hz),
    norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left (hg _ hy _ ⟨_,abs_le.mp hx,rfl⟩) (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ (pow_pos hp _),← mul_div_assoc,le_div_iff₀ hp]
  have hpow := pow_le_pow_right₀ hy (show 2 ≤ 2*n+1+1 by omega)
  calc
    _ = Real.sqrt z.im ^ 2 * C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow hC

open Filter Function.Periodic
local notation "I∞" => comap Complex.im atTop

theorem harmonic_strip_zero (f : ℂ → ℂ) (per : Function.Periodic f 1)
    (bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.im → |z.re| ≤ 1 →
      ‖f z‖ ≤ C / Real.sqrt z.im) :
    ZeroAtFilter I∞ f := by
  obtain ⟨C,_,hc⟩ := bound
  have ht : Tendsto Complex.im I∞ atTop := tendsto_comap
  have hsq : Tendsto (fun z : ℂ => Real.sqrt z.im) I∞ atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b^2))] with z hz
    exact Real.le_sqrt_of_sq_le hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop (a:=C) hsq)
  filter_upwards [ht.eventually (eventually_ge_atTop (1:ℝ))] with z hz
  let w := z - (↑⌊z.re⌋:ℂ)*1
  have hw : w.im = z.im := by simp [w]
  have hr : w.re = Int.fract z.re := by simp only [w,mul_one,sub_re,Complex.intCast_re,Int.fract]
  have h : |w.re| ≤ 1 := by
    rw [hr,abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have e := hc w (hw.symm ▸ hz) h
  rw [hw,show f w = f z from per.sub_int_mul_eq _] at e
  exact e

/-- Index i corresponds to the positive Fourier frequency i+1. -/
def harmonicQCoefficient (f : ℂ → ℂ) (i : ℕ) :=
  (↑(Nat.factorial (i+1)) : ℂ)⁻¹ * iteratedDeriv (i+1) (cuspFunction 1 f) 0

theorem harmonic_q_hol (f : ℂ → ℂ) (per : Function.Periodic f 1)
    (hol : DifferentiableOn ℂ f {z | 0 < z.im}) (hz : ZeroAtFilter I∞ f) :
    DifferentiableOn ℂ (cuspFunction 1 f) (Metric.ball 0 1) := by
  let F := cuspFunction 1 f
  have hp : Function.Periodic f ((1:ℝ):ℂ) := by simpa
  have hh {z : ℂ} (h : 0 < z.im) : DifferentiableAt ℂ f z :=
    hol.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds h)
  have he : ∀ᶠ z in I∞, DifferentiableAt ℂ f z :=
    (tendsto_comap (f:=Complex.im) (x:=atTop)).eventually (eventually_gt_atTop (0:ℝ))
      |>.mono (fun _ h => hh h)
  have hq (z : ℂ) : qParam 1 z ∈ Metric.ball (0:ℂ) 1 ↔ 0 < z.im := by
    simpa [Metric.mem_ball] using norm_qParam_lt_iff (h:=1) one_pos 0 z
  have hd : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    intro w hw
    by_cases h : w = 0
    · subst w
      exact (differentiableAt_cuspFunction_zero one_pos hp he hz.boundedAtFilter).differentiableWithinAt
    have e := qParam_right_inv (h:=1) one_ne_zero h
    have h' := (hq (invQParam 1 w)).mp (e.symm ▸ hw)
    have hdiff := differentiableAt_cuspFunction one_ne_zero hp (hh h')
    rw [e] at hdiff
    exact hdiff.differentiableWithinAt
  exact hd

theorem harmonic_q_expansion (f : ℂ → ℂ) (per : Function.Periodic f 1)
    (hol : DifferentiableOn ℂ f {z | 0 < z.im}) (hz : ZeroAtFilter I∞ f) :
    harmonicFourierAxis (harmonicQCoefficient f) (fun t => f (t*I)) := by
  let F := cuspFunction 1 f
  have hp : Function.Periodic f ((1:ℝ):ℂ) := by simpa
  have hq (z : ℂ) : qParam 1 z ∈ Metric.ball (0:ℂ) 1 ↔ 0 < z.im := by
    simpa [Metric.mem_ball] using norm_qParam_lt_iff (h:=1) one_pos 0 z
  have hd := harmonic_q_hol f per hol hz
  let a := fun i : ℕ => (↑(Nat.factorial (i+1)) : ℂ)⁻¹ * iteratedDeriv (i+1) F 0
  change harmonicFourierAxis a _
  intro t ht
  have hv : 0 < ((t:ℂ)*I).im := by simpa using (show 0 < t from ht)
  let w := qParam 1 (t*I)
  let b := fun i : ℕ => (↑(Nat.factorial i) : ℂ)⁻¹ • (w-0)^i • iteratedDeriv i F 0
  have hb : HasSum b (f (t*I)) := by
    have h := Complex.hasSum_taylorSeries_on_ball hd ((hq _).mpr hv)
    exact (eq_cuspFunction one_ne_zero hp (t*I)) ▸ h
  have h0 : F 0 = 0 := cuspFunction_zero_of_zero_at_inf one_pos hz
  have hb0 : b 0 = 0 := by simp [b,h0]
  have htail : HasSum (fun i => b (i+1)) (f (t*I)) := by
    rw [hasSum_nat_add_iff]
    simpa only [Finset.sum_range_one,hb0,add_zero] using hb
  have eq (i : ℕ) : harmonicFourierTerm a i t = b (i+1) := by
    have hw : w^(i+1) = (Real.exp (-(2*Real.pi*((i:ℝ)+1))*t) : ℂ) := by
      unfold w qParam
      rw [← exp_nat_mul,ofReal_exp]
      congr 1
      push_cast
      linear_combination (2*Real.pi*((i:ℂ)+1)*t)*I_sq
    simp only [harmonicFourierTerm,b,a,sub_zero,smul_eq_mul,hw]
    ring
  simp only [eq]
  exact htail

theorem harmonic_axis_fourier (v : V) (N : Ideal (𝓞 ℚ))
    (hv : v.val ∈ KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N) :
    harmonicFourierAxis (harmonicQCoefficient (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) v))) (fun t =>
      ((t:ℂ)^(n+1))⁻¹ * harmonicRealization ν (fun _ => 2*n+1) v (q (harmonicAxisPoint t))) := by
  let φ : Q → ℂ := harmonicRealization ν (fun _ => 2*n+1) v
  have per := harmonic_axis_period n φ N
    ((harmonic_realization_level ν (fun _ => 2*n+1) N v).mp hv)
  have hol := harmonic_upper_hol n φ (harmonic_realization_point ν (fun _ => 2*n+1) v)
  have ha := harmonic_q_expansion _ per hol
    (harmonic_strip_zero _ per (harmonic_upper_strip ν n v))
  intro t ht
  have h := ha t ht
  dsimp only at h
  rw [harmonic_upper_axis n φ ht] at h
  exact h

variable {τ : ∀ v : FinitePlace ℚ, fieldAt v → ℂ} {d : FinitePlace ℚ → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (σ : ∀ v, (M v).D.Ω)
    (E : Finset (FinitePlace ℚ))
    (Φ : Q → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)

theorem harmonic_axis_eval_fourier (u : ∀ v : E, (M v).D.X (σ v))
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hc : Continuous (fun y => Φ y u))
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u) :
    harmonicFourierAxis (harmonicQCoefficient (harmonicUpperAxis n (fun y => Φ y u)))
      (fun t => harmonicAxisEval M σ E Φ n t u) := by
  let z : V := ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have he : ⇑(harmonicRealization ν (fun _ => 2*n+1) z) = (fun y => Φ y u) :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) z).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) z).continuous hc
  have ha := harmonic_axis_fourier ν n z N v.property
  rw [he] at ha
  exact ha

end QuadraticTwists.Hilbert.Hecke
