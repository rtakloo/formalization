import HilbertTraceUnimodular
import HilbertHarmonicSchmidtTests
import HilbertTTSmoothKirillov

/-! §23, v1 lines 5199–5206. Construct the normalized projective place
from unitary representations with Kirillov isometries and Plancherel inversion.
Only the smooth representatives have pointwise transformation laws. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical ComplexConjugate
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "d₀" => localExponent (differentIdeal ℤ (𝓞 F)) w

theorem harmonic_projective_right : (localPGLHaar w).IsMulRightInvariant :=
  reversing_unimodular _ local_involutions

structure HarmonicUnitarySystem where
  Ω : Type
  X : Ω → Type
  [nr : ∀ i, NormedAddCommGroup (X i)]
  [ip : ∀ i, InnerProductSpace ℂ (X i)]
  [cp : ∀ i, CompleteSpace (X i)]
  ρ : ∀ i, LocalPGL K → X i ≃L[ℂ] X i
  rep : ∀ i g x v, ρ i (g*x) v = ρ i g (ρ i x v)
  cont : ∀ i v, Continuous fun g => ρ i g v
  norm : ∀ i g v, ‖ρ i g v‖ = ‖v‖

attribute [local instance] HarmonicUnitarySystem.nr HarmonicUnitarySystem.ip HarmonicUnitarySystem.cp

variable (R : HarmonicUnitarySystem w)

def harmonicProjectiveDual : TestDual where
  G := LocalPGL K
  μ := localPGLHaar w
  right := harmonic_projective_right w
  Ω := R.Ω
  X := R.X
  ρ := R.ρ
  rep := R.rep
  cont := R.cont
  norm := R.norm

def harmonicProjectiveN (b : K) := pglAtHomeo w (unipAt w b)

def harmonicProjectiveDelta : K := (harmonicInverseUniformizer w).val ^ d₀

theorem harmonic_projective_delta : ‖harmonicProjectiveDelta w‖ = q ^ d₀ := by
  rw [harmonicProjectiveDelta,norm_pow]
  exact congrArg (fun x : ℝ => x ^ d₀) (harmonic_inverse_uniformizer w).choose_spec

def harmonicProjectivePsi (x : K) := mixedTraceChar w (harmonicProjectiveDelta w * x)

theorem harmonic_projective_N_cont : Continuous (harmonicProjectiveN w) := by
  apply (pglAtHomeo w).continuous.comp (f := unipAt w)
  unfold unipAt
  apply (show Continuous (projAt w) from continuous_coinduced_rng).comp
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem harmonic_projective_N_add (a b : K) :
    harmonicProjectiveN w (a+b) = harmonicProjectiveN w a * harmonicProjectiveN w b := by
  unfold harmonicProjectiveN unipAt
  rw [← pglAt_mul]
  congr 2
  apply Subtype.ext
  change !![1,a+b;0,1] = (!![1,a;0,1] : LocalMat K) * !![1,b;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem harmonic_projective_N_inv (b : K) :
    (harmonicProjectiveN w b)⁻¹ = harmonicProjectiveN w (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← harmonic_projective_N_add,add_neg_cancel]
  apply mul_left_cancel (a := harmonicProjectiveN w 0)
  rw [← harmonic_projective_N_add,add_zero,mul_one]

theorem harmonic_projective_psi_lc : IsLocallyConstant (harmonicProjectivePsi w) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  unfold harmonicProjectivePsi
  have h := mixed_trace_exact w
  have he := h.add (harmonicProjectiveDelta w * (y-x)) (harmonicProjectiveDelta w * x)
  rw [← mul_add,sub_add_cancel,h.trivial (harmonicProjectiveDelta w * (y-x)) (by
    rw [norm_mul,harmonic_projective_delta]
    exact mul_le_of_le_one_right (by positivity) hy),one_mul] at he
  exact he

variable (ν : Measure (fieldAt w))

def harmonicSmoothRep (f : K → ℂ) : K → ℂ :=
  if h : ∃ g, IsLocallyConstant g ∧ g =ᵐ[ν] f then h.choose else f

theorem harmonic_smooth_ae (f : K → ℂ) : harmonicSmoothRep w ν f =ᵐ[ν] f := by
  unfold harmonicSmoothRep
  split
  next h => exact h.choose_spec.2
  next => exact EventuallyEq.rfl

theorem harmonic_smooth_eq [ν.IsOpenPosMeasure] (f g : K → ℂ)
    (hg : IsLocallyConstant g) (he : f =ᵐ[ν] g) : harmonicSmoothRep w ν f = g := by
  have h : ∃ g, IsLocallyConstant g ∧ g =ᵐ[ν] f := ⟨g,hg,he.symm⟩
  rw [harmonicSmoothRep,dif_pos h]
  exact (Continuous.ae_eq_iff_eq ν h.choose_spec.1.continuous hg.continuous).mp
    (h.choose_spec.2.trans he)

variable [SFinite ν] (W : ∀ i, R.X i →ₗᵢ[ℂ] Lp ℂ 2 ν)
  (hn : ∀ i b v, ∀ᵐ x ∂ν, W i (R.ρ i (harmonicProjectiveN w b) v) x =
    harmonicProjectivePsi w (x*b) * W i v x)

def harmonicProjectiveAction (law : ∀ i b v, ∀ᵐ x ∂ν, W i (R.ρ i (harmonicProjectiveN w b) v) x =
    harmonicProjectivePsi w (x*b) * W i v x) :
    KirillovAction w (harmonicProjectiveDual w R) (harmonicProjectivePsi w) where
  N := harmonicProjectiveN w
  continuous := harmonic_projective_N_cont w
  ν := ν
  W := fun i v => harmonicSmoothRep w ν (W i v)
  product := by
    intro i a b
    refine (L2.integrable_inner (𝕜 := ℂ) (W i a) (W i b)).congr ?_
    filter_upwards [harmonic_smooth_ae w ν (W i a),harmonic_smooth_ae w ν (W i b)] with x ha hb
    rw [ha,hb,RCLike.inner_apply,mul_comm]
  iso := by
    intro i a b
    refine ((W i).inner_map_map a b).symm.trans ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [harmonic_smooth_ae w ν (W i a),harmonic_smooth_ae w ν (W i b)] with x ha hb
    rw [ha,hb,RCLike.inner_apply,mul_comm]
  action := by
    intro i b v
    refine (harmonic_smooth_ae w ν (W i (R.ρ i (harmonicProjectiveN w b) v))).trans ?_
    filter_upwards [law i b v,harmonic_smooth_ae w ν (W i v)] with x hx hv
    rw [hx,hv]

variable (inv : ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun y => a*y) ν ν)
  (density : ν.restrict (unitShell w) =
    ENNReal.ofReal (1-(Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)⁻¹ •
      (localHaar w.maximalIdeal).restrict (unitShell w))

omit [SFinite ν] in
include inv density in
theorem harmonic_projective_positive : ν.IsOpenPosMeasure := by
  constructor
  intro U hu h
  have hn : ∃ x ∈ U, x ≠ 0 := by
    obtain ⟨x,hx⟩ := h
    by_cases hx0 : x = 0
    · subst x
      let a : K := (harmonicInverseUniformizer w).val⁻¹
      have hq : (1:ℝ) < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
      have ha : ‖a‖ < 1 := by
        unfold a harmonicInverseUniformizer
        rw [norm_inv,(harmonic_inverse_uniformizer w).choose_spec]
        exact inv_lt_one_of_one_lt₀ hq
      obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).eventually
        (hu.mem_nhds hx)).exists
      exact ⟨a^n,hn,pow_ne_zero _ (inv_ne_zero (harmonicInverseUniformizer w).ne_zero)⟩
    exact ⟨x,hx,hx0⟩
  obtain ⟨x,hU,hx⟩ := hn
  let S := (fun y => x*y) ⁻¹' U
  have he : ν S = ν U := (inv x hx).measure_preimage hu.measurableSet.nullMeasurableSet
  rw [← he]
  have hs : IsOpen S := hu.preimage (continuous_const.mul continuous_id)
  have hm : localHaar w.maximalIdeal (S ∩ unitShell w) ≠ 0 :=
    (hs.inter (tt_unit_open w)).measure_ne_zero _ ⟨1,by simpa [S],norm_one⟩
  have hq : (1:ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hi : ν (S ∩ unitShell w) ≠ 0 := by
    rw [← Measure.restrict_apply hs.measurableSet,density,Measure.smul_apply,
      Measure.restrict_apply hs.measurableSet,smul_eq_mul]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)))).ne' hm
  exact fun hz => hi (measure_mono_null Set.inter_subset_left hz)

variable (h : ∀ i, R.X i) (hu : ∀ i, ‖h i‖ = 1)
  (hv : ∀ i, (W i (h i) : fieldAt w → ℂ) =ᵐ[ν] unitIndicator w)
local notation "D₀" => harmonicProjectiveDual w R

omit [SFinite ν] in
include hv inv density in
theorem harmonic_projective_vector (i : R.Ω) :
    harmonicSmoothRep w ν (W i (h i)) = unitIndicator w := by
  letI := harmonic_projective_positive w ν inv density
  exact harmonic_smooth_eq w ν _ _ (tt_unit_indicator_lc w) (hv i)

def harmonicProjectiveAmbient (law : ∀ i b v, ∀ᵐ x ∂ν, W i (R.ρ i (harmonicProjectiveN w b) v) x =
    harmonicProjectivePsi w (x*b) * W i v x)
    (scale : ∀ a : K, a ≠ 0 → MeasurePreserving (fun y => a*y) ν ν)
    (mass : ν.restrict (unitShell w) = ENNReal.ofReal (1-q⁻¹)⁻¹ •
      (localHaar w.maximalIdeal).restrict (unitShell w))
    (unit : ∀ i, ‖h i‖ = 1)
    (vec : ∀ i, (W i (h i) : K → ℂ) =ᵐ[ν] unitIndicator w) :
    AmbientModel w D₀ (harmonicProjectivePsi w) (harmonicProjectiveAction w R ν W law) h where
  e := (pglAtHomeo w).toEquiv
  mul := pglAt_mul w
  unip := fun _ => rfl
  unit := unit
  inv := scale
  density := mass
  vector := harmonic_projective_vector w R ν W scale mass h vec
  action := by
    intro i b y
    letI := harmonic_projective_positive w ν scale mass
    change harmonicSmoothRep w ν (W i (R.ρ i (harmonicProjectiveN w b)⁻¹ (h i))) y =
      _ * harmonicSmoothRep w ν (W i (h i)) y
    rw [harmonic_projective_vector w R ν W scale mass h vec,harmonic_projective_N_inv]
    apply congrFun (harmonic_smooth_eq w ν _
      (fun z => harmonicProjectivePsi w (-b*z) * unitIndicator w z)
      (((harmonic_projective_psi_lc w).comp_continuous (continuous_const.mul continuous_id)).mul
        (tt_unit_indicator_lc w)) _)
    filter_upwards [law i (-b) (h i),vec i] with z hz hzz
    rw [hz,hzz,mul_comm z]

def harmonicProjectivePlace [mo : MeasurableSpace R.Ω] (pl : Measure R.Ω)
    (hp : @PlancherelLaw D₀ mo pl)
    (dilation : ∀ i (y : K) (hy : y ≠ 0), ∀ᵐ z ∂ν,
      W i (R.ρ i (pglAtHomeo w (projAt w ⟨diagAt w y,by
        simp [diagAt,Matrix.det_fin_two,hy]⟩))⁻¹ (h i)) z =
        unitIndicator w (z/y)) :
    TracePlace w (mixedTraceChar w) d₀ where
  D := harmonicProjectiveDual w R
  ψ := harmonicProjectivePsi w
  P := harmonicProjectiveAction w R ν W hn
  h := h
  H := harmonicProjectiveAmbient w R ν W h hn inv density hu hv
  homeo := (pglAtHomeo w).isHomeomorph
  mo := mo
  pl := pl
  hp := hp
  B := {
    f := fun _ => 0
    smooth := ⟨IsLocallyConstant.const 0,HasCompactSupport.zero⟩
    A := fun _ => 0
    action := fun i v => by simp }
  Δ := harmonicProjectiveDelta w
  hd := harmonic_projective_delta w
  hψ := fun _ => rfl
  dilate := by
    intro i y hy z
    letI := harmonic_projective_positive w ν inv density
    exact (congrFun (harmonic_smooth_eq w ν _
      (fun t => unitIndicator w (t/y))
      ((tt_unit_indicator_lc w).comp_continuous (continuous_id.div_const y))
      (dilation i y hy)) z).trans
      (congrFun (harmonic_projective_vector w R ν W inv density h hv i) (z/y)).symm

end QuadraticTwists.Hilbert.Hecke

