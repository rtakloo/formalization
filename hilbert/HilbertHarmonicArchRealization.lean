import HilbertHarmonicPolarAverage
import HilbertHarmonicPolarScale
import HilbertHarmonicPolarBump
import HilbertHarmonicPolarAssembly

/-! §24, v1 lines 5514–5515. Construct the real polar averaging law,
then simultaneously realize the holomorphic vectors smooth at finite
places. No level is selected for the resulting evaluation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Set
open scoped Classical Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable
  traceQuotientHausdorff traceQuotientOpens trace_product_haar trace_product_right
  traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_patch_haar (μ : Measure RealPGL) [μ.IsHaarMeasure] :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ∀ f : RealPGL → X, Continuous f → HasCompactSupport f → tsupport f ⊆ harmonicPatchTarget →
        (∫ g, f g ∂μ) = C • ∫ p in harmonicPatch,
          ((1+p.1.im)^2 : ℝ)⁻¹ • f (harmonicPatchMap p) := by
  obtain ⟨C,hc,h⟩ := harmonic_patch_scale_exists μ
  exact ⟨C,hc,fun X _ _ _ => h X (harmonic_patch_comparison μ)⟩

theorem harmonic_polar_chart (μ : Measure RealPGL) [μ.IsHaarMeasure] (n : ℕ)
    (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] :
    ∃ (b : RealPGL → ℂ) (P : Measure (ℝ × ℝ)), Continuous b ∧ HasCompactSupport b ∧
      IsProbabilityMeasure P ∧ (∀ᵐ p ∂P, 0 < p.1 ∧ p.1 < 1) ∧ harmonicPolarChart μ n b P Y := by
  obtain ⟨C,hc,h⟩ := harmonic_patch_haar μ
  exact harmonic_polar_assembly μ n Y ⟨C,hc,h Y⟩ (fun c hc => harmonic_polar_bump c hc Y)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ)
local notation "Ω" => traceVolume (finitePGLHaar F) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "m" => finitePGLHaar F
local notation "Λ" => MonoidHom.range (diagonalPGL F)
local notation "Q" => TraceQuotient F

theorem harmonic_arch_factorization : harmonicArchSpace ν n ≤ harmonicArchSmooth ν :=
  harmonic_arch_mean ν n (fun j => harmonic_polar_chart (ν j) (n j) (H))

theorem harmonic_level_reps :
    ∀ N : Ideal (𝓞 F), N ≠ 0 → ContinuousReps (KLFixed ν (harmonicArchSpace ν n) N) :=
  harmonic_polar_reps ν n (fun j => harmonic_polar_chart (ν j) (n j) (H))

theorem harmonic_kl_recognize (W : Submodule ℂ H) (ev : ∀ j, Even (n j+1))
    (identify : ∀ N : Ideal (𝓞 F), N ≠ 0 → ∀ (φ : Q → ℂ), Continuous φ →
      harmonicArchPoint n φ →
      (∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight Λ (a,1) y) = φ y) →
      ∀ z : H, ⇑z =ᵐ[Ω] φ → z ∈ W) :
    KLOperatorLaw ν W n ev :=
  harmonic_kl_point ν n W ev (harmonic_level_reps ν n) identify

/-- No prescribed finite level, only invariance in some identity neighborhood. -/
def harmonicFiniteSmooth : Submodule ℂ H where
  carrier := {z | z ∈ harmonicArchSpace ν n ∧
    ∀ᶠ g : FinitePGL F in 𝓝 1, R (g,1) z = z}
  zero_mem' := ⟨Submodule.zero_mem _,Eventually.of_forall fun _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    refine ⟨Submodule.add_mem _ hx hy,?_⟩
    filter_upwards [h,k] with g hg kg
    rw [map_add,hg,kg]
  smul_mem' := by
    rintro c x ⟨hx,h⟩
    refine ⟨Submodule.smul_mem _ c hx,?_⟩
    filter_upwards [h] with g hg
    rw [map_smul,hg]

theorem harmonic_finite_reps : ContinuousReps (harmonicFiniteSmooth ν n) := by
  intro z
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp z.property.2
  obtain ⟨h,h1,h0,hk,hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x:=(1:FinitePGL F))) ho.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr (singleton_subset_iff.mpr hu))
  let f := fun g => (h g : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp h.continuous
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro g hg
    exact subset_tsupport h (fun he => hg (by simp [f,he]))
  have ha := harmonic_finite_smooth ν f hf hs z.val (harmonic_arch_factorization ν n z.property.1)
  have eq (g : FinitePGL F) : f g • R (g,1) z.val = f g • z.val := by
    by_cases hg : g ∈ U
    · exact congrArg (fun x : H => f g • x) (hU hg)
    simp [f,h0 (show g ∈ Uᶜ from hg)]
  have hi := h.continuous.integrable_of_hasCompactSupport (μ:=m) hk
  have hp := integral_pos_of_integrable_nonneg_nonzero (x:=1) h.continuous hi
    (fun g => (hb g).1) (by rw [h1 (mem_singleton _)]; exact one_ne_zero)
  simp_rw [eq] at ha
  rw [integral_smul_const] at ha
  have hn : (∫ g, f g ∂m) ≠ 0 := by
    unfold f
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  have he := (continuousClasses Ω).smul_mem (∫ g, f g ∂m)⁻¹ ha
  rw [inv_smul_smul₀ hn] at he
  exact he


local notation "V" => harmonicFiniteSmooth ν n

theorem harmonic_finite_translate (a : FinitePGL F) (z : V) :
    R (a,1) z.val ∈ V := by
  have comm (g : InfinitePlace F → RealPGL) :
      R (1,g) (R (a,1) z.val) = R (a,1) (R (1,g) z.val) := by
    rw [← traceRight_mul,← traceRight_mul,Prod.mk_mul_mk,Prod.mk_mul_mk,
      one_mul,mul_one,mul_one,one_mul]
  constructor
  · intro j
    constructor
    · intro θ
      rw [comm,(z.property.1 j).1 θ,map_smul]
    let ρ := fun g : RealPGL => R (1,Pi.mulSingle j g)
    let L := (R (a,1)).toContinuousLinearEquiv
    have he : harmonicHolOrbit (n j) ρ (R (a,1) z.val) =
        L ∘ harmonicHolOrbit (n j) ρ z.val := by
      funext s
      simp only [harmonicHolOrbit,Function.comp_apply,ρ,comm,map_smul]
      rfl
    change DifferentiableOn ℂ (harmonicHolOrbit (n j) ρ (R (a,1) z.val)) harmonicUpper
    rw [he]
    exact L.differentiable.comp_differentiableOn (z.property.1 j).2
  have ht : Tendsto (fun b : FinitePGL F => a⁻¹ * b * a) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun b : FinitePGL F => a⁻¹ * b * a) := by fun_prop
    simpa using (hc.continuousAt (x:=1)).tendsto
  filter_upwards [ht.eventually z.property.2] with b hb
  have e : ((b,1) : TraceGroup F) * (a,1) = (a,1) * (a⁻¹ * b * a,1) := by
    simp [Prod.mk_mul_mk,← mul_assoc]
  rw [← traceRight_mul,e,traceRight_mul,hb]

def harmonicRealization : V →ₗ[ℂ] C(Q,ℂ) where
  toFun z := ⟨fun y => evaluation (V) (harmonic_finite_reps ν n) y z,
    evaluation_cont (V) (harmonic_finite_reps ν n) z⟩
  map_add' z w := by
    ext y
    exact map_add (evaluation (V) (harmonic_finite_reps ν n) y) z w
  map_smul' c z := by
    ext y
    exact map_smul (evaluation (V) (harmonic_finite_reps ν n) y) c z

theorem harmonic_realization_ae (z : V) :
    ⇑z.val =ᵐ[Ω] harmonicRealization ν n z :=
  evaluation_ae (V) (harmonic_finite_reps ν n) z

theorem harmonic_realization_injective :
    Function.Injective (harmonicRealization ν n) := by
  intro z w e
  apply Subtype.ext
  apply Lp.ext
  have h := harmonic_realization_ae ν n z
  rw [e] at h
  exact h.trans (harmonic_realization_ae ν n w).symm

theorem harmonic_realization_point (z : V) :
    harmonicArchPoint n (harmonicRealization ν n z) :=
  harmonic_arch_point ν n z.val z.property.1 _ (harmonicRealization ν n z).continuous
    (harmonic_realization_ae ν n z)

theorem harmonic_realization_translate (a : FinitePGL F) (z : V) (y : Q) :
    harmonicRealization ν n ⟨R (a,1) z.val,harmonic_finite_translate ν n a z⟩ y =
      harmonicRealization ν n z (quotientRight Λ (a,1) y) := by
  let w : V := ⟨R (a,1) z.val,harmonic_finite_translate ν n a z⟩
  exact congrFun (rightEvaluation_unique m ν (V) (harmonic_finite_reps ν n) z (a,1)
    (harmonicRealization ν n w).continuous (harmonic_realization_ae ν n w)) y

theorem harmonic_level_incl (N : Ideal (𝓞 F)) (hn : N ≠ 0) :
    KLFixed ν (harmonicArchSpace ν n) N ≤ V := by
  intro z hz
  exact ⟨hz.1,Filter.eventually_of_mem
    ((harmonic_global_level N hn).1.mem_nhds (harmonic_kl_one N)) (fun g hg => hz.2 g hg)⟩

theorem harmonic_realization_level (N : Ideal (𝓞 F)) (z : V) :
    z.val ∈ KLFixed ν (harmonicArchSpace ν n) N ↔
      ∀ a ∈ KLLevelSet N, ∀ y, harmonicRealization ν n z (quotientRight Λ (a,1) y) =
        harmonicRealization ν n z y := by
  constructor
  · intro hz a ha y
    have e : (⟨R (a,1) z.val,harmonic_finite_translate ν n a z⟩ : V) = z :=
      Subtype.ext (hz.2 a ha)
    rw [← harmonic_realization_translate,e]
  intro h
  refine ⟨z.property.1,fun a ha => ?_⟩
  have e : (⟨R (a,1) z.val,harmonic_finite_translate ν n a z⟩ : V) = z := by
    apply harmonic_realization_injective ν n
    apply ContinuousMap.ext
    intro y
    rw [harmonic_realization_translate,h a ha]
  exact congrArg Subtype.val e

end QuadraticTwists.Hilbert.Hecke
