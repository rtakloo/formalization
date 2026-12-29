import HilbertHarmonicLevelSum
import HilbertHarmonicCoefficientInsertion
import HilbertHarmonicArchRealization
import HilbertTTRealSmoothDisk
import HilbertTTRealIntegrable

/-! §24, lines 5514–5515. Holomorphy of the packet tensors from
one disk model per real place. The model need not be the local
space used by the packet, since the normalized scalar coefficients
give bounded intertwiners by WW-F618. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar

theorem harmonic_vector_hol {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] {μ : Measure RealPGL} {k : ℕ}
    {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X} (h : LowestInput μ k ρ v)
    (line : ∀ w : X, (∀ θ : ℝ, ρ (realClass (klRotation θ)) w =
      Complex.exp (θ*Complex.I)^(k+1) • w) → ∃ c : ℂ, w = c • v) :
    DifferentiableOn ℂ (harmonicHolOrbit k ρ v) harmonicUpper := by
  letI := h.haar
  have e := tt_frame_lowest h line
  rw [ttRealFrame,tt_analysis_lowest h] at e
  have d := harmonic_image_lowest μ k h.even ρ h.rep v h.cont
    (tt_real_projector_integrable μ h.weight h.even)
  rw [e] at d
  exact harmonic_affine_holomorphic k ρ h.rep v d

theorem harmonic_vector_transfer {X Y : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure RealPGL} {k : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X}
    (h : LowestInput μ k ρ v) (B : HilbertBasis (Bool × ℕ) ℂ X)
    (rot : ∀ b r θ, ttDiskOrbit ρ (B (b,r)) θ = Complex.exp (θ*ttDiskRate k b r) • B (b,r))
    (σ : RealPGL → Y ≃ₗᵢ[ℂ] Y) (T : X →L[ℂ] Y)
    (inter : ∀ g x, T (ρ g x) = σ g (T x)) :
    (∀ θ : ℝ, σ (realClass (klRotation θ)) (T v) =
      Complex.exp (θ*Complex.I)^(k+1) • T v) ∧
    DifferentiableOn ℂ (harmonicHolOrbit k σ (T v)) harmonicUpper := by
  constructor
  · intro θ
    rw [← inter,lowest_rotation_vector h,map_smul]
  have eq : harmonicHolOrbit k σ (T v) = T ∘ harmonicHolOrbit k ρ v := by
    funext s
    simp only [harmonicHolOrbit,Function.comp_apply,inter,map_smul]
  rw [eq]
  exact T.differentiable.comp_differentiableOn (harmonic_vector_hol h (tt_disk_lowest B rot h))

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ)
local notation "m" => finitePGLHaar F
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν

theorem harmonic_arch_from_coeff (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (v : H) (coeff : ∀ j, harmonicArchCoefficient ν n v j) :
    v ∈ harmonicArchSpace ν n := by
  intro j
  obtain ⟨X,grp,ip,cp,ρ,u,B,T,h,rot,e,inter⟩ :=
    harmonic_disk_from_coeff ν n v j (model j) (coeff j)
  rw [← e]
  exact harmonic_vector_transfer h B rot (fun g => U (harmonicArch j g)) T inter

variable {ι : Type} {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
variable (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)

theorem harmonic_packet_arch (he : P.ρ = U)
    (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (i : l) (u : BadVectors E τ L component i.val) :
    P.vector i u ∈ harmonicArchSpace ν n :=
  harmonic_arch_from_coeff ν n model _ (harmonic_packet_arch_coeff ν n P he i u)

/- Membership on the entire packet span at the exact level.
There is no requirement that a multiplier be nonzero. -/
set_option maxHeartbeats 1500000 in
theorem harmonic_packet_low (he : P.ρ = U)
    (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S) :
    (∀ i u, P.fixedVector A i u ∈ harmonicLevelSum ν n) ∧
    P.fixedSpan A ≤ KLFixed ν (harmonicLevelSum ν n) (wwLevelIdeal E A.R) := by
  have low : ∀ i u, P.fixedVector A i u ∈ harmonicArchSpace ν n :=
    fun i u => harmonic_packet_arch ν n P he model i (fun w => (u w).val)
  refine ⟨harmonic_packet_level_sum P A he bad low,?_⟩
  rw [harmonic_level_sum_eq ν n _ (wwLevelIdeal_ne E A.R)]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,u,rfl⟩
  exact P.vector_mem_level A he bad low i u

end QuadraticTwists.Hilbert.Hecke
