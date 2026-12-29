import HilbertHarmonicDegreeCommute
import HilbertHarmonicPrincipalGram

/-! §24, lines 5516–5519. The raw spectral decomposition and all packet
shells use one simultaneous spanning family. A detector for a given shell
is chosen before specifying either a summand or a place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Module
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν
variable {ι : Type} {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    (n : InfinitePlace F → ℕ)
variable (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν) (bad : ∀ j ∈ E, j.maximalIdeal.asIdeal ∈ S)
open Filter Topology
attribute [local instance] localMeas localBorel localProper hHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "N" => wwLevelIdeal E A.R
local notation "V" => KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R)
local notation "W" => harmonicLevelSum ν n

variable (occurs : ∀ Q : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)), harmonicReducing ν Q →
    (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q) →
    (∃ v ∈ KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R), v ∈ Q ∧ v ≠ 0) →
    ∃ k : l, ∃ u, P.vector k u ∈ Q ∧ P.vector k u ≠ 0)

attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume (finitePGLHaar F) ν

include he bad occurs in
theorem harmonic_packet_detector
    (gram : ∀ w ∉ E,
      ∃ (T : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
        (_ : MixedFamily w T),
      (∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
        ∀ M : Submodule ℂ (ttPrincipalSpace w β), M ≠ ⊥ →
          (∀ g : LocalPGL (fieldAt w), ∀ f ∈ M, ttPrincipalAction w β g f ∈ M) → M = ⊤) ∧
      (∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
        ∃ (b : T.D.Ω) (z : T.D.X b) (ℓ : ttPrincipalSpace w β →ₗ[ℂ] ℂ),
          z ≠ 0 ∧ ∀ g : LocalPGL (fieldAt w), ⟪z,T.D.ρ b (originalEquiv w T g) z⟫_ℂ =
            ℓ (ttPrincipalAction w β g (ttPrincipalVector w β))))
    (bound : ∀ w ∉ E, harmonicLevelBound w ν n N ⊤)
    (dim : ∀ B : Ideal (𝓞 F), B ≠ 0 → FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) B))
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {s : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F s ξ)
    (vol : (ξ.restrict s).real Set.univ = 1)
    (ev : ∀ j, Even (n j+1)) (j : InfinitePlace F) (hj : 1 < n j+1)
    (model : ∀ k, harmonicDiskModel (ν k) (n k)) :
    ∃ (J : Type) (Q : J → Submodule ℂ H),
      (∀ i, IsClosed (Q i : Set H)) ∧
      (∀ i g, ∀ z ∈ Q i, U g z ∈ Q i) ∧
      (∀ i (Y : Submodule ℂ H), Y ≤ Q i → Y ≠ ⊥ → IsClosed (Y : Set H) →
        (∀ g, ∀ z ∈ Y, U g z ∈ Y) → Y = Q i) ∧
      (∀ i, ∃ z ∈ Q i, z ≠ 0 ∧ z ∈ continuousClasses (Ω) ∧
        ∃ u : Set (AdeleRing (𝓞 F) F), IsAddFundamentalDomain F u ξ ∧
          ∀ᵐ g ∂(m).prod (Measure.pi ν), ttConstantTerm ξ (⇑z) u g = 0) ∧
      (W) ≤ (⨆ i, Q i).topologicalClosure ∧ KLOperatorLaw ν (W) n ev ∧
      KLFixed ν (W) N = P.fixedSpan A ∧
      ∃ (low : ∀ i u, P.fixedVector A i u ∈ W)
        (I : Type) (u : I → H) (α : I → FinitePlace F → ℂˣ),
        V = Submodule.span ℂ (Set.range u) ∧ (∀ a, u a ≠ 0) ∧
        (∀ a, ∀ w ∉ E, ‖(α a w:ℂ)‖ = 1) ∧
        (∀ a, ∀ w ∉ E, harmonicDegreeOne w ν (u a) =
          ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) *
            ((α a w:ℂ)+(α a w:ℂ)⁻¹)) • u a) ∧
        ∀ i ∈ l, ∃ a, ⟪u a,(P.shellIn A he bad low i).val⟫_ℂ ≠ 0 ∧
          ∀ b, (P.shellIn A he bad low i).val ∈ Q b →
          ∀ w ∉ E, ∀ z ∈ Q b, z ∈ harmonicUnitSpace w ν →
            harmonicDegreeOne w ν z =
              ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) *
                ((α a w:ℂ)+(α a w:ℂ)⁻¹)) • z ∧
            (z ≠ 0 → ∀ β : ℂˣ, ⟪z,harmonicDegreeOne w ν z⟫_ℂ =
              (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) *
                ((β:ℂ)+(β:ℂ)⁻¹) * ⟪z,z⟫_ℂ → β = α a w ∨ β = (α a w)⁻¹) := by
  letI := dim (N) (wwLevelIdeal_ne E A.R)
  have cover : ∀ w ∉ E, ∃ (T : TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w)) (D : MixedFamily w T),
      harmonicCircleCoverage w T D := by
    intro w hw
    obtain ⟨T,D,irr,coef⟩ := gram w hw
    exact ⟨T,D,harmonic_gram_coverage w T D irr coef⟩
  obtain ⟨J,Q,hc,hr,hmin,hcusp,hd,hop,low,hfix⟩ :=
    harmonic_target_raw_spectral ν n P A he bad cover
      (fun w hw z hz => bound w hw z hz trivial) occurs dim ξ hs vol ev j hj model
  obtain ⟨I,u,α,span,nz,temp,act⟩ := harmonic_fixed_satake ν n N E
    (fun w hw => by rw [wwLevelIdeal_exponent,dif_neg hw]) bound
  refine ⟨J,Q,hc,hr,hmin,hcusp,hd,hop,hfix,low,I,u,α,span,nz,temp,act,?_⟩
  intro i hi
  let v := (P.shellIn A he bad low i).val
  have hv : v ∈ V :=
    (harmonic_level_sum_eq ν n _ (wwLevelIdeal_ne E A.R)).le (P.shellIn A he bad low i).property
  have nv : v ≠ 0 := by
    intro h
    have hu := packetShell_unit P A he bad low i hi
    unfold v at h
    rw [h,inner_zero_left] at hu
    exact zero_ne_one hu
  obtain ⟨a,ha,det⟩ := harmonic_span_satake ν n A u α span temp act v hv nv
  refine ⟨a,ha,?_⟩
  intro b mem w hw z hz fz
  have fv : v ∈ harmonicUnitSpace w ν := by
    intro k hk
    apply hv.2
    intro t
    by_cases e : t = w
    · subst t
      rwa [tt_finsert_same,wwLevelIdeal_exponent,dif_neg hw,kOneImage_zero]
    rw [tt_finsert_other _ _ e]
    exact harmonic_kl_one (N) t
  obtain ⟨T,D,hcov⟩ := cover w hw
  obtain ⟨_,σ,_,_,_,all,_⟩ := harmonic_auxiliary_scalar w ν n N (Q b) ⟨hc b,hr b⟩
    (fun Y hY ne red => hmin b Y hY ne red.1 red.2) v hv mem nv T D hcov
    (fun y hy _ => bound w hw y hy trivial) ⟨v,mem,fv,nv⟩
  have eq := (det w hw _ (all v mem fv)).1
  have hp : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have eig := all z hz fz
  rw [(div_eq_iff hn).mp eq,mul_comm ((α a w:ℂ)+(α a w:ℂ)⁻¹)] at eig
  refine ⟨eig,?_⟩
  intro ne β moment
  rw [eig,inner_smul_right] at moment
  exact harmonic_reciprocal_trace _ _
    (mul_left_cancel₀ hn (mul_right_cancel₀ (mt inner_self_eq_zero.mp ne) moment))

end QuadraticTwists.Hilbert.Hecke
