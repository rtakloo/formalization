import HilbertHarmonicAuxiliaryMatch
import HilbertHarmonicPacketSpectrum

/-! §24, lines 5516–5518. The fixed holomorphic vector supplies
both the auxiliary level and the spherical witness at every good
place. Only the normalized bound at that level and the existence
of a local model for each point of the circle are needed for scalar
matching. Nonzero packet occurrence is an independent input. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Module
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar
set_option maxHeartbeats 1200000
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

variable (coverage : ∀ w ∉ E, ∃ (T : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w)) (D : MixedFamily w T),
      harmonicCircleCoverage w T D)
    (bound : ∀ w ∉ E, ∀ z ∈ KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R), z ∈ harmonicUnitSpace w ν → z ≠ 0 →
      ∀ c : ℂ, harmonicDegreeOne w ν z = c • z → ‖c‖ / Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ 2)

/- The same local model works for every spherical eigenvector in
the summand. The resulting root is determined up to inversion, even
when the two roots agree. -/
include coverage bound in
theorem harmonic_target_pair [FiniteDimensional ℂ (V)]
    (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (hit : ∃ v ∈ KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R), v ∈ Q ∧ v ≠ 0) (w : FinitePlace F) (hw : w ∉ E) :
    ∃ (T : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w)) (D : MixedFamily w T) (α : ℂˣ) (σ : T.D.Ω),
      ‖(α:ℂ)‖ = 1 ∧ (D.label σ).1 = 0 ∧
      (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ)⁻¹ ∧
      (∀ t ∈ Q, t ∈ harmonicUnitSpace w ν →
        harmonicDegreeOne w ν t = ((((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ)+1)*(D.x σ:ℂ)) • t) ∧
      ∀ (c : ℂ) (t : H), t ∈ Q → t ∈ harmonicUnitSpace w ν → t ≠ 0 →
        harmonicDegreeOne w ν t = c • t →
        c = (((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ)+1)*(D.x σ:ℂ) ∧
        c / (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) = (α:ℂ)+(α:ℂ)⁻¹ ∧ ‖c‖ / Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ 2 ∧
        ∀ β : ℂˣ, c / (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) = (β:ℂ)+(β:ℂ)⁻¹ → β = α ∨ β = α⁻¹ := by
  obtain ⟨T,D,cover⟩ := coverage w hw
  obtain ⟨v,hv,hvq,nv⟩ := hit
  have sph : v ∈ harmonicUnitSpace w ν := by
    intro k hk
    apply hv.2
    intro a
    by_cases e : a = w
    · subst a
      rwa [tt_finsert_same,wwLevelIdeal_exponent,dif_neg hw,kOneImage_zero]
    rw [tt_finsert_other _ _ e]
    exact harmonic_kl_one (N) a
  exact ⟨T,D,harmonic_auxiliary_scalar w ν n (N) Q hq irr v hv hvq nv T D cover
    (fun z hz _ => bound w hw z hz) ⟨v,hvq,sph,nv⟩⟩

variable (occurs : ∀ Q : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)), harmonicReducing ν Q →
    (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q) →
    (∃ v ∈ KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R), v ∈ Q ∧ v ≠ 0) →
    ∃ k : l, ∃ u, P.vector k u ∈ Q ∧ P.vector k u ≠ 0)

include coverage bound occurs in
theorem harmonic_target_match [FiniteDimensional ℂ (V)] :
    harmonicLevelMatch ν n P A := by
  intro Q hq irr hit
  refine ⟨occurs Q hq irr hit,?_⟩
  intro w hw c z hz fz nz eig
  obtain ⟨T,D,_,σ,_,hs,_,_,scalar⟩ :=
    harmonic_target_pair ν n A coverage bound Q hq irr hit w hw
  exact ⟨T,D,σ,hs,(scalar c z hz fz nz eig).1⟩

attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume (finitePGLHaar F) ν

include he bad coverage bound occurs in
theorem harmonic_target_raw_spectral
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
      (∀ i u, P.fixedVector A i u ∈ W) ∧ KLFixed ν (W) N = P.fixedSpan A := by
  letI := dim (N) (wwLevelIdeal_ne E A.R)
  exact harmonic_raw_spectral ν n P A he bad dim ξ hs vol ev j hj model
    (harmonic_target_match ν n P A coverage bound occurs)

end QuadraticTwists.Hilbert.Hecke
