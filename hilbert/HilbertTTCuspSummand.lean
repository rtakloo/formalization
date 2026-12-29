import HilbertTTCuspClosure
import HilbertKLShell

/-! §24, v1 lines 5416–5438. Propagation of cuspidality in a packet.
One nonzero continuous vector per irreducible summand suffices. Its
constant term may be given almost everywhere on another fundamental
domain. The packet's ambient level space need not be defined using
the closed cuspidal span. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar adelicMeas adelicBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv finitePGLHaar_isHaar
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "G" => TraceGroup F
local notation "Λ" => MonoidHom.range (diagonalPGL F)
local notation "q" => leftProjection Λ

section General
variable (μ : Measure (FinitePGL F)) (ν : InfinitePlace F → Measure RealPGL)
    [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure]
    (ξ : Measure (AdeleRing (𝓞 F) F))
local notation "Ω" => traceVolume μ ν
local notation "H" => Lp ℂ 2 Ω
local notation "R" => traceRight μ ν
local notation "C" => harmonicCuspSpace μ ν ξ

theorem tt_cusp_right (s : Set A) (g : G) : ∀ z ∈ C s, R g z ∈ C s := by
  let W := (C s).comap (R g).toLinearEquiv.toLinearMap
  have hw : IsClosed (W : Set H) := (show IsClosed (C s : Set H) from
    Submodule.isClosed_topologicalClosure _).preimage (R g).continuous
  suffices h : C s ≤ W from fun _ hz => h hz
  apply Submodule.topologicalClosure_minimal _ _ hw
  apply Submodule.span_le.mpr
  rintro z ⟨φ,hφ,he,hz⟩
  change R g z ∈ C s
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  have hc : Continuous (quotientRight Λ g) :=
    (quotientRight_joint Λ).comp (continuous_const.prodMk continuous_id)
  refine ⟨φ ∘ quotientRight Λ g,hφ.comp hc,?_,?_⟩
  · have hp : MeasurePreserving (quotientRight Λ g) Ω Ω :=
      quotientRight_preserving Λ (μ.prod (Measure.pi ν)) g
    filter_upwards [traceRight_ae μ ν g z,hp.quasiMeasurePreserving.ae he] with y hy ha
    exact hy.trans ha
  intro a
  simp only [Function.comp_apply,quotientRight_project,mul_assoc]
  exact hz (a*g)

variable [ξ.IsAddHaarMeasure] [ξ.Regular] {s t : Set (AdeleRing (𝓞 F) F)}
    (hs : IsAddFundamentalDomain F s ξ) (vol : (ξ.restrict s).real Set.univ = 1)

omit [μ.IsHaarMeasure] [∀ j, (ν j).IsHaarMeasure] [ξ.Regular] in
theorem tt_cusp_domain (hs : IsAddFundamentalDomain F s ξ) (ht : IsAddFundamentalDomain F t ξ) :
    C s = C t := by
  suffices h : ∀ {u v : Set A}, IsAddFundamentalDomain F u ξ →
      IsAddFundamentalDomain F v ξ → C u ≤ C v from le_antisymm (h hs ht) (h ht hs)
  intro u v hu hv
  unfold harmonicCuspSpace
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro z ⟨φ,hφ,he,hz⟩
  refine ⟨φ,hφ,he,fun a => ?_⟩
  refine Eq.trans (hv.setIntegral_eq hu ?_) (hz a)
  exact fun b x => congrArg φ (tt_fourier_period a b x)

include hs vol in
theorem tt_cusp_summand (Q : Submodule ℂ H) (hq : IsClosed (Q : Set H))
    (iq : ∀ x, ∀ z ∈ Q, R x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H, W ≤ Q → W ≠ ⊥ → IsClosed (W : Set H) →
      (∀ x, ∀ z ∈ W, R x z ∈ W) → W = Q)
    (witness : ∃ z ∈ Q, z ≠ 0 ∧ (∃ φ : TraceQuotient F → ℂ, Continuous φ ∧ ⇑z =ᵐ[Ω] φ) ∧
      ∃ u : Set A, IsAddFundamentalDomain F u ξ ∧
        ∀ᵐ g ∂μ.prod (Measure.pi ν), ttConstantTerm ξ (⇑z) u g = 0) :
    Q ≤ C s := by
  obtain ⟨z,hz,hn,⟨φ,hφ,he⟩,u,hu,ha⟩ := witness
  have hc : z ∈ C s := by
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨φ,hφ,he,(tt_constant_zero_iff ξ hs vol φ hφ μ ν z he hu).mp ha⟩
  rw [← harmonic_cyclic μ ν Q hq iq irr z hz hn]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact tt_cusp_right μ ν ξ s x z hc
end General

namespace PacketModel
variable {ι : Type}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (B : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {s : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F s ξ)
    (vol : (ξ.restrict s).real Set.univ = 1)
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m ν
local notation "H" => Lp ℂ 2 Ω
local notation "C" => harmonicCuspSpace m ν ξ s

/- Membership of fixed tensors in their summands is representation
data. No cuspidality is assumed for the tensors or the summands. -/
include he hs vol in
theorem tt_fixed_span_cusp (Q : l → Submodule ℂ H)
    (hq : ∀ i, IsClosed (Q i : Set H))
    (iq : ∀ i g, ∀ z ∈ Q i, P.ρ g z ∈ Q i)
    (irr : ∀ i (W : Submodule ℂ H), W ≤ Q i → W ≠ ⊥ → IsClosed (W : Set H) →
      (∀ g, ∀ z ∈ W, P.ρ g z ∈ W) → W = Q i)
    (place : ∀ i u, P.fixedVector B i u ∈ Q i)
    (witness : ∀ i, ∃ z ∈ Q i, z ≠ 0 ∧ (∃ φ : TraceQuotient F → ℂ, Continuous φ ∧ ⇑z =ᵐ[Ω] φ) ∧
      ∃ u : Set A, IsAddFundamentalDomain F u ξ ∧
        ∀ᵐ g ∂(m).prod (Measure.pi ν), ttConstantTerm ξ (⇑z) u g = 0) :
    P.fixedSpan B ≤ C := by
  rw [he] at iq irr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,u,rfl⟩
  exact tt_cusp_summand m ν ξ hs vol (Q i) (hq i) (iq i) (irr i) (witness i) (place i u)

variable {W : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))}
local notation "V" => KLFixed ν W (wwLevelIdeal E B.R)

/- The original fixed space and evaluations may be retained. This
also gives the shell hypothesis of tt_selected_local at every index,
including indices with zero test multiplier. -/
include hs vol in
theorem tt_level_cusp (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (low : ∀ i u, P.fixedVector B i u ∈ W)
    (exhaust : V ≤ P.fixedSpan B) (spanC : P.fixedSpan B ≤ C)
    (reps : ContinuousReps V) :
    KLFixed ν (W ⊓ C) (wwLevelIdeal E B.R) = V ∧
    (∀ i, (P.shellIn B he bad low i).val ∈ C) ∧
    ∀ y : V, ∀ g : G, ttConstantTerm ξ (fun z => evaluation V reps z y) s g = 0 := by
  have hv : V ≤ C := exhaust.trans spanC
  refine ⟨le_antisymm ?_ ?_,fun i => hv (P.shellIn B he bad low i).property,?_⟩
  · intro z hz
    exact ⟨hz.1.1,hz.2⟩
  · intro z hz
    exact ⟨⟨hz.1,hv hz⟩,hz.2⟩
  intro y g
  exact tt_cusp_closed_pointwise ξ hs vol m ν y.val (hv y.property) _
    (evaluation_cont V reps y) (evaluation_ae V reps y) hs g

end PacketModel
end QuadraticTwists.Hilbert.Hecke
