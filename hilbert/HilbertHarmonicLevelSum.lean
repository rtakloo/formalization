import HilbertHarmonicLevelSplit
import HilbertCanonicalPacket

/-! §24, lines 5516–5517. The algebraic sum of the nonzero levels
retains each fixed space. Use the indexed union of the decompositions
of WW-F661 to supply the global family for the raw spectral input. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Module
open scoped Classical InnerProductSpace
section
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar adelicMeas adelicBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv finitePGLHaar_isHaar
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
variable (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume (finitePGLHaar F) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "D" => Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))


variable (n : InfinitePlace F → ℕ)
local notation "I" => {N : Ideal (𝓞 F) // N ≠ 0}
local notation "V" => harmonicArchSpace ν n

def harmonicLevelSum : D := ⨆ N : I, KLFixed ν (V) N.val

local notation "W" => harmonicLevelSum ν n

theorem harmonic_level_sum_incl : (W) ≤ harmonicFiniteSmooth ν n :=
  iSup_le fun N => harmonic_level_incl ν n N.val N.property

theorem harmonic_level_sum_eq (N : Ideal (𝓞 F)) (hn : N ≠ 0) :
    KLFixed ν (W) N = KLFixed ν (V) N := by
  apply le_antisymm
  · intro z hz
    exact ⟨(harmonic_level_sum_incl ν n hz.1).1,hz.2⟩
  intro z hz
  have h : KLFixed ν (V) N ≤ W :=
    le_iSup (fun M : I => KLFixed ν (V) M.val) ⟨N,hn⟩
  exact ⟨h hz,hz.2⟩

theorem harmonic_level_sum_kl (ev : ∀ j, Even (n j+1)) : KLOperatorLaw ν (W) n ev := by
  intro hn N hN f hf hc bi kl
  rw [harmonic_level_sum_eq ν n N hN]
  exact harmonic_kl_weight ν (V) n ev (fun _ h => h) hn N hN f hf hc bi kl

theorem harmonic_level_sum_family
    (dim : ∀ N : Ideal (𝓞 F), N ≠ 0 → FiniteDimensional ℂ ↥(KLFixed ν (V) N))
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1) (j : InfinitePlace F) (hj : 1 < n j+1) :
    ∃ (J : Type) (Q : J → D),
      (∀ i, IsClosed (Q i : Set H)) ∧
      (∀ i g, ∀ z ∈ Q i, R g z ∈ Q i) ∧
      (∀ i (Y : D), Y ≤ Q i → Y ≠ ⊥ → IsClosed (Y : Set H) →
        (∀ g, ∀ z ∈ Y, R g z ∈ Y) → Y = Q i) ∧
      (∀ i, ∃ z ∈ Q i, z ≠ 0 ∧ z ∈ continuousClasses (Ω) ∧
        ∃ u : Set (AdeleRing (𝓞 F) F), IsAddFundamentalDomain F u ξ ∧
          ∀ᵐ g ∂(m).prod (Measure.pi ν), ttConstantTerm ξ (⇑z) u g = 0) ∧
      (W) ≤ (⨆ i, Q i).topologicalClosure ∧
      (W) = ⨆ i, (W) ⊓ Q i := by
  choose T hT ho he ht using fun N : I => by
    letI := dim N.val N.property
    exact harmonic_level_summands ν n N.val N.property ξ hs vol j hj
  let J := Σ N : I, ↥(T N)
  let Q := fun i : J => i.2.val
  have data (i : J) := hT i.1 _ i.2.property
  have eq : (W) = ⨆ i, (W) ⊓ Q i := by
    apply le_antisymm _ (iSup_le fun _ => inf_le_left)
    unfold harmonicLevelSum
    refine iSup_le fun N => ?_
    have h : KLFixed ν (V) N.val ≤ W := le_iSup (fun M : I => KLFixed ν (V) M.val) N
    rw [he N]
    exact iSup₂_le fun P hP => le_iSup_of_le (⟨N,⟨P,hP⟩⟩ : J) (inf_le_inf_right _ h)
  refine ⟨J,Q,fun i => (data i).1.1,fun i => (data i).1.2,
    fun i Y h hn hc hi => (data i).2.1 Y h hn ⟨hc,hi⟩,?_,?_,eq⟩
  · intro i
    obtain ⟨z,hz,hn,_,hc,ha⟩ := (data i).2.2
    exact ⟨z,hz,hn,hc,S,hs,ha⟩
  exact eq.le.trans ((iSup_le fun i => le_iSup_of_le i inf_le_right).trans
    (Submodule.le_topologicalClosure _))

end

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure]
    {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν)

include he in
theorem harmonic_packet_level_sum (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (low : ∀ i u, P.fixedVector A i u ∈ harmonicArchSpace ν n) :
    ∀ i u, P.fixedVector A i u ∈ harmonicLevelSum ν n := by
  intro i u
  apply (show KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R) ≤ harmonicLevelSum ν n from
    le_iSup (fun M : {N : Ideal (𝓞 F) // N ≠ 0} => KLFixed ν (harmonicArchSpace ν n) M.val)
      ⟨_,wwLevelIdeal_ne E A.R⟩)
  exact P.vector_mem_level A he bad low i u

end QuadraticTwists.Hilbert.Hecke
