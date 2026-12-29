import HilbertHarmonicLevelDichotomy
import HilbertHarmonicPacketHol
import HilbertHarmonicLevelSum

/-! §24, lines 5516–5517. Keep a nonzero holomorphic level
witness in each closed summand. For packet exhaustion it suffices to
match the summands cut out by the requested level itself. -/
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
local notation "V" => harmonicArchSpace ν n
local notation "W" => harmonicLevelSum ν n

/-- Reducible pieces are discarded by splitting the space generated
by precisely the level vectors. Each resulting irreducible piece
already has a nonzero holomorphic vector at this same level. -/
theorem harmonic_target_spectrum (B : Ideal (𝓞 F))
    [FiniteDimensional ℂ (KLFixed ν (V) B)] :
    ∃ (J : Type) (_ : Finite J) (Q : J → D),
      (∀ i, harmonicReducing ν (Q i)) ∧
      (∀ i Y, Y ≤ Q i → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q i) ∧
      (∀ i, ∃ z ∈ KLFixed ν (V) B, z ∈ Q i ∧ z ≠ 0) ∧
      KLFixed ν (V) B ≤ ⨆ i, Q i := by
  obtain ⟨T,ht,_,h⟩ := harmonic_level_split ν n B ⊤ ⟨isClosed_univ,fun _ _ _ => trivial⟩
  rw [inf_top_eq] at h
  refine ⟨↥T,inferInstance,Subtype.val,fun i => (ht _ i.property).2.1,
    fun i => (ht _ i.property).2.2.1,?_,?_⟩
  · intro i
    obtain ⟨z,hz,hn,hv⟩ := (ht _ i.property).2.2.2
    exact ⟨z,hv,hz,hn⟩
  exact h.trans (iSup₂_le fun Q hQ => le_iSup_of_le (⟨Q,hQ⟩ : T) inf_le_right)

/-- A single family with the auxiliary levels still attached. There
is no disjointness requirement across different finite levels. -/
theorem harmonic_spectrum_aux
    (dim : ∀ B : Ideal (𝓞 F), B ≠ 0 → FiniteDimensional ℂ (KLFixed ν (V) B))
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
      (∀ i, ∃ B : Ideal (𝓞 F), B ≠ 0 ∧
        FiniteDimensional ℂ (KLFixed ν (V) B) ∧
        ∃ z ∈ KLFixed ν (V) B, z ∈ Q i ∧ z ≠ 0) := by
  let I := {B : Ideal (𝓞 F) // B ≠ 0}
  choose T fin Q red irr hit cover using fun B : I => by
    letI := dim B.val B.property
    exact harmonic_target_spectrum ν n B.val
  let J := Σ B : I, T B
  let P := fun i : J => Q i.1 i.2
  refine ⟨J,P,fun i => (red _ i.2).1,fun i => (red _ i.2).2,
    fun i Y h hn hc hi => irr _ i.2 Y h hn ⟨hc,hi⟩,?_,?_,
    fun i => ⟨i.1.val,i.1.property,dim _ i.1.property,hit _ i.2⟩⟩
  · intro i
    obtain ⟨z,hv,hq,hn⟩ := hit i.1 i.2
    have hc := harmonic_smooth_cusp ξ hs vol ν n j hj
      (harmonic_level_incl ν n i.1.val i.1.property hv)
    exact ⟨z,hq,hn,harmonic_level_reps ν n _ i.1.property ⟨z,hv⟩,S,hs,
      tt_cusp_closed_ae ξ hs vol m ν z hc⟩
  refine le_trans ?_ (Submodule.le_topologicalClosure _)
  exact iSup_le fun B => (cover B).trans (iSup_le fun t => le_iSup P ⟨B,t⟩)

end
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

/-- Only summands meeting the holomorphic part of the target level
are tested, even when the algebraic sum ranges over all ideals. -/
def harmonicLevelMatch : Prop :=
  ∀ Q : Submodule ℂ H, harmonicReducing ν Q →
    (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q) →
    (∃ v ∈ V, v ∈ Q ∧ v ≠ 0) →
    (∃ k : l, ∃ u, P.vector k u ∈ Q ∧ P.vector k u ≠ 0) ∧
    ∀ w ∉ E, ∀ (c : ℂ) (z : H), z ∈ Q → z ∈ harmonicUnitSpace w ν → z ≠ 0 →
      (∫ y in sphericalSet w 1, U (ttFiniteInsert w (pglAtHomeo w y),1) z ∂sphericalHaar w) = c • z →
      ∃ (L' : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
        (D : MixedFamily w L') (σ : L'.D.Ω), (D.label σ).1 = 0 ∧
        c = (((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)+1)*(D.x σ:ℂ)

include he bad in
theorem harmonic_packet_exact [FiniteDimensional ℂ (V)]
    (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (matchLevel : harmonicLevelMatch ν n P A) :
    (∀ i u, P.fixedVector A i u ∈ W) ∧
    (V) ≤ (Submodule.span ℂ (harmonicFreeTensors P A ∪ harmonicObstructed A ν)).topologicalClosure ∧
    KLFixed ν (W) N = P.fixedSpan A := by
  obtain ⟨I,_,Q,hq,irr,hit,cover⟩ := harmonic_target_spectrum ν n (N)
  have rot : ∀ z ∈ V, harmonicRotation ν n z := fun z hz j => (hz.1 j).1
  obtain ⟨density,finish⟩ := harmonic_level_density ν n P A he bad (V) Q hq irr
    (cover.trans (Submodule.le_topologicalClosure _)) rot model
    (fun i => ⟨N,inferInstance,hit i⟩) (fun i _ => matchLevel _ (hq i) (irr i) (hit i))
  obtain ⟨low,sub⟩ := harmonic_packet_low ν n P A he model bad
  have eq := harmonic_level_sum_eq ν n _ (wwLevelIdeal_ne E A.R)
  rw [eq] at sub
  have h : ∀ i u, P.fixedVector A i u ∈ V := by
    intro i u
    exact sub (Submodule.subset_span ⟨i,u,rfl⟩)
  have idem : KLFixed ν (V) N = V :=
    le_antisymm (fun _ hz => hz.1) (fun _ hz => ⟨hz,hz.2⟩)
  exact ⟨low,density,eq.trans (idem.symm.trans (finish h))⟩

attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume (finitePGLHaar F) ν

include he bad in
theorem harmonic_raw_spectral
    (dim : ∀ B : Ideal (𝓞 F), B ≠ 0 → FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) B))
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {s : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F s ξ)
    (vol : (ξ.restrict s).real Set.univ = 1)
    (ev : ∀ j, Even (n j+1)) (j : InfinitePlace F) (hj : 1 < n j+1)
    (model : ∀ k, harmonicDiskModel (ν k) (n k))
    (matchLevel : harmonicLevelMatch ν n P A) :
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
  obtain ⟨J,Q,hq,hi,irr,wit,total,_⟩ := harmonic_spectrum_aux ν n dim ξ hs vol j hj
  letI := dim (N) (wwLevelIdeal_ne E A.R)
  obtain ⟨low,_,eq⟩ := harmonic_packet_exact ν n P A he bad model matchLevel
  exact ⟨J,Q,hq,hi,irr,wit,total,harmonic_level_sum_kl ν n ev,low,eq⟩

end QuadraticTwists.Hilbert.Hecke
