import HilbertHarmonicDetectedShell
import HilbertHarmonicTwistSummands
import HilbertHarmonicArchClosure

/-! §24, lines 5514–5515. Identify the irreducible summands meeting
the holomorphic level space using multiplicity one, then realize the
required packet vector by the tensor of the distinguished shells. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical InnerProductSpace
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_spectral_block {X G I : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] [Group G] (R : G → X ≃ₗᵢ[ℂ] X) (C : Submodule ℂ X)
    (B : I → Submodule ℂ X) (hm : ∀ g z, R g (R g⁻¹ z) = z)
    (S : HarmonicSpectrum R C B) (Q : Submodule ℂ X) (hc : Q ≤ C)
    (closed : IsClosed (Q : Set X)) (inv : ∀ g, ∀ x ∈ Q, R g x ∈ Q)
    (irr : ∀ Y : Submodule ℂ X, Y ≤ Q → Y ≠ ⊥ → IsClosed (Y : Set X) →
      (∀ g, ∀ x ∈ Y, R g x ∈ Y) → Y = Q)
    (z : X) (hz : z ∈ Q) (hne : z ≠ 0) : ∃! i, Q = B i := by
  obtain ⟨i,y,hy,hzy⟩ : ∃ i, ∃ y ∈ B i, ⟪z,y⟫_ℂ ≠ 0 := by
    by_contra! h
    exact hne (S.total z (hc hz) h)
  letI : CompleteSpace Q := closed.completeSpace_coe
  let p := Q.subtypeL.comp Q.orthogonalProjection
  have comm (g x) : p (R g x) = R g (p x) := by
    refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
      (inv g _ (Q.orthogonalProjection x).property) ?_
    intro u hu
    rw [← map_sub,← hm g u,(R g).inner_map_map]
    exact Submodule.orthogonalProjection_inner_eq_zero x _ (inv g⁻¹ u hu)
  have hp : p y ∈ Q := (Q.orthogonalProjection y).property
  have hb := harmonic_commutant_mem R C B hm S p comm i y hy (hc hp)
  have hn : Q ⊓ B i ≠ ⊥ := by
    intro he
    have hm' : p y ∈ Q ⊓ B i := ⟨hp,hb⟩
    rw [he,Submodule.mem_bot] at hm'
    have ho : ⟪y - p y,z⟫_ℂ = 0 := Submodule.orthogonalProjection_inner_eq_zero y z hz
    rw [hm',sub_zero] at ho
    exact hzy (inner_eq_zero_symm.mp ho)
  have hi : IsClosed ((Q ⊓ B i : Submodule ℂ X) : Set X) := closed.inter (S.closed i)
  have hr : ∀ g, ∀ x ∈ Q ⊓ B i, R g x ∈ Q ⊓ B i :=
    fun g x hx => ⟨inv g x hx.1,S.inv i g x hx.2⟩
  have eq := (irr _ inf_le_left hn hi hr).symm.trans (S.irr i _ inf_le_right hn hi hr)
  refine ⟨i,eq,fun j hj => ?_⟩
  by_contra h
  exact (inner_self_ne_zero.mpr hne) (S.orth j i h z (hj ▸ hz) z (eq ▸ hz))

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
variable (n : InfinitePlace F → ℕ)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {s : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F s ξ)
    (vol : (ξ.restrict s).real Set.univ = 1)
    (j : InfinitePlace F) (hj : 1 < n j+1)
    (B : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (spec : HarmonicSpectrum (traceRight (finitePGLHaar F) ν)
      (harmonicCuspSpace (finitePGLHaar F) ν ξ s) B)

include hs vol hj spec in
theorem harmonic_level_block (N : Ideal (𝓞 F)) (Q : Submodule ℂ H)
    (red : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (hit : ∃ y ∈ KLFixed ν (harmonicArchSpace ν n) N, y ∈ Q ∧ y ≠ 0) :
    ∃! i, Q = B i := by
  obtain ⟨z,hz,hq,hn⟩ := hit
  have hc := harmonic_arch_cusp_summand ν n ξ hs vol j hj Q red.1 red.2
    (fun Y hy hne hcl hi => irr Y hy hne ⟨hcl,hi⟩) z hq hn hz.1
  refine harmonic_spectral_block R _ B ?_ spec Q hc red.1 red.2
    (fun Y hy hne hcl hi => irr Y hy hne ⟨hcl,hi⟩) z hq hn
  intro g v
  rw [← traceRight_mul,mul_inv_cancel,traceRight_one]


variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}

include hs vol hj spec in
theorem harmonic_block_occurrence (P : PacketModel E τ L component l r x ν n H)
    (A : TraceLevels E τ L component l)
    (cover : ∀ i, (∃ y ∈ KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R),
      y ∈ B i ∧ y ≠ 0) → i ∈ l)
    (incl : ∀ i u, P.fixedVector A i u ∈ B i.val) :
    ∀ Q : Submodule ℂ H, harmonicReducing ν Q →
      (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q) →
      (∃ y ∈ KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R), y ∈ Q ∧ y ≠ 0) →
      ∃ i : l, ∃ u, P.vector i u ∈ Q ∧ P.vector i u ≠ 0 := by
  intro Q red irr hit
  obtain ⟨i,heq,_⟩ := harmonic_level_block ν n ξ hs vol j hj B spec _ Q red irr hit
  subst Q
  have hi := cover i hit
  let u : BadVectors E τ L component i := fun w =>
    (L w.val w.property).h (component w.val w.property i)
  refine ⟨⟨i,hi⟩,u,incl ⟨i,hi⟩ (fun w => ⟨_,A.shell_mem i hi w⟩),?_⟩
  have hu : ⟪P.vector ⟨i,hi⟩ u,P.vector ⟨i,hi⟩ u⟫_ℂ = 1 := by
    rw [P.vector_pair]
    apply Finset.prod_eq_one
    intro w _
    rw [inner_self_eq_norm_sq_to_K,show ‖u w‖ = 1 from (L w.val w.property).H.unit _]
    simp
  intro he
  rw [he,inner_zero_left] at hu
  exact zero_ne_one hu

end QuadraticTwists.Hilbert.Hecke

