import HilbertHarmonicDetectedShell
import HilbertHarmonicRationalIndex

/-! §24, lines 5514–5519. Finite spectral rows from finite tensor realizations. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar localMeas localBorel localProper hHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
section
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (x : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (D : ∀ w hw, MixedFamily w (L w hw))
    (R : ↥E → ℕ) (large : ∀ w, 2 ≤ R w)
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ) {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (sat : ι → Places S K → ℝ)
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "V" => KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E R)
local notation "U" => traceRight (finitePGLHaar F) ν

include bad large in
theorem harmonic_bounded_index (adm : ι → Prop) (block : ι → Submodule ℂ H)
    (dim : FiniteDimensional ℂ (V)) (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (realize : ∀ p : Finset ι, (∀ i ∈ p, adm i ∧ ∀ w, ((D w.val w.property).label (x w.val w.property i)).1 ≤ R w) →
      ∃ P : PacketModel E mixedTraceChar L x p (fun _ => 0) sat ν n H,
        P.ρ = U ∧ ∀ i u, P.vector i u ∈ block i.val) :
    ∃ (p : Finset ι) (A : TraceLevels E mixedTraceChar L x p)
      (P : PacketModel E mixedTraceChar L x p (fun _ => 0) sat ν n H),
      A.R = R ∧ (∀ w, A.label w = (D w.val w.property).label) ∧
      P.ρ = U ∧ p.card ≤ Module.finrank ℂ (V) ∧
      (∀ i, i ∈ p ↔ adm i ∧ ∀ w, ((D w.val w.property).label (x w.val w.property i)).1 ≤ R w) ∧
      (∀ i, i ∈ p ↔ adm i ∧ ∀ w : E, Nontrivial (A.localFixed i w)) ∧
      (∀ i u, P.fixedVector A i u ∈ block i.val ∧ P.fixedVector A i u ∈ V) ∧
      ∃ u : ∀ i : p, ∀ w, A.localFixed i.val w,
        (∀ i, P.fixedVector A i (u i) ≠ 0) ∧
        LinearIndependent ℂ (fun i => P.fixedVector A i (u i)) := by
  classical
  let pred := fun i => adm i ∧ ∀ w, ((D w.val w.property).label (x w.val w.property i)).1 ≤ R w
  have build (p : Finset ι) (hp : ∀ i ∈ p, pred i) :
      ∃ (A : TraceLevels E mixedTraceChar L x p)
        (P : PacketModel E mixedTraceChar L x p (fun _ => 0) sat ν n H),
        A.R = R ∧ (∀ w, A.label w = (D w.val w.property).label) ∧
        P.ρ = U ∧ p.card ≤ Module.finrank ℂ (V) ∧
        (∀ i w, Nontrivial (A.localFixed i w) ↔ ((D w.val w.property).label (x w.val w.property i)).1 ≤ R w) ∧
        (∀ i u, P.fixedVector A i u ∈ block i.val ∧ P.fixedVector A i u ∈ V) ∧
        ∃ u : ∀ i : p, ∀ w, A.localFixed i.val w,
          (∀ i, P.fixedVector A i (u i) ≠ 0) ∧
          LinearIndependent ℂ (fun i => P.fixedVector A i (u i)) := by
    let A : TraceLevels E mixedTraceChar L x p :=
      ⟨fun w => (D w.val w.property).label,fun w => (D w.val w.property).x,
       fun w => (D w.val w.property).family,R,large,fun i hi => (hp i hi).2⟩
    obtain ⟨P,he,mem⟩ := realize p hp
    have crit (i w) : Nontrivial (A.localFixed i w) ↔ ((D w.val w.property).label (x w.val w.property i)).1 ≤ R w := by
      letI : FiniteDimensional ℂ (A.localFixed i w) :=
        (A.family w).finite (A.R w) (x w.val w.property i)
      have hd : Module.finrank ℂ (A.localFixed i w) = R w + 1 - ((D w.val w.property).label (x w.val w.property i)).1 :=
        (A.family w).dim (A.R w) (x w.val w.property i)
      rw [← Module.finrank_pos_iff (R := ℂ),hd]
      omega
    have inc := (harmonic_packet_low ν n P A he model bad).2
    rw [harmonic_level_sum_eq ν n _ (wwLevelIdeal_ne E A.R)] at inc
    have low (i u) : P.fixedVector A i u ∈ V :=
      inc (Submodule.subset_span ⟨i,u,rfl⟩)
    have loc (i : p) (w) : ∃ z : A.localFixed i.val w, z ≠ 0 := by
      letI := (crit i.val w).mpr ((hp i.val i.property).2 w)
      exact exists_ne 0
    choose u hu using loc
    let z := fun i => P.fixedVector A i (u i)
    have nz (i) : z i ≠ 0 := by
      have h : ⟪z i,z i⟫_ℂ ≠ 0 := by
        unfold z
        rw [P.fixedVector_pair]
        exact prod_ne_zero_iff.mpr fun w _ => inner_self_ne_zero.mpr (hu i w)
      exact fun e => h (by rw [e,inner_zero_left])
    have orth (i j) (h : i ≠ j) : ⟪z i,z j⟫_ℂ = 0 :=
      P.orth i j h _ _ _ _ _ _
    have li : LinearIndependent ℂ z := linearIndependent_of_ne_zero_of_inner_eq_zero nz orth
    let y : ↥p → ↥(V) := fun i => ⟨z i,low i (u i)⟩
    have li' : LinearIndependent ℂ y := LinearIndependent.of_comp (V).subtype li
    have card := li'.fintype_card_le_finrank
    rw [Fintype.card_coe] at card
    exact ⟨A,P,rfl,fun _ => rfl,he,card,crit,fun i u => ⟨mem i _,low i u⟩,u,nz,li⟩
  have hf : {i | pred i}.Finite := by
    apply of_not_not
    intro h
    change Set.Infinite {i | pred i} at h
    obtain ⟨p,hp,card⟩ := Set.Infinite.exists_subset_card_eq h (Module.finrank ℂ (V) + 1)
    obtain ⟨_,_,_,_,_,bound,_⟩ := build p (fun _ hi => hp hi)
    omega
  have hx (i) : i ∈ hf.toFinset ↔ pred i := hf.mem_toFinset
  obtain ⟨A,P,hr,hl,he,card,crit,rest⟩ := build hf.toFinset (fun i hi => (hx i).mp hi)
  exact ⟨_,A,P,hr,hl,he,card,hx,fun i => (hx i).trans
    (and_congr_right fun _ => forall_congr' fun w => (crit i w).symm),rest⟩
end

/-- The same bounded sets give exact original levels without any sign restriction. -/
theorem harmonic_bounded_squarefree {ι : Type} (N : ℕ) (D : ℤ)
    (hN : Squarefree N) (hD : rationalFundamental D)
    (adm : ℕ → ι → Prop) (label : FinitePlace ℚ → ι → LocalLabel)
    (R : ℕ → ↥(harmonicRatSupport N D) → ℕ) (large : ∀ k w, 2 ≤ R k w)
    (p : ℕ → Finset ι)
    (hp : ∀ k i, i ∈ p k ↔ (adm k i ∧ ∀ w ∉ harmonicRatSupport N D, (label w i).1 = 0) ∧
      ∀ w : harmonicRatSupport N D, (label w.val i).1 ≤ R k w) :
    ∃ s : ℕ → Finset ι, (∀ k, s k ⊆ p k) ∧
      ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ w, (label w i).1 = N.factorization (harmonicRatNorm w) := by
  classical
  let exactLevel := fun i => ∀ w, (label w i).1 = N.factorization (harmonicRatNorm w)
  refine ⟨fun k => (p k).filter exactLevel,fun k => filter_subset _ _,?_⟩
  intro k i
  rw [mem_filter,hp]
  refine ⟨fun h => ⟨h.1.1.1,h.2⟩,?_⟩
  rintro ⟨hi,hl⟩
  refine ⟨⟨⟨hi,fun w hw => (hl w).trans (harmonic_rat_outside N D hN hD w hw)⟩,?_⟩,hl⟩
  intro w
  rw [hl]
  apply le_trans _ (large k w)
  by_cases hd : harmonicRatNorm w.val ∣ N
  · rw [Nat.factorization_eq_one_of_squarefree hN (harmonic_rat_prime w.val) hd]
    decide
  rw [Nat.factorization_eq_zero_of_not_dvd hd]
  decide

end QuadraticTwists.Hilbert.Hecke

