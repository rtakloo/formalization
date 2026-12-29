import HilbertHarmonicSliceMoment
import HilbertHarmonicBoundedIndex
import HilbertHarmonicArchRange

/-! §24, lines 5504–5513. Local conductors of actual level vectors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical InnerProductSpace ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (w : FinitePlace F) (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ) (N : Ideal (𝓞 F))
local notation "m" => finitePGLHaar F
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
open ContinuousLinearMap
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : MixedFamily w L) (σ : L.D.Ω) (Q : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))

theorem harmonic_slice_conductor (X : Submodule ℂ H)
    (red : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (slice : harmonicHasSlice w L m ν Q σ)
    (wit : ∃ y ∈ Q, y ∈ KLFixed ν X N ∧ y ≠ 0) :
    (D.label σ).1 ≤ localExponent N w ∧
    ∃ z ∈ invariantSpace L.D (D.family.levels (localExponent N w)) σ, z ≠ 0 := by
  obtain ⟨A,hin,hA⟩ := slice
  obtain ⟨y,hy,fy,ny⟩ := wit
  have hn : A (L.h σ) ≠ 0 := by
    intro h
    have e := A.injective (h.trans (map_zero A).symm)
    have he := L.H.unit σ
    simp [e] at he
  obtain ⟨B,act,tot⟩ := harmonic_slice_total w m ν L σ A.toContinuousLinearMap hA
    Q red.1 red.2 (fun Y sub ne cl inv => irr Y sub ne ⟨cl,inv⟩) _ (hin _) hn
  obtain ⟨b,hb,ne⟩ := harmonic_find_slice B y ny (tot hy)
  let W := invariantSpace L.D (D.family.levels (localExponent N w)) σ
  have fix : adjoint b y ∈ W := by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := (D.family.member (localExponent N w) k).mp hk
    have h : ttFiniteInsert w (pglAtHomeo w (projAt w r)) ∈ KLLevelSet N := by
      intro j
      by_cases e : j = w
      · subst j
        rw [tt_finsert_same,kOneImage_eq]
        exact ⟨r,hr,rfl⟩
      rw [tt_finsert_other _ _ e]
      exact harmonic_kl_one N j
    exact (tt_mixed_adjoint w L ν σ b (act b hb) (projAt w r) y).symm.trans
      (congrArg (adjoint b) (fy.2 _ h))
  letI := D.family.finite (localExponent N w) σ
  have pos : 0 < Module.finrank ℂ W := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨_,fix⟩,fun e => ne (congrArg Subtype.val e)⟩
  have dim : Module.finrank ℂ W = localExponent N w + 1 - (D.label σ).1 :=
    D.family.dim (localExponent N w) σ
  exact ⟨by omega,_,fix,ne⟩
end

variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (E : Finset (FinitePlace F))
    (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (L w))
    (R : ↥E → ℕ) (large : ∀ w, 2 ≤ R w)
    (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ) {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (sat : ι → Places S K → ℝ)
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "V" => KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E R)
local notation "U" => traceRight (finitePGLHaar F) ν

theorem harmonic_fixed_bounds (a : ∀ w, (L w).D.Ω) (Q X : Submodule ℂ H)
    (red : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (slice : ∀ w, harmonicHasSlice w (L w) (finitePGLHaar F) ν Q (a w))
    (wit : ∃ y ∈ Q, y ∈ KLFixed ν X (wwLevelIdeal E R) ∧ y ≠ 0) :
    (∀ w ∉ E, ((D w).label (a w)).1 = 0) ∧
    (∀ w : ↥E, ((D w.val).label (a w.val)).1 ≤ R w) := by
  have bound (w : FinitePlace F) := (harmonic_slice_conductor w ν (wwLevelIdeal E R)
    (L w) (D w) (a w) Q X red irr (slice w) wit).1
  constructor
  · intro w hw
    have h := bound w
    rw [wwLevelIdeal_exponent,dif_neg hw] at h
    exact Nat.eq_zero_of_le_zero h
  · intro w
    have h := bound w.val
    rwa [wwLevelIdeal_exponent,dif_pos w.property] at h

include bad large in
theorem harmonic_fixed_index (x : ∀ w, ι → (L w).D.Ω) (adm : ι → Prop)
    (block : ι → Submodule ℂ H)
    (red : ∀ i, adm i → harmonicReducing ν (block i))
    (irr : ∀ i, adm i → ∀ Y, Y ≤ block i → Y ≠ ⊥ → harmonicReducing ν Y → Y = block i)
    (slice : ∀ i, adm i → ∀ w, harmonicHasSlice w (L w) (finitePGLHaar F) ν (block i) (x w i))
    (dim : FiniteDimensional ℂ (V)) (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (realize : ∀ p : Finset ι, (∀ i ∈ p, (adm i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0) ∧
        ∀ w : ↥E, ((D w.val).label (x w.val i)).1 ≤ R w) →
      ∃ P : PacketModel E mixedTraceChar (fun w _ => L w) (fun w _ => x w) p (fun _ => 0) sat ν n H,
        P.ρ = U ∧ ∀ i u, P.vector i u ∈ block i.val) :
    ∃ p : Finset ι, p.card ≤ Module.finrank ℂ (V) ∧
      (∀ i, i ∈ p ↔ (adm i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0) ∧
        ∀ w : ↥E, ((D w.val).label (x w.val i)).1 ≤ R w) ∧
      (∀ i, i ∈ p ↔ adm i ∧ ∃ y ∈ block i, y ∈ V ∧ y ≠ 0) := by
  obtain ⟨p,A,P,_,_,_,card,crit,_,mem,u,nz,_⟩ :=
    harmonic_bounded_index E (fun w _ => L w) (fun w _ => x w) (fun w _ => D w)
      R large ν n bad sat (fun i => adm i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0)
      block dim model realize
  refine ⟨p,card,crit,fun i => ⟨fun hi => ?_,?_⟩⟩
  · have h := mem ⟨i,hi⟩ (u ⟨i,hi⟩)
    exact ⟨((crit i).mp hi).1.1,_,h.1,h.2,nz ⟨i,hi⟩⟩
  · rintro ⟨hi,wit⟩
    obtain ⟨out,inside⟩ := harmonic_fixed_bounds E L D R ν (fun w => x w i)
      (block i) (harmonicArchSpace ν n) (red i hi) (irr i hi) (slice i hi) wit
    exact (crit i).mpr ⟨⟨hi,out⟩,inside⟩

end QuadraticTwists.Hilbert.Hecke
