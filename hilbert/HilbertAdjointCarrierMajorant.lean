import HilbertAdjointBaseMajorant
import HilbertHarmonicSquarefreeUnion

/-! §29, lines 6810–6834. The fixed conductor test must dominate
the entire twist of the exact level before making sign selections.
We give criteria using the reverse label law, the complete atoms,
or the squarefree packets. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {ι : Type}

section Labels
variable {P : Type} (E : Finset P) (l r : P → ℕ)
    (adm : ℕ → ι → Prop) (L T : P → ι → LocalLabel)
    (tw : ι → ι) (s₀ : ℕ → Finset ι)

def adjointCarrierBound (E : Finset P) (l r : P → ℕ)
    (adm : ℕ → ι → Prop) (L : P → ι → LocalLabel)
    (tw : ι → ι) (s₀ : ℕ → Finset ι) : Prop :=
  ∀ k, ∀ i ∈ (s₀ k).image tw,
    (adm k i ∧ ∀ w ∉ E, (L w i).1 = 0) ∧
    ∀ w ∈ E, (L w i).1 ≤ max 2 (l w + 2*r w)

/-- The reverse bound follows by applying the forward conductor
estimate at the other member of the global involution. No involution
of the local model spaces is needed. -/
theorem adjoint_carrier_reverse
    (inv : Function.Involutive tw)
    (base : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ w, (L w i).1 = l w)
    (hl : ∀ w ∉ E, l w = 0)
    (stable : ∀ k i, adm k i ↔ adm k (tw i))
    (act : ∀ k i, adm k i → ∀ w, L w (tw i) = T w i)
    (ram : ∀ k i, adm k i → ∀ w ∈ E, ∃ z : ℕ, (T w i).1 ≤ (L w i).1 + r w*(2-z))
    (unram : ∀ k i, adm k i → ∀ w ∉ E, (T w i).1 = (L w i).1) :
    (∀ k i, i ∈ (s₀ k).image tw ↔ adm k i ∧ ∀ w, (T w i).1 = l w) ∧
    adjointCarrierBound E l r adm L tw s₀ := by
  have rev (k i) (hi : adm k i) (w) : (L w i).1 ≤ (T w i).1 + 2*r w ∨ w ∉ E := by
    by_cases hw : w ∈ E
    · left
      obtain ⟨z,hz⟩ := ram k _ ((stable k i).mp hi) w hw
      rw [← act k _ ((stable k i).mp hi),inv i,act k i hi] at hz
      rw [mul_comm 2]
      exact hz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    exact Or.inr hw
  have eq (k i) : i ∈ (s₀ k).image tw ↔ adm k i ∧ ∀ w, (T w i).1 = l w := by
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨ha,hb⟩ := (base k j).mp hj
      have ht := (stable k j).mp ha
      exact ⟨ht,fun w => by rw [← act k _ ht,inv j,hb]⟩
    · rintro ⟨hi,h⟩
      exact mem_image.mpr ⟨tw i,(base k _).mpr ⟨(stable k i).mp hi,
        fun w => by rw [act k i hi,h]⟩,inv i⟩
  refine ⟨eq,?_⟩
  intro k i hi
  obtain ⟨ha,ht⟩ := (eq k i).mp hi
  refine ⟨⟨ha,fun w hw => (unram k i ha w hw).symm.trans ((ht w).trans (hl w hw))⟩,?_⟩
  intro w hw
  have h := (rev k i ha w).resolve_right (not_not.mpr hw)
  rw [ht w] at h
  exact h.trans (le_max_right _ _)

/-- For the complete atom interface, recover the reverse labels
directly from membership in the atom of the original index. -/
theorem adjoint_carrier_atoms
    (base : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ w, (L w i).1 = l w)
    (ram : ∀ k, ∀ i ∈ s₀ k, ∀ w ∈ E, ∃ z : ℕ, (T w i).1 ≤ (L w i).1 + r w*(2-z))
    (A Z : ι → ℂ → ℂ) (Y Ω : HarmonicAtom E l r → ℕ → Finset ι)
    (packet : ∀ t, let z := harmonicAtomPair E l r t
      harmonicIndexedPacket E l (fun w => (z w).1.2) (fun w => some (z w).2.2)
        (fun w => some (z w).1.1) adm L T A Z tw s₀ (Y t) (Ω t)) :
    (∀ k, ∀ i ∈ s₀ k, ∀ w ∈ E, (L w (tw i),T w (tw i)) = (T w i,L w i)) ∧
    adjointCarrierBound E l r adm L tw s₀ := by
  have aux (k i) (hi : i ∈ s₀ k) :
      (adm k (tw i) ∧ ∀ w ∉ E, (L w (tw i)).1 = 0) ∧
      ∀ w ∈ E, (L w (tw i),T w (tw i)) = (T w i,L w i) ∧
        (L w (tw i)).1 ≤ l w + 2*r w := by
    have bound (w : E) : (T w i).1 ≤ l w.val + 2*r w.val := by
      obtain ⟨z,hz⟩ := ram k i hi w w.property
      rw [((base k i).mp hi).2 w] at hz
      rw [mul_comm 2]
      exact hz.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
    let t : HarmonicAtom E l r := fun w =>
      ((T w i).2,(L w i).2,⟨_,Nat.lt_succ_of_le (bound w)⟩)
    have he : (fun w : E => (T w i,L w i)) = fun w : E => harmonicAtomPair E l r t w := by
      funext w
      simp only [harmonicAtomPair,dif_pos w.property,t]
      exact Prod.ext rfl (Prod.ext (((base k i).mp hi).2 w) rfl)
    have hy := ((packet t).1 k i).mpr
      ((harmonic_atom_iff E l r adm L T s₀ base t k i).mpr ⟨hi,he⟩)
    obtain ⟨had,sel⟩ := ((packet t).2.1 k (tw i)).mp (((packet t).2.2.1 k i).mp hy)
    refine ⟨⟨had,fun w hw => by simpa only [harmonicJointRule,if_neg hw] using sel w⟩,?_⟩
    intro w hw
    have hs := sel w
    rw [harmonicJointRule,if_pos hw] at hs
    obtain ⟨lev,sg,old,cond⟩ := hs
    have eq : (L w (tw i),T w (tw i)) = (T w i,L w i) := by
      have hh : (T w i,L w i) = harmonicAtomPair E l r t w := congrFun he ⟨w,hw⟩
      rw [hh]
      refine Prod.ext (Prod.ext (cond _ rfl) sg) (Prod.ext ?_ (old _ rfl))
      simpa only [harmonicAtomPair,dif_pos hw] using lev
    refine ⟨eq,?_⟩
    exact (congrArg (fun p : JointLabel => p.1.1) eq).le.trans (bound ⟨w,hw⟩)
  refine ⟨fun k i hi w hw => ((aux k i hi).2 w hw).1,?_⟩
  intro k j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact ⟨(aux k i hi).1,fun w hw => ((aux k i hi).2 w hw).2.trans (le_max_right _ _)⟩

end Labels
variable {F : Type} [Field F] [NumberField F]
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
attribute [local instance] trace_product_haar
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

/-- The squarefree interface specifies only signs. Solve for the
pattern of each original index using the off-pattern sign law. The
support of a local test for that pattern bounds the twisted level. -/
theorem adjoint_carrier_patterns {S : Type} (E : Finset P)
    (N : ∀ w : P, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (l r c₀ : P → ℕ) (w : S → P) (inj : Function.Injective w)
    (σ : P → ℤˣ) (twist : ∀ u, (N u).D.Ω → (N u).D.Ω)
    (δ : ℕ → ℝ) (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (tests : ∀ e u n, localTestConclusion (N u).D (D u).label (N u).h
      (twist u) (r u) (c₀ u)
      (harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u) (δ n))
    (adm : ℕ → ι → Prop) (x : ∀ w, ι → (N w).D.Ω)
    (A Z : ι → ℂ → ℂ) (tw : ι → ι)
    (s₀ : ℕ → Finset ι) (Y Ω : (S → ℤˣ) → ℕ → Finset ι)
    (base : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ u, ((D u).label (x u i)).1 = l u)
    (away : ∀ k, ∀ i ∈ s₀ k, ∀ u ∈ E, u ∉ Set.range w →
      ((D u).label (twist u (x u i))).2 = squarefreeBool (σ u))
    (packet : ∀ e, harmonicIndexedPacket E l (squarefreeSigns w σ e)
      (fun _ => none) (fun _ => none) adm
      (fun u i => (D u).label (x u i)) (fun u i => (D u).label (twist u (x u i)))
      A Z tw s₀ (Y e) (Ω e)) :
    adjointCarrierBound E c₀ r adm (fun u i => (D u).label (x u i)) tw s₀ := by
  intro k j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  let b := fun u => ((D u).label (twist u (x u i))).2
  let e := fun p => (σ (w p))⁻¹ * squarefreeUnit (b (w p))
  have matchSign (u) (hu : u ∈ E) : b u = squarefreeSigns w σ e u := by
    by_cases h : u ∈ Set.range w
    · obtain ⟨p,rfl⟩ := h
      rw [squarefreeSigns,inj.extend_apply]
      simp only [e,mul_inv_cancel_left]
      cases b (w p) <;> decide
    rw [squarefreeSigns,Function.extend_apply' _ _ _ h,mul_one]
    exact away k i hi u hu h
  obtain ⟨ha,hlev⟩ := (base k i).mp hi
  have hy : i ∈ Y e k := ((packet e).1 k i).mpr
    ⟨ha,hlev,fun u hu => ⟨matchSign u hu,by simp,by simp⟩⟩
  obtain ⟨had,sel⟩ := ((packet e).2.1 k (tw i)).mp (((packet e).2.2.1 k i).mp hy)
  refine ⟨⟨had,fun u hu => by simpa only [harmonicJointRule,if_neg hu] using sel u⟩,?_⟩
  intro u _
  obtain ⟨_,_,sub,_⟩ := harmonic_local_limits u (N u) (D u) (mixed_trace_exact u)
    (twist u) (r u) (c₀ u)
    (harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u)
    δ he ht (tests e u)
  exact sub (show harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none)
    (fun _ => none) u (twistPair (D u).label (twist u) (x u (tw i))) from sel u)

variable [IsTotallyReal F] [Countable F]
variable (E : Finset (FinitePlace F))
    (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (x : ∀ w, ι → (N w).D.Ω)

include v cover axis ha in
theorem adjoint_carrier_majorant (l r : P → ℕ)
    (h : ℕ → V → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → P → ℂˣ) (Lfin : ℕ → ι → ℂ → ℂ)
    (ρ : ℕ → ι → Finset P → ℂ) (adm : ℕ → ι → Prop)
    (models : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (h k) (hh k)
        (fun w _ => x w) (α k) (Lfin k) (fun i U => ‖ρ k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0)) :
    ∃ B W : ℝ, ∀ᶠ k in atTop,
      let K := ∏ j, 2 * (h k j:ℝ)
      let m := adjointWeightedMass (fun j => 2*h k j-1) (ρ k) E
      ∃ p : Finset ι, adjointBaseWW E K B W p m (α k) ∧
      ∀ (tw : ι → ι) (s₀ : ℕ → Finset ι),
      adjointCarrierBound E l r adm (fun u i => (D u).label (x u i)) tw s₀ →
      let Y := (s₀ k).image tw
      Y ⊆ p ∧
      ∀ g : ι → ∀ u : P, u ∉ E → AdjointGoodData u,
      (∀ i ∈ Y, ∀ q : Places (mixedPrimeSet E) K,
        (adjointNormParam E (g i) (goodPlace q) : ℂ).re = (α k i (goodPlace q):ℂ).re) →
      ∃ G : ι → ∀ u : P, u ∉ E → AdjointGoodData u,
        (∀ i ∈ Y, G i = g i) ∧
        WW (mixedPrimeSet E) K B W p m (fun i => harmonicTraceCoeff E (adjointNormParam E (G i))) ∧
        ∀ (b : ι → Finset P → ℂ), (∀ i ∈ Y, ‖b i E‖^2 = ‖ρ k i E‖^2) →
        ∀ Ω : Finset ι, Ω ⊆ Y → ∀ i ∈ p,
          (if i ∈ Ω then adjointWeightedMass (fun j => 2*h k j-1) b E i else 0) ≤ m i := by
  choose U hu using fun u : P => harmonic_packet_cutoff u (N u) (D u)
    (mixed_trace_exact u) (r u) (l u)
  let T := fun u (_ : u ∈ E) => { N u with B := U u }
  refine ⟨∏ u ∈ E, familyIntegral E mixedTraceChar T u, ttWWCost E T (1/4),?_⟩
  filter_upwards [models (fun u _ => U u)] with k shell
  intro K m
  obtain ⟨p,spec,ww⟩ := adjoint_base_cut E η v cover ξ s axis ha N D x r l U hu
    (h k) (hh k) (α k) (Lfin k) (ρ k)
    (fun i => adm k i ∧ ∀ u ∉ E, ((D u).label (x u i)).1 = 0) shell
  refine ⟨p,ww,?_⟩
  intro tw s₀ bound Y
  have sub : Y ⊆ p := fun i hi => (spec i).mpr (bound k i hi)
  refine ⟨sub,?_⟩
  intro g hg
  obtain ⟨G,keep,_,tr⟩ := ww Y sub g hg
  refine ⟨G,keep,tr,?_⟩
  intro b eq Ω hs i _
  by_cases hi : i ∈ Ω
  · rw [if_pos hi]
    simp only [adjointWeightedMass,adjointMass,m,eq i (hs hi),le_refl]
  rw [if_neg hi]
  unfold m adjointWeightedMass
  rw [adjoint_packet_mass E _ _ (ρ k i E) rfl]
  exact div_nonneg (sq_nonneg _) (spectralDen_pos E _ (fun j => (tt_row_weight (hh k j)).1)).le

end QuadraticTwists.Hilbert.Hecke
