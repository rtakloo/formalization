import HilbertHarmonicBlockDisk
import HilbertHarmonicTensorExtension

/-! §24, lines 5487–5493. Keep the base tensor and all real factors
fixed when recovering the actions on the spherical product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped ContDiff
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "S₀" => mixedPrimeSet E
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "α" => (fun (_ : ℕ) i w => harmonicClassAlpha w (M₀ w) (D₀ w) (x w i))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "adm" => (fun k i => ∃ y ∈ Q i, y ∈ harmonicArchSpace η (n₀ k) ∧ y ≠ 0)
local notation "R" => traceRight m η

set_option quotPrecheck false
local notation "X₀" => (fun i w => (M₀ w).D.X (x w i))
local notation "d₀" => (fun i w => (M₀ w).D.ρ (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y w) (D₀ w) (x w i))

section
variable (K : ℝ) (n : InfinitePlace F → ℕ) (i : ι)
    (arch : ∀ j, RealVector (η j) (n j))
local notation "J" => Places (mixedPrimeSet E) K
local notation "W" => packetPlaces E (mixedPrimeSet E) K

/-- Only extensions by at most one place are needed. -/
def harmonicSmallExtensions (base : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
      (∀ j, (arch j).X) → H₀) : Prop :=
    ∀ S : Finset P, S.card ≤ 1 → Disjoint W S →
      ∃ t' : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
        (∀ j, (arch j).X) → (∀ w : ↥S, X₀ i w.val) → H₀,
      (∀ u b c, base u b c = t' u b c (fun w => harmonicGoodUnit w.val (Y w.val) (D₀ w.val) (x w.val i))) ∧
      (∀ u b c r v d e s, ⟪t' u b c r,t' v d e s⟫_ℂ =
        (((∏ w, ⟪u w,v w⟫_ℂ) * ∏ j, ⟪b j,d j⟫_ℂ) * ∏ j, ⟪c j,e j⟫_ℂ) *
          ∏ w, ⟪r w,s w⟫_ℂ) ∧
      ∀ u b c r (g : TraceGroup F), R (finiteTruncate (W ∪ S) g.1,g.2) (t' u b c r) =
        t' (fun w => d₀ i w.val (g.1 w.val) (u w))
          (fun j => d₀ i (goodPlace j) (g.1 (goodPlace j)) (b j))
          (fun j => (arch j).ρ (g.2 j) (c j))
          (fun w => d₀ i w.val (g.1 w.val) (r w))

/-- The original tensor, with no smoothness assumptions. The local
intertwiner has its full pairing, including at zero scale. -/
theorem harmonic_finite_slots
    (t : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
      (∀ j, (arch j).X) → H₀)
    (extend : harmonicSmallExtensions E η Y x D₀ K n i arch t) :
    (∀ u b c v d e, ⟪t u b c,t v d e⟫_ℂ =
      ((∏ w, ⟪u w,v w⟫_ℂ) * ∏ j, ⟪b j,d j⟫_ℂ) * ∏ j, ⟪c j,e j⟫_ℂ) ∧
    (∀ u b c (g : TraceGroup F), R (finiteTruncate W g.1,g.2) (t u b c) =
      t (fun w => d₀ i w.val (g.1 w.val) (u w))
        (fun j => d₀ i (goodPlace j) (g.1 (goodPlace j)) (b j))
        (fun j => (arch j).ρ (g.2 j) (c j))) ∧
    (∀ u b c, ∀ w ∉ W, ∃ f : X₀ i w →L[ℂ] H₀, f (u₀ i w) = t u b c ∧
      (∀ y z, ⟪f y,f z⟫_ℂ = (((∏ w, ⟪u w,u w⟫_ℂ) * ∏ j, ⟪b j,b j⟫_ℂ) *
        ∏ j, ⟪c j,c j⟫_ℂ) * ⟪y,z⟫_ℂ) ∧
      ∀ g y, f (d₀ i w g y) = R (ttFiniteInsert w g,1) (f y)) := by
  obtain ⟨t',compat,pair,act⟩ := extend ∅ (by simp) (by simp)
  let r : ∀ w : ↥(∅ : Finset P), X₀ i w.val := fun w => u₀ i w.val
  refine ⟨?_,?_,?_⟩
  · intro u b c v d e
    rw [compat,compat v,pair]
    simp
  · intro u b c g
    have he : (fun w : ↥(∅ : Finset P) => d₀ i w.val (g.1 w.val) (r w)) = r := by
      funext w
      rcases w with ⟨w,hw⟩
      simp at hw
    have h := act u b c r g
    rw [union_empty,he] at h
    simpa only [r,← compat] using h
  intro u b c w hw
  let S : Finset P := {w}
  obtain ⟨T,ref,gram,action⟩ := extend S (by simp [S]) (disjoint_singleton_right.mpr hw)
  let j : ↥S := ⟨w,mem_singleton_self w⟩
  have unique (l : ↥S) : l = j := Subtype.ext (mem_singleton.mp l.property)
  let a := fun y : X₀ i w => Function.update (fun l : ↥S => u₀ i l.val) j y
  let f := fun y => T u b c (a y)
  let μ := ((∏ w, ⟪u w,u w⟫_ℂ) * ∏ j, ⟪b j,b j⟫_ℂ) * ∏ j, ⟪c j,c j⟫_ℂ
  have hpair (y z) : ⟪f y,f z⟫_ℂ = μ * ⟪y,z⟫_ℂ := by
    unfold f
    rw [gram,prod_eq_single_of_mem j (mem_univ _) (fun l _ h => (h (unique l)).elim)]
    simp only [a,Function.update_self]
    rfl
  obtain ⟨A,hA,_⟩ := harmonic_scaled_pairing f μ hpair
  refine ⟨A,?_,fun y z => by rw [hA,hA]; exact hpair y z,?_⟩
  · rw [hA]
    exact (congrArg (T u b c) (Function.update_eq_self j (fun l : ↥S => u₀ i l.val))).trans
      (ref _ _ _).symm
  intro g y
  let b₀ := ttFiniteInsert w g
  have tr : finiteTruncate (W ∪ S) b₀ = b₀ := by
    apply Subtype.ext
    funext l
    change finiteTruncate _ b₀ l = b₀ l
    by_cases h : l ∈ W ∪ S
    · exact truncate_inside _ _ _ h
    rw [truncate_outside _ _ _ h]
    have hn : l ≠ w := by
      intro e
      subst l
      exact h (mem_union_right _ j.property)
    exact (tt_finsert_other _ _ hn g).symm
  have one (l : P) (hl : l ∈ W) (v : X₀ i l) : d₀ i l (b₀ l) v = v := by
    have hn : l ≠ w := fun e => hw (e ▸ hl)
    rw [show b₀ l = 1 from tt_finsert_other _ _ hn g]
    apply ((M₀ l).D.ρ (x l i) 1).injective
    rw [← (M₀ l).D.rep,one_mul]
  have e := action u b c (a y) (b₀,1)
  dsimp only at e
  rw [tr] at e
  rw [hA,hA]
  refine Eq.trans ?_ e.symm
  unfold f
  congr 1
  · funext l
    exact (one l.val (mem_union_left _ l.property) _).symm
  · funext l
    exact (one _ (mem_union_right E (mem_image.mpr ⟨l,mem_univ _,rfl⟩)) _).symm
  · funext l
    change c l = (arch l).ρ 1 (c l)
    apply ((arch l).ρ 1).injective
    rw [← (arch l).data.rep,one_mul]
  · funext l
    rw [unique l]
    simp only [a,Function.update_self,j,b₀,tt_finsert_same]

end

/-- Disk data and the bounded representative refer to the same tensor
as the compatible products. -/
def harmonicProductDisk (k : ℕ) (i : ι) : Prop :=
  let K := ∏ j, 2 * (H k j:ℝ)
  let J := Places (mixedPrimeSet E) K
  ∃ (arch : ∀ j, RealVector (η j) (n₀ k j))
    (t : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
      (∀ j, (arch j).X) → H₀),
    (∀ u b c, t u b c ∈ Q i) ∧
    harmonicSmallExtensions E η Y x D₀ K (n₀ k) i arch t ∧
    (∃ φ : TraceQuotient F → ℂ, Continuous φ ∧
      ⇑(t (fun w => (M₀ w.val).h (x w.val i)) (fun j => u₀ i (goodPlace j))
        (fun j => (arch j).v)) =ᵐ[Ω] φ ∧ ∃ b : ℝ, ∀ y, ‖φ y‖ ≤ b) ∧
    (∀ j : V, let D := arch j
        ∃ basis : HilbertBasis (Bool × ℕ) ℂ D.X,
        (∀ b q θ, ttDiskOrbit D.ρ (basis (b,q)) θ =
          Complex.exp (θ*ttDiskRate (n₀ k j) b q) • basis (b,q)) ∧
        (∀ (b : Bool) (g : RealMatˣ), 0 < g.val.det → ∀ (c : Bool) (q : ℕ),
          ⟪D.ρ (realClass (if b then realFlip*g else g)) D.v,basis (c,q)⟫_ℂ =
            if b = c then ⟪D.ρ (realClass g) D.v,D.v⟫_ℂ *
              (ttDiskFactor (n₀ k j) q * (realDen (realFlip*g).val / realDen g.val)^q) else 0) ∧
        ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : UniformSpace Z)
          (_ : IsUniformAddGroup Z) (_ : ContinuousSMul ℂ Z) (_ : BaireSpace Z)
          (_ : FirstCountableTopology Z) (σ : RealPGL →* Module.End ℂ Z) (e : Z) (T₀ : Z →ₗ[ℂ] D.X),
          Continuous T₀ ∧ T₀ e = D.v ∧ (∀ g z, T₀ (σ g z) = D.ρ g (T₀ z)) ∧
          (∀ z, ContDiff ℝ ∞ (fun θ => T₀ (σ (realClass (klRotation θ)) z))) ∧
          ∀ d f : Z →L[ℂ] ℂ,
            (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
            (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
            ∀ z w, d z * f w = d w * f z)

theorem harmonic_product_disk (k : ℕ) (i : ι)
    (product : harmonicProductDisk E η Y x H D₀ Q k i) :
    harmonicBlockDisk E η Y x H D₀ Q k i := by
  obtain ⟨arch,t,mem,extend,low,disk⟩ := product
  obtain ⟨pair,act,tail⟩ := harmonic_finite_slots E η Y x D₀ _ (n₀ k) i arch t extend
  refine ⟨arch,t,mem,pair,act,?_,low,disk⟩
  intro u b c w hw
  obtain ⟨A,ref,_,inter⟩ := tail u b c w hw
  exact ⟨A,ref,inter⟩

end QuadraticTwists.Hilbert.Hecke
