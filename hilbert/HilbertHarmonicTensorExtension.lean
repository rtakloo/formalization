import HilbertHarmonicGoodKirillov

/-! §24 lines 5487–5493. Recover a bounded local intertwiner by
varying one omitted coordinate in a finite tensor product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
open Finset
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 4000000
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

/-- A zero scale is allowed, e.g. when another tensor factor vanishes. -/
theorem harmonic_scaled_pairing {X Z : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] (f : X → Z) (a : ℂ)
    (pair : ∀ x y, ⟪f x,f y⟫_ℂ = a * ⟪x,y⟫_ℂ) :
    ∃ A : X →L[ℂ] Z, (∀ x, A x = f x) ∧ ∀ x, ‖A x‖ = Real.sqrt ‖a‖ * ‖x‖ := by
  have normf (x : X) : ‖f x‖ = Real.sqrt ‖a‖ * ‖x‖ := by
    have h := congrArg norm (pair x x)
    simp only [inner_self_eq_norm_sq_to_K,norm_mul,norm_pow,RCLike.norm_ofReal,
      Real.norm_eq_abs,abs_norm] at h
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
    exact h
  let A : X →ₗ[ℂ] Z := {
    toFun := f
    map_add' := by
      intro x y
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜:=ℂ)).mp
      simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,pair]
      ring
    map_smul' := by
      intro c x
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜:=ℂ)).mp
      simp only [RingHom.id_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,pair]
      ring }
  exact ⟨A.mkContinuous _ (fun x => (normf x).le),fun _ => rfl,normf⟩

/-- Tensor maps on finite extensions need agree only when every added
factor is at its chosen unit vector. -/
def harmonicProductTensor (k : ℕ) (i : ι) : Prop :=
  let K := ∏ j, 2 * (H k j:ℝ)
  let J := Places (mixedPrimeSet E) K
  let W := packetPlaces E (mixedPrimeSet E) K
  ∃ (arch : ∀ j, RealVector (η j) (n₀ k j))
    (t : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
      (∀ j, (arch j).X) → H₀),
    (∀ u b c, t u b c ∈ Q i) ∧
    (∀ S : Finset P, Disjoint W S →
      ∃ t' : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
        (∀ j, (arch j).X) → (∀ w : ↥S, X₀ i w.val) → H₀,
      (∀ u b c, t' u b c (fun w => u₀ i w.val) = t u b c) ∧
      (∀ u b c r v d e s, ⟪t' u b c r,t' v d e s⟫_ℂ =
        (((∏ w, ⟪u w,v w⟫_ℂ) * ∏ j, ⟪b j,d j⟫_ℂ) * ∏ j, ⟪c j,e j⟫_ℂ) *
          ∏ w, ⟪r w,s w⟫_ℂ) ∧
      ∀ u b c r (g : TraceGroup F), R (finiteTruncate (W ∪ S) g.1,g.2) (t' u b c r) =
        t' (fun w => d₀ i w.val (g.1 w.val) (u w))
          (fun j => d₀ i (goodPlace j) (g.1 (goodPlace j)) (b j))
          (fun j => (arch j).ρ (g.2 j) (c j))
          (fun w => d₀ i w.val (g.1 w.val) (r w))) ∧
    ∀ j : V, let D := arch j
        ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : UniformSpace Z)
          (_ : IsUniformAddGroup Z) (_ : ContinuousSMul ℂ Z) (_ : BaireSpace Z)
          (_ : FirstCountableTopology Z) (σ : RealPGL →* Module.End ℂ Z) (e : Z) (T₀ : Z →ₗ[ℂ] D.X),
          Continuous T₀ ∧ T₀ e = D.v ∧ (∀ g z, T₀ (σ g z) = D.ρ g (T₀ z)) ∧
          (∀ z, ∃ f : RealPGL → ℂ, Continuous f ∧ Integrable f (η j) ∧
            T₀ z = ∫ g, f g • D.ρ g D.v ∂η j) ∧
          (∀ z, t (fun w => (M₀ w.val).h (x w.val i))
            (fun k => u₀ i (goodPlace k)) (Function.update (fun k => (arch k).v) j (T₀ z)) ∈ C) ∧
          ∀ d f : Z →L[ℂ] ℂ,
            (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
            (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
            ∀ z w, d z * f w = d w * f z

theorem harmonic_extend_tensor (k : ℕ) (i : ι)
    (product : harmonicProductTensor E η Y x H D₀ Q k i) :
    harmonicKirillovTensor E η Y x H D₀ Q k i := by
  let K := ∏ j, 2 * (H k j:ℝ)
  let J := Places (mixedPrimeSet E) K
  let W := packetPlaces E (mixedPrimeSet E) K
  obtain ⟨arch,t,mem,extend,smooth⟩ := product
  obtain ⟨t',compat,pair,act⟩ := extend ∅ (by simp)
  let r : ∀ w : ↥(∅ : Finset P), X₀ i w.val := fun w => u₀ i w.val
  refine ⟨arch,t,mem,?_,?_,?_,smooth⟩
  · intro u b c v d e
    rw [← compat,← compat v,pair]
    simp
  · intro u b c g
    have he : (fun w : ↥(∅ : Finset P) => d₀ i w.val (g.1 w.val) (r w)) = r := by
      funext w
      rcases w with ⟨w,hw⟩
      simp at hw
    have h := act u b c r g
    rw [union_empty,he] at h
    simpa only [r,compat] using h
  intro u b c w hw
  let S : Finset P := {w}
  obtain ⟨T,ref,gram,action⟩ := extend S (disjoint_singleton_right.mpr hw)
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
  refine ⟨A,?_,?_⟩
  · rw [hA]
    exact (congrArg (T u b c) (Function.update_eq_self j (fun l : ↥S => u₀ i l.val))).trans
      (ref _ _ _)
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

end QuadraticTwists.Hilbert.Hecke
