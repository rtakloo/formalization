import HilbertHarmonicAmbientDisk
import HilbertHarmonicTensorExtension

/-! §24, 5514–5519. Finite smoothness and the lowest rotation type
of the exact base tensor. Only decay at infinity on cuspidal lowest
vectors is used for the bound. -/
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
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
local notation "X" => ℓ²(Bool × ℕ, ℂ)
local notation "v₀" => harmonicMonomials (false,0)
attribute [local instance] adelicMeas adelicBorel
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "R" => traceRight m η

set_option quotPrecheck false
local notation "X₀" => (fun i w => (M₀ w).D.X (x w i))
local notation "d₀" => (fun i w => (M₀ w).D.ρ (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y w) (D₀ w) (x w i))

variable (Z : ι → Type) [∀ i, NormedAddCommGroup (Z i)]
  [∀ i, InnerProductSpace ℂ (Z i)]
  (π : ∀ i, TraceGroup F → Z i ≃ₗᵢ[ℂ] Z i)
  (e : ∀ i, Z i →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η))
  (A : ℕ → InfinitePlace F → RealPGL → ℓ²(Bool × ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool × ℕ, ℂ))

/-- A finite smooth cusp vector in the lowest line at every real place
has a continuous representative vanishing at infinity. -/
def harmonicLowestDecay (ξ : Measure (AdeleRing (𝓞 F) F)) (S : Set (AdeleRing (𝓞 F) F)) : Prop :=
  ∀ (n : V → ℕ) (v : H₀), v ∈ harmonicCuspSpace m η ξ S →
    (∀ᶠ g : FinitePGL F in 𝓝 1, R (g,1) v = v) →
    (∀ j, (∀ θ : ℝ, R (1,Pi.mulSingle j (realClass (klRotation θ))) v =
      Complex.exp (θ * ttDiskRate (n j) false 0) • v) ∧
      ∃ (D : RealVector degreeHaar (n j)) (B : D.X →L[ℂ] H₀), B D.v = v ∧
        ∀ g u, R (1,Pi.mulSingle j g) (B u) = B (D.ρ g u)) →
    ∃ φ : TraceQuotient F → ℂ, Continuous φ ∧ ⇑v =ᵐ[Ω] φ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : Set (TraceQuotient F), IsCompact K ∧ ∀ y ∉ K, ‖φ y‖ ≤ ε

omit [Countable F] [IsTotallyReal F] in
/-- The finite part of the specified tensor is fixed on a neighborhood of the identity. -/
theorem harmonic_lowest_level (T : Finset P) (i : ι)
    (hs : ∀ w ∉ T, ((D₀ w).label (x w i)).1 = 0) :
    let z := fun w => if w ∈ T then (M₀ w).h (x w i) else u₀ i w
    ∀ᶠ g : FinitePGL F in 𝓝 1, ∀ w, d₀ i w (g w) (z w) = z w := by
  intro z
  have openT : IsOpen (restrictedWindow unitAt T) :=
    RestrictedProduct.isOpen_forall_imp_mem (p:=fun w => w ∉ T) integralPGL_open
  have oneT : (1 : FinitePGL F) ∈ restrictedWindow unitAt T :=
    fun w _ => (integralPGL (fieldAt w)).one_mem
  have inside : ∀ᶠ g : FinitePGL F in 𝓝 1, ∀ w ∈ T,
      d₀ i w (g w) ((M₀ w).h (x w i)) = (M₀ w).h (x w i) := by
    apply (eventually_all_finset T).mpr
    intro w _
    let l := max 2 ((D₀ w).label (x w i)).1
    have fix := family_shell_fixed w (M₀ w).D (M₀ w).ψ (M₀ w).P (M₀ w).h (M₀ w).H
      (D₀ w).label (D₀ w).x (D₀ w).family l (le_max_left _ _) (x w i) (le_max_right _ _)
    have op := ((D₀ w).family.opn l).preimage (restricted_eval unitAt w)
    have h1 : (1 : FinitePGL F) ∈ (fun g : FinitePGL F => g w) ⁻¹'
        ((D₀ w).family.levels l : Set (M₀ w).D.G) := ((D₀ w).family.levels l).one_mem
    filter_upwards [op.mem_nhds h1] with g hg
    exact fix (g w) hg
  filter_upwards [inside,openT.mem_nhds oneT] with g hin hout w
  by_cases hw : w ∈ T
  · simpa only [z,if_pos hw] using hin w hw
  simp only [z,if_neg hw]
  exact (harmonic_restricted_spherical Y x D₀ i w (hs w hw)).2.2.1 _ (hout w hw)

/-- Varying one disk coordinate gives a bounded intertwiner for the lowest vector,
including when the fixed finite factors have zero product norm. -/
theorem harmonic_lowest_tensor (k : ℕ) (L : (V → X) → H₀) (a : ℂ)
    (pair : ∀ c d, ⟪L c,L d⟫_ℂ = a * ∏ j, ⟪c j,d j⟫_ℂ)
    (inter : ∀ c g, R (1,g) (L c) = L (fun j => A k j (g j) (c j)))
    (act : ∀ j, HarmonicMonomialAction (n₀ k j) (A k j))
    (hh : ∀ j, 2 ≤ H k j) (j : V) :
    let v := L (fun _ => v₀)
    (∀ θ : ℝ, R (1,Pi.mulSingle j (realClass (klRotation θ))) v =
      Complex.exp (θ * ttDiskRate (n₀ k j) false 0) • v) ∧
      ∃ (D : RealVector degreeHaar (n₀ k j)) (B : D.X →L[ℂ] H₀), B D.v = v ∧
        ∀ g u, R (1,Pi.mulSingle j g) (B u) = B (D.ρ g u) := by
  intro v
  let c := fun _ : V => v₀
  let f := fun y : X => L (Function.update c j y)
  have gram (y z : X) : ⟪f y,f z⟫_ℂ = a * ⟪y,z⟫_ℂ := by
    unfold f
    rw [pair,prod_eq_single_of_mem j (mem_univ _) ?_]
    · simp only [Function.update_self]
    intro l _ hl
    rw [Function.update_of_ne hl,Function.update_of_ne hl]
    change ⟪v₀,v₀⟫_ℂ = 1
    rw [orthonormal_iff_ite.mp harmonicMonomials.orthonormal,if_pos rfl]
  obtain ⟨B,hB,_⟩ := harmonic_scaled_pairing f a gram
  have base : B v₀ = v := by
    rw [hB]
    exact congrArg L (Function.update_eq_self j c)
  have law (g : RealPGL) (u : X) : R (1,Pi.mulSingle j g) (B u) = B (A k j g u) := by
    rw [hB,hB]
    unfold f
    rw [inter]
    apply congrArg L
    funext l
    by_cases hl : l = j
    · subst l
      rw [Pi.mulSingle_eq_same,Function.update_self,Function.update_self]
    rw [Pi.mulSingle_eq_of_ne hl,Function.update_of_ne hl,Function.update_of_ne hl]
    apply (A k l 1).injective
    rw [← (act l).rep,one_mul]
  refine ⟨?_,harmonicMonomialVector (act j) (by have := hh j; dsimp; omega)
    (by have := hh j; exact ⟨H k j,by dsimp; omega⟩),B,base,law⟩
  intro θ
  have rot : A k j (realClass (klRotation θ)) v₀ =
      Complex.exp (θ * ttDiskRate (n₀ k j) false 0) • v₀ :=
    harmonic_monomial_rotation (act j) false 0 θ
  rw [← base,law,rot,map_smul]

/-- A single decay hypothesis on finite-smooth cuspidal lowest vectors supplies the
bounded continuous representatives for the very same tensor in each enlarged packet. -/
theorem harmonic_lowest_decay (ξ : Measure (AdeleRing (𝓞 F) F)) (S : Set (AdeleRing (𝓞 F) F))
    (U : lp Z 2 ≃ₗᵢ[ℂ] (harmonicCuspSpace m η ξ S))
    (action : ∀ i g (v : Z i), R g (U (lp.single 2 i v)) = U (lp.single 2 i (π i g v)))
    (coord : ∀ i (v : Z i), (U (lp.single 2 i v) : H₀) = e i v)
    (hh : ∀ k j, 2 ≤ H k j)
    (act : ∀ k j, HarmonicMonomialAction (n₀ k j) (A k j))
    (decay : harmonicLowestDecay η ξ S)
    (tensors :
      ∀ k i, adm k i →
      ∃ t : (∀ w, X₀ i w) → (V → X) → Z i,
        (∀ (z y : ∀ w, X₀ i w) (c d : V → X), (∀ᶠ w in cofinite, z w = u₀ i w) →
          (∀ᶠ w in cofinite, y w = u₀ i w) →
          ⟪t z c,t y d⟫_ℂ = (∏ᶠ w, ⟪z w,y w⟫_ℂ) * ∏ j, ⟪c j,d j⟫_ℂ) ∧
        (∀ (z : ∀ w, X₀ i w) (c : V → X) (g : TraceGroup F), (∀ᶠ w in cofinite, z w = u₀ i w) →
          π i g (t z c) = t (fun w => d₀ i w (g.1 w) (z w)) (fun j => A k j (g.2 j) (c j)))) :
    harmonicAmbientInput E η Y x H D₀ Q Z π e A := by
  intro k i ok
  obtain ⟨t,pair,equiv⟩ := tensors k i ok
  refine ⟨t,pair,equiv,?_⟩
  intro T _ hs
  let z := fun w => if w ∈ T then (M₀ w).h (x w i) else u₀ i w
  have hz : ∀ᶠ w in cofinite, z w = u₀ i w := by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with w hw
    exact if_neg hw
  let L := fun c => e i (t z c)
  have tr (g : TraceGroup F) (c : V → X) : R g (L c) =
      e i (t (fun w => d₀ i w (g.1 w) (z w)) (fun j => A k j (g.2 j) (c j))) := by
    unfold L
    rw [← coord,action,coord,equiv z c g hz]
  have fin : ∀ᶠ g : FinitePGL F in 𝓝 1, R (g,1) (L (fun _ => v₀)) = L (fun _ => v₀) := by
    filter_upwards [harmonic_lowest_level Y x D₀ T i hs] with g hg
    have one : (fun j : V => A k j 1 v₀) = fun _ => v₀ := by
      funext j
      apply (A k j 1).injective
      rw [← (act k j).rep,one_mul]
    rw [tr]
    change e i (t (fun w => d₀ i w (g w) (z w)) (fun j => A k j 1 v₀)) = _
    rw [one,show (fun w => d₀ i w (g w) (z w)) = z from funext hg]
  have arch (c : V → X) (g : V → RealPGL) : R (1,g) (L c) = L (fun j => A k j (g j) (c j)) := by
    rw [tr]
    have one : (fun w => d₀ i w 1 (z w)) = z := by
      funext w
      apply ((M₀ w).D.ρ (x w i) 1).injective
      rw [← (M₀ w).D.rep,one_mul]
    change e i (t (fun w => d₀ i w 1 (z w)) (fun j => A k j (g j) (c j))) = _
    rw [one]
  have cusp : L (fun _ => v₀) ∈ harmonicCuspSpace m η ξ S := by
    unfold L
    rw [← coord]
    exact (U _).property
  obtain ⟨φ,cont,rep,small⟩ := decay (n₀ k) _ cusp fin
    (harmonic_lowest_tensor η H A k L (∏ᶠ w, ⟪z w,z w⟫_ℂ)
      (fun c d => ((e i).inner_map_map _ _).trans (pair z z c d hz hz)) arch (act k) (hh k))
  obtain ⟨K,hK,out⟩ := small 1 zero_lt_one
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn cont.continuousOn
  refine ⟨φ,cont,rep,max b 1,fun y => ?_⟩
  by_cases hy : y ∈ K
  · exact (hb y hy).trans (le_max_left _ _)
  exact (out y hy).trans (le_max_right _ _)

end QuadraticTwists.Hilbert.Hecke
