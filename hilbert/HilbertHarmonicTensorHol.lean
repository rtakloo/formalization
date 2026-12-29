import HilbertHarmonicAmbientDisk
import HilbertHarmonicPacketHol

/-! §24, 5514–5516. Archimedean holomorphy of the prescribed lowest
tensor, before choosing a packet or a level. The diagonal coefficient
is computed with the translated vector in the second slot. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
open scoped Classical InnerProductSpace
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
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "n₀" => (fun k j => 2*H k j-1)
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

/-- For fixed finite data the pairing scalar is the squared norm of the lowest
tensor. The one-place coefficient identity needs no division by that norm. -/
theorem harmonic_tensor_arch_coeff (k : ℕ) (L : (V → X) → H₀) (a : ℂ)
    (pair : ∀ c d, ⟪L c,L d⟫_ℂ = a * ∏ j, ⟪c j,d j⟫_ℂ)
    (inter : ∀ c g, R (1,g) (L c) = L (fun j => A k j (g j) (c j)))
    (act : ∀ j, HarmonicMonomialAction (n₀ k j) (A k j))
    (hh : ∀ j, 2 ≤ H k j) (haar : ∀ j, η j = degreeHaar) (j : V) :
    harmonicArchCoefficient η (n₀ k) (L (fun _ => v₀)) j := by
  let c := fun _ : V => v₀
  have unit : ⟪v₀,v₀⟫_ℂ = 1 := by
    rw [orthonormal_iff_ite.mp harmonicMonomials.orthonormal,if_pos rfl]
  have scale : a = (‖L c‖:ℂ)^2 := by
    have p := pair c c
    have arch : (∏ l, ⟪c l,c l⟫_ℂ) = 1 := prod_eq_one fun _ _ => unit
    rw [arch,mul_one,inner_self_eq_norm_sq_to_K] at p
    simpa using p.symm
  refine ⟨harmonicMonomialFactor (η j) (haar j) (act j) (by have := hh j; dsimp; omega)
    (by have := hh j; exact ⟨H k j,by dsimp; omega⟩),fun g => ?_⟩
  change ⟪L c,R (1,Pi.mulSingle j g) (L c)⟫_ℂ =
    (‖L c‖:ℂ)^2 * ⟪v₀,A k j g v₀⟫_ℂ
  rw [inter,pair,scale,prod_eq_single_of_mem j (mem_univ _) ?_]
  · rw [Pi.mulSingle_eq_same]
  intro l _ hl
  rw [Pi.mulSingle_eq_of_ne hl]
  have h1 : A k l 1 (c l) = c l := by
    apply (A k l 1).injective
    rw [← (act l).rep,one_mul]
  rw [h1]
  exact unit

/-- Both the rotation law and holomorphy hold for the actual embedded base
tensor for every finite T, with no condition on the exponents outside T. -/
theorem harmonic_tensor_hol
    (component : ∀ i g (v : Z i), R g (e i v) = e i (π i g v))
    (hh : ∀ k j, 2 ≤ H k j) (haar : ∀ j, η j = degreeHaar)
    (act : ∀ k j, HarmonicMonomialAction (n₀ k j) (A k j))
    (k : ℕ) (i : ι)
    (t : (∀ w, X₀ i w) → (V → X) → Z i)
    (pair : ∀ (z y : ∀ w, X₀ i w) (c d : V → X), (∀ᶠ w in cofinite, z w = u₀ i w) →
          (∀ᶠ w in cofinite, y w = u₀ i w) →
          ⟪t z c,t y d⟫_ℂ = (∏ᶠ w, ⟪z w,y w⟫_ℂ) * ∏ j, ⟪c j,d j⟫_ℂ)
    (equiv : ∀ (z : ∀ w, X₀ i w) (c : V → X) (g : TraceGroup F), (∀ᶠ w in cofinite, z w = u₀ i w) →
          π i g (t z c) = t (fun w => d₀ i w (g.1 w) (z w)) (fun j => A k j (g.2 j) (c j)))
    (T : Finset P) :
    e i (t (fun w => if w ∈ T then (M₀ w).h (x w i) else u₀ i w) (fun _ => v₀)) ∈
      harmonicArchSpace η (n₀ k) := by
  let z := fun w => if w ∈ T then (M₀ w).h (x w i) else u₀ i w
  have hz : ∀ᶠ w in cofinite, z w = u₀ i w := by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with w hw
    exact if_neg hw
  let L := fun c => e i (t z c)
  have arch (c : V → X) (g : V → RealPGL) : R (1,g) (L c) = L (fun j => A k j (g j) (c j)) := by
    have one : (fun w => d₀ i w 1 (z w)) = z := by
      funext w
      apply ((M₀ w).D.ρ (x w i) 1).injective
      rw [← (M₀ w).D.rep,one_mul]
    unfold L
    rw [component,equiv z c (1,g) hz]
    change e i (t (fun w => d₀ i w 1 (z w)) (fun j => A k j (g j) (c j))) = _
    rw [one]
  have model (j) : harmonicDiskModel (η j) (n₀ k j) :=
    (harmonic_monomial_disk (act k j) (by have := hh k j; dsimp; omega)
      (by have := hh k j; exact ⟨H k j,by dsimp; omega⟩) (η j)).1.mpr (haar j)
  exact harmonic_arch_from_coeff η (n₀ k) model (L (fun _ => v₀))
    (harmonic_tensor_arch_coeff η H A k L (∏ᶠ w, ⟪z w,z w⟫_ℂ)
      (fun c d => ((e i).inner_map_map _ _).trans (pair z z c d hz hz))
      arch (act k) (hh k) haar)

end QuadraticTwists.Hilbert.Hecke
