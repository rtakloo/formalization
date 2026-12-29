import HilbertHarmonicMonomialDisk
import HilbertHarmonicRestrictedTensor
import HilbertHarmonicUnitarySpectrum
import HilbertHarmonicArchAdmission

/-! §24, 5474–5487. One restricted tensor in each admitted summand,
realized in the ambient space by the corresponding unitary coordinate.
All enlarged packets use this same tensor and the same real actions. -/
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
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
local notation "X" => ℓ²(Bool × ℕ, ℂ)
local notation "v₀" => harmonicMonomials (false,0)
attribute [local instance] adelicMeas adelicBorel
def harmonicAmbientSmooth (A : RealPGL → X ≃ₗᵢ[ℂ] X) : Prop :=
        ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : UniformSpace Z)
          (_ : IsUniformAddGroup Z) (_ : ContinuousSMul ℂ Z) (_ : BaireSpace Z)
          (_ : FirstCountableTopology Z) (σ : RealPGL →* Module.End ℂ Z) (e : Z) (T₀ : Z →ₗ[ℂ] X),
          Continuous T₀ ∧ T₀ e = v₀ ∧ (∀ g z, T₀ (σ g z) = A g (T₀ z)) ∧
          (∀ z, ContDiff ℝ ∞ (fun θ => T₀ (σ (realClass (klRotation θ)) z))) ∧
          ∀ d f : Z →L[ℂ] ℂ,
            (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
            (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
            ∀ z w, d z * f w = d w * f z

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

def harmonicAmbientInput : Prop :=
  ∀ k i, adm k i →
  ∃ t : (∀ w, X₀ i w) → (V → X) → Z i,
    (∀ (z y : ∀ w, X₀ i w) (c d : V → X), (∀ᶠ w in cofinite, z w = u₀ i w) →
      (∀ᶠ w in cofinite, y w = u₀ i w) →
      ⟪t z c,t y d⟫_ℂ = (∏ᶠ w, ⟪z w,y w⟫_ℂ) * ∏ j, ⟪c j,d j⟫_ℂ) ∧
    (∀ (z : ∀ w, X₀ i w) (c : V → X) (g : TraceGroup F), (∀ᶠ w in cofinite, z w = u₀ i w) →
      π i g (t z c) = t (fun w => d₀ i w (g.1 w) (z w)) (fun j => A k j (g.2 j) (c j))) ∧
    ∀ T : Finset P, E ⊆ T → (∀ w ∉ T, ((D₀ w).label (x w i)).1 = 0) →
      ∃ φ : TraceQuotient F → ℂ, Continuous φ ∧
        ⇑(e i (t (fun w => if w ∈ T then (M₀ w).h (x w i) else u₀ i w) (fun _ => v₀))) =ᵐ[Ω] φ ∧
        ∃ b : ℝ, ∀ y, ‖φ y‖ ≤ b

theorem harmonic_ambient_disk (ξ : Measure (AdeleRing (𝓞 F) F)) (S : Set (AdeleRing (𝓞 F) F))
    (U : lp Z 2 ≃ₗᵢ[ℂ] (harmonicCuspSpace m η ξ S))
    (action : ∀ i g (v : Z i), R g (U (lp.single 2 i v)) = U (lp.single 2 i (π i g v)))
    (coord : ∀ i (v : Z i), (U (lp.single 2 i v) : H₀) = e i v)
    (ranges : ∀ i, (Q i : Set H₀) = Set.range (fun v : Z i => (U (lp.single 2 i v) : H₀)))
    (hh : ∀ k j, 2 ≤ H k j) (hη : ∀ j, η j = degreeHaar)
    (act : ∀ k j, HarmonicMonomialAction (n₀ k j) (A k j))
    (smooth : ∀ k j, harmonicAmbientSmooth (A k j))
    (ht : harmonicAmbientInput E η Y x H D₀ Q Z π e A) :
    (∀ T : Finset P, E ⊆ T → ∀ k i, adm k i →
      (∀ w ∉ T, ((D₀ w).label (x w i)).1 = 0) → harmonicProductDisk T η Y x H D₀ Q k i) ∧
    (∀ k j, harmonicDiskModel (η j) (n₀ k j)) ∧
    ∀ k i, adm k i → ∀ w : P, ((D₀ w).label (x w i)).1 = 0 →
    let q := (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
    let a := (harmonicClassAlpha w (M₀ w) (D₀ w) (x w i):ℂ)
    sphericalHaar w (projAt w '' {g | levelRep w 0 g}) = 1 ∧
    ‖u₀ i w‖ = 1 ∧ (∀ g ∈ unitAt w, d₀ i w g (u₀ i w) = u₀ i w) ∧
    ∀ r : ℕ, (↑(q ^ (-(r:ℝ)/2)) : ℂ) •
      (∫ y in sphericalSet w r, d₀ i w (pglAtHomeo w y) (u₀ i w) ∂sphericalHaar w) =
      satakeSum a a⁻¹ r • u₀ i w := by
  refine ⟨?_,?_,fun _ i _ w hs => harmonic_restricted_spherical Y x D₀ i w hs⟩
  · intro T inc k i ok hs
    obtain ⟨t,pair,equiv,low⟩ := ht k i ok
    let arch := fun j => harmonicMonomialFactor (η j) (hη j) (act k j)
      (by have := hh k j; dsimp; omega)
      (by have := hh k j; exact ⟨H k j,by dsimp; omega⟩)
    let K := ∏ j, 2 * (H k j:ℝ)
    let t' := fun z c => e i (t z c)
    have mem : ∀ (z : ∀ w, X₀ i w) (c : V → X), (∀ᶠ w in cofinite, z w = u₀ i w) → t' z c ∈ Q i := by
      intro z c _
      change t' z c ∈ (Q i : Set H₀)
      rw [ranges]
      exact ⟨t z c,coord i _⟩
    have intertwine (g : TraceGroup F) (v : Z i) : R g (e i v) = e i (π i g v) := by
      rw [← coord,action,coord]
    obtain ⟨base,bmem,small,fixed⟩ :=
      harmonic_restricted_tensor T η Y x D₀ Q K (n₀ k) i arch hs t' mem
        (fun z y c d hz hy => ((e i).inner_map_map _ _).trans (pair z y c d hz hy))
        (fun z c g hz => (intertwine g _).trans (congrArg (e i) (equiv z c g hz)))
    refine (harmonic_monomial_product T η Y x H D₀ Q k i (hh k) hη (A k) (act k)).2
      base bmem small ?_ (smooth k)
    have eq : (fun w => if _h : w ∈ T then (M₀ w).h (x w i) else u₀ i w) =
        (fun w => if w ∈ T then (M₀ w).h (x w i) else u₀ i w) := by
      funext w
      by_cases h : w ∈ T <;> simp [h]
    rw [fixed,eq]
    exact low T inc hs
  · intro k j
    exact (harmonic_monomial_disk (act k j) (by have := hh k j; dsimp; omega)
      (by have := hh k j; exact ⟨H k j,by dsimp; omega⟩) (η j)).1.mpr (hη j)

end QuadraticTwists.Hilbert.Hecke
