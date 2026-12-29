import HilbertHarmonicAmbientDisk
import HilbertKLFixed

/-! §24, v1 lines 5503–5513. An explicit ideal level for the ambient tensor
with shell vectors on T and the prescribed spherical references elsewhere. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_haar trace_product_right
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "X" => ℓ²(Bool × ℕ, ℂ)
variable (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type} (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "R" => traceRight (finitePGLHaar F) η
set_option quotPrecheck false
local notation "X₀" => (fun i w => (M₀ w).D.X (x w i))
local notation "d₀" => (fun i w => (M₀ w).D.ρ (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y w) (D₀ w) (x w i))

omit [IsTotallyReal F] [Countable F] in
/-- Any exponents on T dominating both two and the local conductors suffice. -/
theorem harmonic_shell_level_tuple (T : Finset P) (i : ι)
    (hs : ∀ w ∉ T, ((D₀ w).label (x w i)).1 = 0)
    (r : ↥T → ℕ) (large : ∀ w, 2 ≤ r w)
    (above : ∀ w : ↥T, ((D₀ w.val).label (x w.val i)).1 ≤ r w) :
    let z := fun w => if w ∈ T then (M₀ w).h (x w i) else u₀ i w
    ∀ a ∈ KLLevelSet (wwLevelIdeal T r), ∀ w, d₀ i w (a w) (z w) = z w := by
  intro z a ha w
  have hw := ha w
  rw [wwLevelIdeal_exponent] at hw
  by_cases h : w ∈ T
  · rw [dif_pos h] at hw
    let j : ↥T := ⟨w,h⟩
    have fix := family_shell_fixed w (M₀ w).D (M₀ w).ψ (M₀ w).P (M₀ w).h (M₀ w).H
      (D₀ w).label (D₀ w).x (D₀ w).family (r j) (large j) (x w i) (above j)
    have hit := (kOne_fixed_iff w (M₀ w) (D₀ w).family (r j) (x w i) _).mp fix (a w) hw
    rw [harmonic_kirillov_original] at hit
    simpa only [z,if_pos h] using hit
  rw [dif_neg h,kOneImage_zero] at hw
  simp only [z,if_neg h]
  exact (harmonic_restricted_spherical Y x D₀ i w (hs w h)).2.2.1 (a w) hw

variable (Z : ι → Type) [∀ i, NormedAddCommGroup (Z i)]
  [∀ i, InnerProductSpace ℂ (Z i)]
  (π : ∀ i, TraceGroup F → Z i ≃ₗᵢ[ℂ] Z i)
  (e : ∀ i, Z i →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η))
  (A : ℕ → InfinitePlace F → RealPGL → ℓ²(Bool × ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool × ℕ, ℂ))

/-- The same finite level works for every real tuple, in particular the lowest monomials. -/
theorem harmonic_ambient_level (k : ℕ) (i : ι)
    (inter : ∀ g (v : Z i), R g (e i v) = e i (π i g v))
    (act : ∀ j, HarmonicMonomialAction (2*H k j-1) (A k j))
    (t : (∀ w, X₀ i w) → (V → X) → Z i)
    (equiv : ∀ (z : ∀ w, X₀ i w) (c : V → X) (g : TraceGroup F),
      (∀ᶠ w in cofinite, z w = u₀ i w) →
      π i g (t z c) = t (fun w => d₀ i w (g.1 w) (z w)) (fun j => A k j (g.2 j) (c j)))
    (T : Finset P) (hs : ∀ w ∉ T, ((D₀ w).label (x w i)).1 = 0) :
    let r := fun w : ↥T => max 2 ((D₀ w.val).label (x w.val i)).1
    let z := fun w => if w ∈ T then (M₀ w).h (x w i) else u₀ i w
    wwLevelIdeal T r ≠ 0 ∧ ∀ a ∈ KLLevelSet (wwLevelIdeal T r), ∀ c : V → X,
      R (a,1) (e i (t z c)) = e i (t z c) := by
  intro r z
  refine ⟨wwLevelIdeal_ne T r,?_⟩
  intro a ha c
  have hz : ∀ᶠ w in cofinite, z w = u₀ i w := by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with w hw
    exact if_neg hw
  have finite : (fun w => d₀ i w (a w) (z w)) = z :=
    funext (harmonic_shell_level_tuple Y x D₀ T i hs r
      (fun _ => le_max_left _ _) (fun _ => le_max_right _ _) a ha)
  have real : (fun j => A k j 1 (c j)) = c := by
    funext j
    apply (A k j 1).injective
    rw [← (act j).rep,one_mul]
  rw [inter,equiv z c (a,1) hz]
  change e i (t (fun w => d₀ i w (a w) (z w)) (fun j => A k j 1 (c j))) = _
  rw [finite,real]

end QuadraticTwists.Hilbert.Hecke
