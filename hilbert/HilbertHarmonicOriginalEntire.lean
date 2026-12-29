import HilbertHarmonicOriginalAdjoint
import HilbertHarmonicEntireTwist

/-! §29, lines 6879–6889. Original indices and their images have
independently specified trace-free Euler products. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
open Asymptotics
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F
variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "Y" => AdeleRing (𝓞 F) F
local notation "Xχ" => (mellinClass F →* ℂˣ)
local notation "I₀" => (AdeleRing (𝓞 F) F)ˣ
local notation "K" => (fun n => ∏ j, 2*(H n j:ℝ))

theorem harmonic_original_entire
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (c : P → ℕ) (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (hl : ∀ w ∉ E, c w = 0)
    (ρ : ℕ → Finset ι) (tw : ι → ι)
    (row : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (pol : ℕ → ι → P → ℂ → ℂ) (f : ℕ → ι → ℂ → ℂ) :
    ∀ k, ∀ i ∈ ρ k, ∀ (T : Finset P) (A : P → ℝ), E ⊆ T →
    (∀ w ∈ T, harmonicPairedParameter w (A w) (if w ∈ E then (c w : ℝ) else 0)
      (pol k i w) (pol k (tw i) w) (w ∈ E)) →
    Differentiable ℂ (f k i) → Differentiable ℂ (f k (tw i)) →
    harmonicOriginalRay E (α₀ k i) (pol k i) (f k i) →
    harmonicOriginalRay E (α₀ k (tw i)) (pol k (tw i)) (f k (tw i)) →
    (∀ w ∈ T, harmonicSharedParameter w (A w) (if w ∈ E then (c w : ℝ) else 0)
      (pol k i w) (w ∈ E)) ∧
    (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then (c w : ℝ) else 0)) ∧
    adjointFiniteCost T A ≤ adjointFiniteCost E (fun w => 4 * (c w : ℝ)) ∧
    harmonicAdjointPolynomials E (pol k i) ∧ harmonicAdjointPolynomials E (pol k (tw i)) ∧
    (∀ w ∈ E, pol k i w = pol k (tw i) w) ∧
    (∀ w z, (if w ∈ E then (pol k i w (adjointPrimePower w z))⁻¹
        else adjointEulerFactor w (α₀ k i w) z) =
      (if w ∈ E then (pol k (tw i) w (adjointPrimePower w z))⁻¹
        else adjointEulerFactor w (α₀ k (tw i) w) z)) ∧
    harmonicFullLocal E α₀ k i (pol k i) = harmonicFullLocal E α₀ k (tw i) (pol k (tw i)) ∧
    f k i = f k (tw i) ∧ f k i 1 = f k (tw i) 1 := by
  intro k i hi T A sub wd df dg ray imageRay
  have signed := harmonic_original_signed E η Y₀ x H D Q t r hr χ hs fc V inter
    c γ e d hl ρ tw row classes k i hi
  have pair (w) (hw : w ∈ T) := harmonic_paired_parameter w _ _ _ _ _ (wd w hw)
  have orig := (harmonic_shared_adjoint E T sub A (fun w => (c w : ℝ)) (pol k i)
    (fun w hw => (pair w hw).1)).1
  have img : harmonicAdjointPolynomials E (pol k (tw i)) := by
    intro w hw
    have h := orig w hw
    rw [(pair w (sub hw)).2 hw] at h
    exact h
  have r₀ := (harmonic_original_lift_ray E _ _ _ orig ray).2
  have r₁ := (harmonic_original_lift_ray E _ _ _ img imageRay).2
  obtain ⟨_,_,loc,cost,eq,same⟩ := harmonic_entire_twist E T sub A (fun w => (c w : ℝ))
    (pol k i) (pol k (tw i)) wd _ _ _ _ signed df dg r₀ r₁
  have good (w) (hw : w ∉ E) (z : ℂ) :
      adjointEulerFactor w (α₀ k i w) z = adjointEulerFactor w (α₀ k (tw i) w) z := by
    obtain ⟨ha,sign⟩ := signed w hw
    obtain ⟨hb,tr⟩ := adjoint_signed_root_match ha sign
    exact adjoint_ray_factor_eq w z _ _ ha hb tr
  refine ⟨fun w hw => (pair w hw).1,loc,cost,orig,img,eq,?_,?_,same,congrFun same 1⟩
  · intro w z
    by_cases hw : w ∈ E
    · rw [if_pos hw,if_pos hw,eq w hw]
    rw [if_neg hw,if_neg hw,good w hw z]
  funext w
  by_cases hw : w ∈ E
  · simp only [harmonicFullLocal,if_pos hw,harmonicDenAtOne,eq w hw]
  simp only [harmonicFullLocal,if_neg hw,good w hw 1]

end QuadraticTwists.Hilbert.Hecke
