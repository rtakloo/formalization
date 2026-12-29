import HilbertHarmonicTotallyRealFamily
import HilbertHarmonicGeneralRoot
import HilbertHarmonicRayFibers

/-! §29, lines 6897–6919. Uniform exceptional constants for the original
rows, using the actual class transport from the totally real family. -/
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

theorem harmonic_original_signed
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
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i)) :
    ∀ k, ∀ i ∈ ρ k, ∀ w ∉ E, ‖(α₀ k i w : ℂ)‖ = 1 ∧
      (α₀ k (tw i) w = α₀ k i w ∨ α₀ k (tw i) w = -(α₀ k i w) ∨
       α₀ k (tw i) w = (α₀ k i w)⁻¹ ∨ α₀ k (tw i) w = -(α₀ k i w)⁻¹) := by
  obtain ⟨_,ψ,_,_,_,_,_,sq,unit,localval⟩ :=
    harmonic_determinant_character χ hs E r hr fc
  intro k i hi w hw
  obtain ⟨had,lev,_⟩ := (row k i).mp hi
  have act (a) (m : InvertibleAt w) (z) :
      (L w).D.ρ (t w a) ((L w).H.e (projAt w m)) (V w a z) =
        ψ w m.val.det • V w a ((L w).D.ρ a ((L w).H.e (projAt w m)) z) := by
    obtain ⟨y,hy,ey,ho⟩ := adjoint_local_idele w (Units.mk0 _ m.property)
    have hpos : ∀ j, 0 < (mellinRealUnit j y).val := by simp [hy]
    have he : (mellinFiniteUnit w y).val = m.val.det := by rw [ey]; rfl
    have h := localval w y hpos ho
    rw [he] at h
    rw [h]
    exact inter w a m y hpos he ho z
  dsimp only
  rw [classes k i had w]
  exact (harmonic_general_signed w (L w) (D w) (mixed_trace_exact w) (x w i) _
    (ψ w) (sq w) (unit w hw) (V w _) (act _) ((lev w).trans (hl w hw))).2

section
/-- Arithmetic classification data for one row. The ray list and
inducing moduli do not depend on the row. -/
def harmonicRayRow {Λ : Type}
    (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    (m : ∀ e, FinitePlace (K₀ e) → ℕ)

    (X : Finset Xχ) (s D : Finset ι) (lift : ι → Λ) : Prop :=
    D ⊆ s ∧
    ∃ (ω : ι → Xχ) (twisted : Xχ → ι → ι → Prop) (agree : ι → ι → P → Prop),
    (∀ i ∈ s, ∀ j ∈ s, ω i = ω j) ∧
    (∀ i ∈ s \ D, ∀ j ∈ s \ D, lift i = lift j → ∀ᶠ w in cofinite, agree i j w) ∧
    (∀ i ∈ s \ D, ∀ j ∈ s \ D, (∀ᶠ w in cofinite, agree i j w) → ∃ χ, twisted χ i j) ∧
    (∀ χ i, ∀ j ∈ s, ∀ k ∈ s, twisted χ i j → twisted χ i k → j = k) ∧
    (∀ χ i j, i ∈ s → j ∈ s → twisted χ i j →
      (∀ x, ω j x = χ (x^2) * ω i x) ∧
      (∃ (U : Finset P) (n : P → ℕ), (∀ w ∉ U, n w = 0) ∧
        ∀ y : I₀, adjointRayIdele n y → χ (y : mellinClass F) = 1) ∧
      ∀ w ∉ E, ∀ y : I₀, (∀ v, 0 < (mellinRealUnit v y).val) →
        ‖(mellinFiniteUnit w y).val‖ = 1 →
        (∀ u, u ≠ w → mellinFiniteUnit u y = 1) → χ (y : mellinClass F) = 1) ∧
    ∃ ext : ι → Xχ, (∀ i ∈ D, ext i ≠ 1 ∧ twisted (ext i) i i) ∧
    ∃ sign : ι → InfinitePlace F → Bool,
    (∀ e ∈ X.erase 1, let s := D.filter fun i => ext i = e
      ∃ (χ : ι → mellinClass (K₀ e) →* ℂˣ)
        (arch : (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ e) → ℂˣ)
        (ν : ι → ∀ w : FinitePlace (K₀ e), (fieldAt w)ˣ →* ℂˣ),
        Set.InjOn χ ↑s ∧
        (∀ i ∈ s, ∀ y : (AdeleRing (𝓞 (K₀ e)) (K₀ e))ˣ,
          χ i (y : mellinClass (K₀ e)) = arch (sign i) y.val.1 *
            ∏ᶠ w, ν i w (mellinFiniteUnit w y)) ∧
        ∀ i ∈ s, ∀ w (u : (fieldAt w)ˣ), ‖u.val‖ = 1 →
          ‖u.val - 1‖ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹ ^ m e w → ν i w u = 1)

theorem harmonic_eventual_lift
    (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    (T : ∀ e, Finset (FinitePlace (K₀ e)))
    (m : ∀ e, FinitePlace (K₀ e) → ℕ)

    (support : ∀ e, ∀ w ∉ T e, m e w = 0)
    (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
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
    (inv : Function.Involutive tw)
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i)) :
    ∃ (X : Finset Xχ) (B : ℕ), 1 ∈ X ∧
    ∀ (Λ : Type) (G : ℝ) (M : ℕ) (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ),
    (∀ᶠ k in atTop, ∃ (bad : Finset ι) (lift : ι → Λ) (R : ι → P → ℂ → ℂ),
      harmonicRayRow E K₀ m X (ρ k) bad lift ∧
      (∀ i ∈ ρ k \ bad, lift i ∈ family ((K k)^(2+1:ℝ))) ∧
      (∀ i ∈ ρ k \ bad, let f := full (lift i)
        adjointDetModels E (fun w s => R i w (adjointPrimePower w s)) ∧
        adjointDetRay E (α₀ k i) (R i) f ∧
        (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
        (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ (K k)^G) ∧
        (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ (K k)^G * (2+|z.im|)^M))) →
      ∀ᶠ k in atTop, adjointImageLift (Χ:=Xχ) E G M B X.card 0 family full (K k) (ρ k) tw (α₀ k) := by
  obtain ⟨X,B,one,fibers⟩ := harmonic_ray_fibers E K₀ T m support
  have signed := harmonic_original_signed E η Y₀ x H D Q t r hr χ hs fc V inter c γ e d hl ρ tw row classes
  refine ⟨X,B,one,?_⟩
  intro Λ G M family full data
  filter_upwards [data,hK.eventually (eventually_ge_atTop 1)] with k hk h1
  obtain ⟨bad,lift,R,arith,member,model⟩ := hk
  obtain ⟨sub,ω,twisted,agree,same,equal,ram,uniq,law,ext,self,sign,induce⟩ := arith
  obtain ⟨_,_,_,_,_,_,build⟩ :=
    fibers ι Λ (ρ k) bad sub lift ω twisted agree same equal ram uniq law ext self sign induce
  exact (build (K k) h1).2 tw inv G M family full (α₀ k) (α₀ k) R member
    (fun i hi => signed k i (mem_sdiff.mp hi).1) model

end
end QuadraticTwists.Hilbert.Hecke
