import HilbertHarmonicTwistedNorm
import HilbertHarmonicOriginalEntire

/-! §29, lines 6879–6889. Choose the full lift on the cuspidal part.
Transport the ray to new image indices and compare independent lifts
where both members of the twist orbit occur in the original row. -/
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

theorem harmonic_lift_entire {Λ : Type}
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
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (ρ : ℕ → Finset ι) (tw : ι → ι)
    (row : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E (localExponent N) γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (ht : Function.Involutive tw)
    (cusp : Λ → Prop) (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (criterion : ∀ B u, u ∈ family B ↔ cusp u ∧
      (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ B)
    (entire : ∀ B u, u ∈ family B → Differentiable ℂ (full u))
    (lift : ℕ → ι → Λ) (other : ℕ → ι → ℂ → ℂ) (pol : ℕ → ι → P → ℂ → ℂ) :
    let c := localExponent N
    ∃ f : ℕ → ι → ℂ → ℂ, ∀ k,
    (∀ i ∈ ρ k, let u := lift k i
      (cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (full u)) ∧
      (¬ cusp u → Differentiable ℂ (other k i) ∧
        adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (other k i))) →
    ∀ i ∈ ρ k, ∀ (T : Finset P) (A : P → ℝ), E ⊆ T →
    (∀ w ∈ T, harmonicPairedParameter w (A w) (if w ∈ E then (c w : ℝ) else 0)
      (pol k i w) (pol k (tw i) w) (w ∈ E)) →
    (cusp (lift k i) → f k i = full (lift k i)) ∧
    (¬ cusp (lift k i) → f k i = other k i) ∧
    Differentiable ℂ (f k i) ∧ Differentiable ℂ (f k (tw i)) ∧
    adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (f k i) ∧
    adjointDetRay E (α₀ k (tw i)) (harmonicScalarExtension (pol k (tw i))) (f k (tw i)) ∧
    harmonicOriginalRay E (α₀ k i) (pol k i) (f k i) ∧
    harmonicOriginalRay E (α₀ k (tw i)) (pol k (tw i)) (f k (tw i)) ∧
    adjointDetModels E (fun w z => harmonicScalarExtension (pol k i) w (adjointPrimePower w z)) ∧
    adjointDetModels E (fun w z => harmonicScalarExtension (pol k (tw i)) w (adjointPrimePower w z)) ∧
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
  intro c
  have out (w : P) (hw : w ∉ E) : c w = 0 := by
    by_contra h
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp h))
  let F₀ := fun k i => if cusp (lift k i) then full (lift k i) else other k i
  let f := fun k i => F₀ k (if i ∈ ρ k then i else tw i)
  refine ⟨f,?_⟩
  intro k data i hi T A sub wd
  have src (j) (hj : j ∈ ρ k) :
      Differentiable ℂ (f k j) ∧
      adjointDetRay E (α₀ k j) (harmonicScalarExtension (pol k j)) (f k j) := by
    simp only [f,if_pos hj,F₀]
    by_cases hc : cusp (lift k j)
    · rw [if_pos hc]
      obtain ⟨cen,ray⟩ := (data j hj).1 hc
      exact ⟨entire _ _ ((criterion (cond (lift k j)) _).mpr ⟨hc,cen,le_rfl⟩),ray⟩
    rw [if_neg hc]
    exact (data j hj).2 hc
  obtain ⟨df,ray⟩ := src i hi
  have h₀ := harmonic_tracefree_ray E _ _ _ ray
  have tgt : Differentiable ℂ (f k (tw i)) ∧
      harmonicOriginalRay E (α₀ k (tw i)) (pol k (tw i)) (f k (tw i)) := by
    by_cases hj : tw i ∈ ρ k
    · exact ⟨(src _ hj).1,harmonic_tracefree_ray E _ _ _ (src _ hj).2⟩
    have eq : f k (tw i) = f k i := by simp only [f,if_neg hj,ht i,if_pos hi]
    rw [eq]
    have signed := harmonic_original_signed E η Y₀ x H D Q t r hr χ hs fc V inter
      c γ e d out ρ tw row classes k i hi
    obtain ⟨B,tr⟩ := (adjoint_signed_det_ray E _ _ _ _ signed ray).2
    apply And.intro df
    apply harmonic_tracefree_ray
    refine ⟨B,fun y hy => ?_⟩
    rw [tr y hy]
    have he : adjointDetProduct E (harmonicScalarExtension (pol k i)) y =
        adjointDetProduct E (harmonicScalarExtension (pol k (tw i))) y := by
      apply prod_congr rfl
      intro w hw
      unfold harmonicScalarExtension
      rw [(harmonic_paired_parameter w _ _ _ _ _ (wd w (sub hw))).2 hw]
    rw [he]
  have result := harmonic_original_entire E η Y₀ x H D Q t r hr χ hs fc V inter
    c γ e d out ρ tw row classes pol f k i hi T A sub wd df tgt.1 h₀ tgt.2
  have models := harmonic_original_lift_ray E _ _ _ result.2.2.2.1 h₀
  have image := harmonic_original_lift_ray E _ _ _ result.2.2.2.2.1 tgt.2
  refine ⟨?_,?_,df,tgt.1,models.2,image.2,h₀,tgt.2,models.1,image.1,result⟩
  · intro h
    simp only [f,if_pos hi,F₀,if_pos h]
  intro h
  simp only [f,if_pos hi,F₀,if_neg h]

end QuadraticTwists.Hilbert.Hecke
