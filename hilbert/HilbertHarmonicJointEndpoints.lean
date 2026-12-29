import HilbertHarmonicSingleFamily
import HilbertHarmonicRationalEndpoints

/-! §29, 6722–6739. Transport both kinds of adjoint lifts to the twist
image, then derive both deletion formulas with different-scaled measures. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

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
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
local notation "Z" => harmonicCompletedGerm F
variable (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (νbase : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (νbase w).IsHaarMeasure]
local notation "ν" => (fun w : P => harmonicShellReference w (νbase w))
local notation "μ" => (fun w : P => differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w • ν w)
local notation "m₁" => (fun _ : InfinitePlace F => mixedRealUnitsMeasure)
local notation "Y" => AdeleRing (𝓞 F) F

theorem harmonic_joint_endpoints {Λ : Type}
    (v : InfinitePlace F) (hh₀ : ∀ k j, 2 ≤ H k j) (G : ι → ℂ → ℂ)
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
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E (localExponent N) γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (ht : Function.Involutive tw)
    (cusp : Λ → Prop) (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (criterion : ∀ B u, u ∈ family B ↔ cusp u ∧
      (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ B)
    (entire : ∀ B u, u ∈ family B → Differentiable ℂ (full u))
    (pol : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
    (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ)
    (lifts : ℕ → ι → Λ)
    (β : Λ → P × Fin 3 → ℂ)
    (satake : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∉ E,
      (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (α₀ j i w))).charpoly)
    (bad : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse)
    (euler : ∀ u, cusp u → adjointFullRay (β u) (full u))
    (parameters : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (localExponent N w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse))
    (regular : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) →
      ∀ y : ℝ, 0 < y → central (lifts j i) y = 1)
    (R : ℕ → ι → ℂ → ℂ)
    (rankin : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (n₀ k) (α₀ k i) (pol k i) z))
    (normLaw : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicSingleMV E η ξ s H α₀ η₁ Q k i (pol k i) (R k i) ν) :
    let T := fun k i => harmonicScalarExtension (pol k i)
    let B := fun k i z => Z z * harmonicRankinQuotient (R k i) Z z
    let inc := fun U i => harmonicIncomplete U (a₁ i) (a₂ i) (G i)
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicIndexedEuler E H α₀ k i (T k i) (B k i) 0) ∧
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicImageMV E η ξ s L H α₀ x η₁ (fun _ => Q) m₁ μ k i (T k i) (B k i) 0 E (inc E i)) ∧
    (∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicImageMV E η ξ s L H α₀ x η₁ (fun _ => Q) m₁ μ k i (T k i) (B k i) 0
        (adjointCutoff E cut) (inc (adjointCutoff E cut) i)) := by
  intro T B inc
  obtain ⟨mz,pole,zeta⟩ := harmonic_completed_germ F
  have unit (k i) (w : P) (_ : w ∉ E) : ‖(α₀ k i w : ℂ)‖ = 1 :=
    harmonic_class_alpha_norm w (L w) (D w) (x w i)
  letI := mixed_real_units_haar
  have hm : ∀ j, m₁ j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) :=
    fun _ => mixed_real_unit_window_mass
  haveI : ∀ w, (ν w).IsHaarMeasure := fun w => (harmonic_shell_reference w (νbase w)).1
  have mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1 :=
    fun w => (harmonic_shell_reference w (νbase w)).2
  let δ := localExponent (differentIdeal ℤ (𝓞 F))
  haveI : ∀ w, (μ w).IsHaarMeasure := fun w =>
    Measure.IsHaarMeasure.smul (ν w) (different_range δ w).1
      (lt_of_le_of_lt (different_range δ w).2 ENNReal.one_lt_top).ne
  have hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale δ w := by
    intro w
    simp only [Measure.smul_apply,mass,smul_eq_mul,mul_one,δ]
  obtain ⟨f,choice⟩ := harmonic_lift_entire E η Y₀ x H D Q t r hr χ hs fc V inter
    N hN support γ e d ρ tw original classes ht cusp central cond family full criterion
    entire lifts other pol
  have rows : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicAdjointPolynomials E (pol k i) ∧
      Differentiable ℂ (f k i) ∧
      (∃ B : ℝ, ∀ t : ℝ, B < t → f k i t =
        (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α₀ k i w.val) t) *
        (∏ w ∈ E, pol k i w (adjointPrimePower w t))⁻¹) ∧
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (n₀ k) (α₀ k i) (pol k i) z) := by
    filter_upwards [rankin,parameters,regular,satake,bad] with k hk hp hc hs₁ hb
    have src := choice k (by
      intro j hj
      refine ⟨fun h => ⟨hc j hj h,?_⟩,fun h => ?_⟩
      · exact harmonic_satake_det_ray E _ _ _ _ (unit k j) (hs₁ j hj h) (hb j hj h)
          (euler _ h)
      obtain ⟨df,β',hray,good,except⟩ := (hp j hj).2.2 h
      exact ⟨df,harmonic_satake_det_ray E _ β' _ _ (unit k j) good except hray⟩)
    intro i hi
    have rank := hk i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨sub,wd,_⟩ := hp j hj
    obtain ⟨_,_,_,dg,_,_,_,tr,_,_,_,_,_,_,img,_⟩ :=
      src j hj (places k j) (cost k j) sub wd
    exact ⟨img,dg,tr,rank⟩
  have law : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicGlobalMV η ξ s H α₀ η₁ (fun _ => Q) m₁ μ k i
        (harmonicFullLocal E α₀ k i (pol k i)) (harmonicRankinQuotient (R k i) Z 1) := by
    filter_upwards [rows,normLaw] with k hk hn
    intro i hi
    obtain ⟨bad,hf,ray,⟨mr,pr⟩,tensor⟩ := hk i hi
    obtain ⟨_,_,_,_,ref⟩ := harmonic_reference_norm E η Y₀ x H D Q ξ s η₁ k i
      (pol k i) (R k i) νbase
    have raw := harmonic_finite_unit E η ξ s H α₀ η₁ Q k i (pol k i) Z (R k i) ν
      mass (unit k i) (ref.mp (hn i hi))
    have residue := harmonic_unit_residue E η ξ s H α₀ η₁ Q m₁ μ k i (pol k i) Z (R k i) ν
      mass hμ hm mz pole zeta raw
    have hh := hh₀ k
    have expLaw := harmonic_image_norm E η ξ s H α₀ η₁ Q m₁ μ k i (pol k i) (f k i) Z (R k i)
      hh mz pole zeta mr pr tensor (unit k i) bad hf ray residue
    rw [(harmonic_original_quotient E (n₀ k) (α₀ k i) (unit k i) (pol k i) bad (f k i) hf
      ray Z (R k i) mz pole mr pr zeta tensor).1]
    exact harmonic_explicit_mv E η ξ s H α₀ η₁ Q m₁ μ k i (pol k i) (f k i) Z hh mz pole zeta expLaw
  have result := harmonic_global_endpoints E η ξ s L H α₀ x tw ρ η₁ (fun _ => Q) m₁ μ
    v hm hμ Z mz pole zeta pol f R (fun _ _ => 0) (fun U _ => inc U) (by
      filter_upwards [rows] with k hk
      intro i hi
      obtain ⟨bad,hf,ray,mer,tensor⟩ := hk i hi
      refine ⟨unit k i,bad,hf,ray,mer,?_⟩
      filter_upwards [tensor,zeta,self_mem_nhdsWithin] with z hz ez hz'
      rw [hz,ez]
      exact harmonic_tensor_factor E (n₀ k) (α₀ k i) (unit k i) (pol k i) bad
        (f k i) hf ray z hz') law
  simpa only [zero_mul,Complex.exp_zero,one_mul] using result.2.2

end QuadraticTwists.Hilbert.Hecke
