import HilbertHarmonicJointEndpoints

/-! §29, 6722–6739. The completed Rankin factorization on original
indices determines the tensor germ on the twisted image, including
the noncuspidal branch. The Rankin function itself is unchanged. -/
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
local notation "Z" => harmonicCompletedGerm F
local notation "Y" => AdeleRing (𝓞 F) F

theorem harmonic_rankin_factorization {Λ : Type}
    (hh₀ : ∀ k j, 2 ≤ H k j)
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
    (rankin : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      (∃ mr : MeromorphicAt (R k (tw i)) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k (tw i) z = adjointCompleteZeta F z *
          (adjointGammaFactor (fun v => 2*H k v) z *
            (if cusp (lifts k i) then full (lifts k i) else other k i) z))) :
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (n₀ k) (α₀ k i) (pol k i) z)) ∧
    ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      let g := if cusp (lifts k i) then full (lifts k i) else other k i
      harmonicRankinQuotient (R k (tw i)) Z 1 =
        g 1 * adjointGammaFactor (fun v => 2*H k v) 1 ∧ g 1 ≠ 0 := by
  obtain ⟨mz,pole,zeta⟩ := harmonic_completed_germ F
  have unit (k i) (w : P) (_ : w ∉ E) : ‖(α₀ k i w : ℂ)‖ = 1 :=
    harmonic_class_alpha_norm w (L w) (D w) (x w i)
  obtain ⟨f,choice⟩ := harmonic_lift_entire E η Y₀ x H D Q t r hr χ hs fc V inter
    N hN support γ e d ρ tw original classes ht cusp central cond family full criterion
    entire lifts other pol
  let g := fun k i => if cusp (lifts k i) then full (lifts k i) else other k i
  have joint : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      ((∃ mr : MeromorphicAt (R k (tw i)) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k (tw i) z = harmonicTensorRankin E (n₀ k) (α₀ k (tw i)) (pol k (tw i)) z)) ∧
      harmonicRankinQuotient (R k (tw i)) Z 1 =
        g k i 1 * adjointGammaFactor (fun v => 2*H k v) 1 ∧ g k i 1 ≠ 0 := by
    filter_upwards [rankin,parameters,regular,satake,bad] with k hk hp hc hs₁ hb
    have src := choice k (by
      intro j hj
      refine ⟨fun h => ⟨hc j hj h,?_⟩,fun h => ?_⟩
      · exact harmonic_satake_det_ray E _ _ _ _ (unit k j) (hs₁ j hj h) (hb j hj h)
          (euler _ h)
      obtain ⟨df,β',hray,good,except⟩ := (hp j hj).2.2 h
      exact ⟨df,harmonic_satake_det_ray E _ β' _ _ (unit k j) good except hray⟩)
    intro i hi
    obtain ⟨sub,wd,_⟩ := hp i hi
    obtain ⟨yes,no,_,dg,_,_,_,tr,_,_,_,_,_,_,img,_,_,_,same,_⟩ :=
      src i hi (places k i) (cost k i) sub wd
    have matchF : f k (tw i) = g k i := by
      rw [← same]
      unfold g
      split
      · exact yes ‹_›
      exact no ‹_›
    have wt : (fun v => n₀ k v + 1) = (fun v => 2*H k v) := by
      funext v
      have := hh₀ k v
      dsimp
      omega
    obtain ⟨⟨mr,pr⟩,fact⟩ := hk i hi
    have tensor : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k (tw i) z = harmonicTensorRankin E (n₀ k) (α₀ k (tw i)) (pol k (tw i)) z := by
      filter_upwards [fact,self_mem_nhdsWithin] with z hz hz'
      rw [hz,harmonic_tensor_factor E (n₀ k) _ (unit k (tw i)) _ img _ dg tr z hz',
        wt,matchF]
      simp only [adjointCompleteZeta,g]
      ring
    refine ⟨⟨⟨mr,pr⟩,tensor⟩,?_⟩
    have q := harmonic_original_quotient E (n₀ k) _ (unit k (tw i)) _ img _ dg tr
      Z (R k (tw i)) mz pole mr pr zeta tensor
    rw [wt,matchF] at q
    exact q
  refine ⟨?_,joint.mono fun k hk i hi => (hk i hi).2⟩
  filter_upwards [joint] with k hk
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact (hk i hi).1

end QuadraticTwists.Hilbert.Hecke
