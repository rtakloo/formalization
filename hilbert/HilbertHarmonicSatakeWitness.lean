import HilbertHarmonicLiftClassification
import HilbertAdjointRayUnique

/-! §29, lines 6845–6878 and 6889–6895. The local adjoint value at
one detects the squared spherical trace. Equal lifts are compared
place by place, without using uniqueness of global Dirichlet series. -/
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

local notation "k₀" => (fun k j => 2 * H k j)


omit [IsTotallyReal F] [Countable F] in
theorem harmonic_satake_factor_iff (w : P)
    {τ : fieldAt w → ℂ} {d : ℕ} (M : TracePlace w τ d) (A : MixedFamily w M)
    (i h : M.D.Ω) (hi : (A.label i).1 = 0) (hh : (A.label h).1 = 0) :
    adjointEulerFactor w (harmonicClassAlpha w M A i) 1 =
      adjointEulerFactor w (harmonicClassAlpha w M A h) 1 ↔
    (harmonicEigen w M A i)^2 = (harmonicEigen w M A h)^2 := by
  let t := adjointPrimePower w 1
  have q := NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have ht : t ≠ 0 := by
    rw [show t = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ by
      simp [t,adjointPrimePower,Complex.cpow_neg_one]]
    exact inv_ne_zero (by exact_mod_cast (zero_lt_one.trans q).ne')
  have hn : 1 - t ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [show t = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ by
      simp [t,adjointPrimePower,Complex.cpow_neg_one]]
    intro h
    have e := congrArg (fun z : ℂ => z⁻¹) h
    simp only [inv_one,inv_inv] at e
    exact q.ne (by exact_mod_cast e)
  have form (j) (hj : (A.label j).1 = 0) :
      adjointEulerFactor w (harmonicClassAlpha w M A j) 1 =
        ((1-t)*((1+t)^2-((harmonicEigen w M A j)^2:ℝ)*t))⁻¹ := by
    let a := harmonicClassAlpha w M A j
    have ha := harmonic_class_coordinate w M A j (harmonic_class_roots w M A j) hj
    have he : harmonicEigen w M A j = 2 * (a:ℂ).re :=
      Complex.ofReal_injective (ha.2.2.2.symm.trans (ww_unitary_trace _ ha.1))
    rw [he,← show adjointTraceSq a = (2 * (a:ℂ).re)^2 from rfl,
      ← adjoint_trace_polynomial a ha.1,mul_inv,mul_inv,inv_pow]
    unfold adjointEulerFactor goodEuler
    dsimp only [a,t,adjointPrimePower]
    ac_rfl
  rw [form i hi,form h hh,inv_inj,mul_right_inj' hn,sub_right_inj,mul_left_inj' ht,
    Complex.ofReal_inj]

theorem harmonic_satake_witness
    (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    [∀ a, Algebra F (K₀ a)]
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
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (ρ : ℕ → Finset ι)
    (row : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E (localExponent N) γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (tw : ι → ι) (ht : Function.Involutive tw)
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (mult : ∀ k, ∀ i ∈ ρ k, ∀ j ∈ ρ k, (∀ v, x v i = x v j) → i = j) :
    ∃ (T : ∀ a, Finset (FinitePlace (K₀ a))) (m : ∀ a, FinitePlace (K₀ a) → ℕ),
      (∀ a, ∀ u ∉ T a, m a u = 0) ∧
      (∀ a u, u ∈ T a ↔ ∃ v ∈ E,
        u.maximalIdeal.asIdeal ∣ v.maximalIdeal.asIdeal.map (algebraMap (𝓞 F) (𝓞 (K₀ a)))) ∧
      (∀ a u, m a u = 2 * localExponent N (harmonicBelow F (K₀ a) u)) ∧

    ∀ (X : Finset Xχ) (Λ : Type) (cusp : Λ → Prop) (central : Λ → ℝ → ℂ)
      (cond : Λ → ℝ) (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ),
    (∀ B u, u ∈ family B ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ B) →
    (∀ B u, u ∈ family B → Differentiable ℂ (full u)) →
    ∀ (pol : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
      (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ) (lifts : ℕ → ι → Λ)
      (factor : Λ → P → ℂ),
    let c := localExponent N
    ∃ f : ℕ → ι → ℂ → ℂ,
    (∀ᶠ j in atTop, let lift := lifts j
    (∃ (ω : ι → Xχ)
      (induces : ∀ a, (mellinClass (K₀ a) →* ℂˣ) → ι → Prop)
      (arch : ∀ a, (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ),
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, ω i = ω h) ∧
      (∀ i ∈ ρ j, cusp (lift i) → ∀ᶠ w in cofinite,
        harmonicFullLocal E α₀ j i (pol j i) w = factor (lift i) w) ∧
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lift i) → cusp (lift h) → (∀ᶠ w in cofinite,
        (harmonicEigen w (L w) (D w) (x w i))^2 = (harmonicEigen w (L w) (D w) (x w h))^2) →
        ∃ ψ, harmonicContinuousWitness Y₀ x ω ψ i h) ∧
      (∀ a θ i h, i ∈ ρ j → h ∈ ρ j → ¬ cusp (lift i) → ¬ cusp (lift h) →
        induces a θ i → induces a θ h → i = h) ∧
    (∀ i ∈ ρ j, ¬ cusp (lift i) → ∃ a : Xχ, a ≠ 1 ∧ harmonicContinuousWitness Y₀ x ω a i i ∧
      ∃ (sign : InfinitePlace F → Bool) (θ : mellinClass (K₀ a) →* ℂˣ)
        (ν : ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
      induces a θ i ∧
      (∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
        θ (y : mellinClass (K₀ a)) = arch a sign y.val.1 * ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      (∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), ν w z = 1) ∧
      ∀ w, harmonicInducingFormula (harmonicBelow F (K₀ a) w) w (ν w)
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1))) →
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (other k i))) →
    (∀ᶠ j in atTop, ∀ i ∈ ρ j, let u := lifts j i
      cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        adjointDetRay E (α₀ j i) (harmonicScalarExtension (pol j i)) (full u) ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let k := k₀ j
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places j i) (cost j i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z))) →
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (f k i) ∧
      adjointDetRay E (α₀ k (tw i)) (harmonicScalarExtension (pol k (tw i))) (f k (tw i)) ∧
      Differentiable ℂ (f k (tw i)))
    ∧ (∀ᶠ j in atTop, let lift := lifts j
      let bad := (ρ j).filter fun i => ¬ cusp (lift i)
      harmonicRayRow E K₀ m X (ρ j) bad lift ∧
      let k := k₀ j
      (∀ i ∈ ρ j, i ∈ bad → Differentiable ℂ (f j i)) ∧
      (∀ i ∈ ρ j \ bad, let u := lift i
        cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧
        f j i = full u ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places j i) (cost j i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z)))) ∧
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw, Differentiable ℂ (f k i) ∧
      adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (f k i)) ∧
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      (cusp (lifts k i) → f k i = full (lifts k i)) ∧
      (¬ cusp (lifts k i) → f k i = other k i) ∧
      harmonicFullLocal E α₀ k i (pol k i) = harmonicFullLocal E α₀ k (tw i) (pol k (tw i)) ∧
      f k i = f k (tw i)) := by

  obtain ⟨T,m,supp,mem,depth,build⟩ := harmonic_lift_classification E η Y₀ x H D Q K₀
    t r hr χ hs fc V inter sep exh fell irr bls N hN support γ e d ρ row tw ht classes mult
  refine ⟨T,m,supp,mem,depth,?_⟩
  intro X Λ cusp central cond family full criterion entire pol other places cost lifts factor c
  obtain ⟨f,hf⟩ := build X Λ cusp central cond family full criterion entire pol other places cost lifts
  refine ⟨f,?_⟩
  intro witness
  apply hf
  filter_upwards [witness] with j hj
  obtain ⟨ω,induces,arch,same,localLaw,ram,unique,dihedral⟩ := hj
  let agree := fun i h w => (harmonicEigen w (L w) (D w) (x w i))^2 =
    (harmonicEigen w (L w) (D w) (x w h))^2
  refine ⟨ω,agree,induces,arch,same,?_,ram,unique,dihedral⟩
  intro i hi h hh ci ch eq
  have away : ∀ᶠ w in cofinite, w ∉ E := eventually_cofinite.mpr
    (E.finite_toSet.subset fun w hw => not_not.mp hw)
  filter_upwards [away,localLaw i hi ci,localLaw h hh ch] with w hw fi fh
  have out : localExponent N w = 0 := by
    by_contra hn
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp hn))
  apply (harmonic_satake_factor_iff w (L w) (D w) (x w i) (x w h)
    ((((row j i).mp hi).2.1 w).trans out) ((((row j h).mp hh).2.1 w).trans out)).mp
  simp only [harmonicFullLocal,if_neg hw] at fi fh
  exact fi.trans ((congrArg (fun u => factor u w) eq).trans fh.symm)

end QuadraticTwists.Hilbert.Hecke
