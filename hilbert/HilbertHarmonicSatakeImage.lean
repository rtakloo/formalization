import HilbertHarmonicSatakeAnalytic
import HilbertHarmonicFamilyCompletion

/-! §29, 6889–6919. Retain the actual noncuspidal set and bound
its cardinality using the same character set as the image lift. -/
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

theorem harmonic_satake_image
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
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
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let c := localExponent N
    ∃ (X : Finset Xχ) (B : ℕ), 1 ∈ X ∧
    ∀ (Λ : Type) (cusp : Λ → Prop) (central : Λ → ℝ → ℂ)
      (cond : Λ → ℝ) (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (_criterion : ∀ B u, u ∈ family B ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ B)
    (_entire : ∀ B u, u ∈ family B → Differentiable ℂ (full u))
    (pol : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
    (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ)
    (lifts : ℕ → ι → Λ)
    (β : Λ → P × Fin 3 → ℂ)
    (ω : ℕ → ι → Xχ)
    (_same : ∀ᶠ j in atTop, ∀ i ∈ ρ j, ∀ h ∈ ρ j, ω j i = ω j h)
    (_satake : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∉ E,
      (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (α₀ j i w))).charpoly)
    (_ramakrishnan : ∀ᶠ j in atTop, ∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lifts j i) → cusp (lifts j h) →
      (∀ᶠ w in cofinite, (harmonicEigen w (L w) (D w) (x w i))^2 =
        (harmonicEigen w (L w) (D w) (x w h))^2) →
      ∃ ψ, harmonicContinuousWitness Y₀ x (ω j) ψ i h)
    (_inductionData : ∀ᶠ j in atTop, let lift := lifts j
      ∃ (induces : ∀ a, (mellinClass (K₀ a) →* ℂˣ) → ι → Prop)
        (arch : ∀ a, (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ),
      (∀ a θ i h, i ∈ ρ j → h ∈ ρ j → ¬ cusp (lift i) → ¬ cusp (lift h) →
        induces a θ i → induces a θ h → i = h) ∧
    (∀ i ∈ ρ j, ¬ cusp (lift i) → ∃ a : Xχ, a ≠ 1 ∧ harmonicContinuousWitness Y₀ x (ω j) a i i ∧
      ∃ (sign : InfinitePlace F → Bool) (θ : mellinClass (K₀ a) →* ℂˣ)
        (ν : ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
      induces a θ i ∧
      (∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
        θ (y : mellinClass (K₀ a)) = arch a sign y.val.1 * ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      (∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), ν w z = 1) ∧
      ∀ w, harmonicInducingFormula (harmonicBelow F (K₀ a) w) w (ν w)
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1))
    (_bad : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse)
    (_euler : ∀ u, cusp u → adjointFullRay (β u) (full u))
    (_parameters : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse))
    (_lifts : ∀ᶠ j in atTop, ∀ i ∈ ρ j, let u := lifts j i
      cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let k := k₀ j
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places j i) (cost j i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z))),
    (∀ᶠ j in atTop, adjointImageLift (Χ:=Xχ) E 6 (5 * Fintype.card (InfinitePlace F))
      B X.card 0 family full (K j) (ρ j) tw (α₀ j)) ∧
    (∀ᶠ j in atTop, let exceptional := (ρ j).filter fun i => ¬ cusp (lifts j i)
      exceptional.card ≤ B ∧ (exceptional.card:ℝ) ≤ (B:ℝ) * (K j)^(1/16:ℝ) ∧
      ∀ U : Finset Λ, ((ρ j).filter fun i => lifts j i ∈ U).card ≤ B + U.card * X.card) := by
  intro K c
  obtain ⟨T,m,supp,_,_,classify⟩ := harmonic_lift_classification E η Y₀ x H D Q K₀
    t r hr χ hs fc V inter sep exh fell irr bls N hN support γ e d ρ row tw ht classes mult
  obtain ⟨X,B,one,fibers⟩ := harmonic_ray_fibers E K₀ T m supp
  refine ⟨X,B,one,?_⟩
  intro Λ cusp central cond family full criterion entire pol other places cost lifts β ω same satake
    ramakrishnan inductionData bad euler parameters regular
  have out (w : P) (hw : w ∉ E) : c w = 0 := by
    by_contra h
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp h))
  have signed := harmonic_original_signed E η Y₀ x H D Q t r hr χ hs fc V inter c γ e d out
    ρ tw row classes
  obtain ⟨f,hf⟩ := classify X Λ cusp central cond family full criterion entire pol other places cost lifts
  obtain ⟨witness,rays⟩ := harmonic_satake_euler_input E η Y₀ x H D Q K₀ t N hN support γ e d
    ρ row cusp lifts β ω same satake ramakrishnan inductionData pol full bad euler
  have result := hf witness (by
    filter_upwards [parameters] with k hp
    intro i hi
    obtain ⟨subset,paired,noncusp⟩ := hp i hi
    refine ⟨subset,paired,fun hn => ?_⟩
    obtain ⟨entire',β',ray,good,exceptional⟩ := noncusp hn
    refine ⟨entire',harmonic_satake_det_ray E _ β' _ _ ?_ good exceptional ray⟩
    intro w hw
    exact (signed k i hi w hw).1) (by
    filter_upwards [regular,rays] with j hj hray
    intro i hi chosen ci
    exact ⟨(hj i hi ci).1,hray i hi ci,(hj i hi ci).2⟩)
  let level := fun w => (c w : ℝ)
  have edges := harmonic_lift_edges (ι:=ι) E level family cusp central cond full criterion entire
  apply eventually_and.mp
  filter_upwards [result.1,result.2.1,hK.eventually edges,hK.eventually (eventually_ge_atTop 1)]
    with j paired rowData he h1
  let exc := (ρ j).filter fun i => ¬ cusp (lifts j i)
  obtain ⟨arith,_,good⟩ := rowData
  obtain ⟨sub,ω',twisted,agree,same',equal,ram,uniq,law,ext,self,sign,induce⟩ := arith
  obtain ⟨_,count,_,card,_,_,build⟩ :=
    fibers ι Λ (ρ j) exc sub (lifts j) ω' twisted agree same' equal ram uniq law ext self sign induce
  obtain ⟨small,finish⟩ := build (K j) h1
  refine ⟨?_,count,small,card⟩
  let R := fun i => harmonicScalarExtension (pol j i)
  have size : (∏ v, ((2*H j v : ℕ):ℝ)) = K j := by simp [K]
  have unit := fun i (hi : i ∈ ρ j \ exc) w hw => (signed j i (mem_sdiff.mp hi).1 w hw).1
  have step := he (k₀ j) (fun w => by have := hh₀ j w; dsimp; omega) size (ρ j) exc
    (lifts j) (α₀ j) R unit
  apply (fun h => finish tw ht 6 (5 * Fintype.card (InfinitePlace F)) family full (α₀ j) (α₀ j)
    R (step h).1 (fun i hi => signed j i (mem_sdiff.mp hi).1) (step h).2)
  intro i hi
  obtain ⟨hc,center,ident,param,ε,bound,b,rest⟩ := good i hi
  obtain ⟨incl,wd,ray,_⟩ := paired i (mem_sdiff.mp hi).1
  have data := harmonic_shared_adjoint E (places j i) incl (cost j i) level (pol j i)
    (fun w hw => (harmonic_paired_parameter w _ _ _ _ _ (wd w hw)).1)
  rw [ident] at ray
  exact ⟨hc,center,data.2.1,ray,places j i,cost j i,param,ε,bound,b,incl,data.2.2.1,rest⟩

end QuadraticTwists.Hilbert.Hecke
