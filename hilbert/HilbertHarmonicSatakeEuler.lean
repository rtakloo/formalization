import HilbertHarmonicSatakeTriples
import HilbertHarmonicUnitFamily

/-! §29, lines 6889–6895. One family of local triples gives both
the lift witness and the full determinant Euler identity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical
set_option maxHeartbeats 3000000

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

theorem harmonic_satake_det_ray (E : Finset P) (a : P → ℂˣ) (β : P × Fin 3 → ℂ)
    (L : ℂ → ℂ) (pol : P → ℂ → ℂ) (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1)
    (good : ∀ w ∉ E, (Matrix.diagonal (fun l => β (w,l))).charpoly =
      (Matrix.diagonal (harmonicSatakeThree (a w))).charpoly)
    (bad : ∀ w ∈ E, ∀ z : ℂ, pol w z =
      Polynomial.eval z (Matrix.diagonal (fun l => β (w,l))).charpoly.reverse)
    (ray : adjointFullRay β L) : adjointDetRay E a (harmonicScalarExtension pol) L := by
  obtain ⟨B,hB⟩ := ray
  refine ⟨max B 1,?_⟩
  intro x hx
  obtain ⟨hxB,hx1⟩ := max_lt_iff.mp hx
  let f := fun w : P => adjointTriple β w x
  have ho := (adjoint_euler_log_bound E a ha x hx1 x le_rfl).1
  have hc : HasProd (fun w : {w : P // w ∉ E} => f w.val)
      (Complex.exp (adjointEulerLog E a x)) :=
    ho.congr_fun fun w => harmonic_satake_triple_factor w.val _ β (good _ w.property) _
  have hp := HasProd.compl_mul (s:=(E : Set P)) (f:=f) hc (E.hasProd f)
  rw [hB x hxB,ho.tprod_eq]
  change (∏' w, f w) = _
  rw [hp.tprod_eq,adjointDetProduct,← prod_inv_distrib]
  congr 1
  refine prod_congr rfl fun w hw => ?_
  have hn : 1-adjointPrimePower w x ≠ 0 := sub_ne_zero.mpr fun h =>
    (adjoint_prime_decay w x hx1).2.ne (by rw [← h,norm_one])
  rw [harmonicScalarExtension,mul_div_cancel_left₀ _ hn,bad w hw,harmonic_satake_eval]
  rfl

variable {ι Λ : Type} [IsTotallyReal F] [Countable F]
open MeasureTheory Topology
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



/-- The original rows of the unit family, with Ramakrishnan's squared
trace implication and automorphic induction retained as inputs. -/
theorem harmonic_satake_euler_input
    (K₀ : Xχ → Type) [∀ a, Field (K₀ a)] [∀ a, NumberField (K₀ a)]
    [∀ a, Algebra F (K₀ a)]
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (ρ : ℕ → Finset ι)
    (row : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E (localExponent N) γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)

    (cusp : Λ → Prop) (lifts : ℕ → ι → Λ) (β : Λ → P × Fin 3 → ℂ)
    (ω : ℕ → ι → Xχ)
    (same : ∀ᶠ j in atTop, ∀ i ∈ ρ j, ∀ h ∈ ρ j, ω j i = ω j h)
    (satake : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∉ E,
      (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (α₀ j i w))).charpoly)
    (ramakrishnan : ∀ᶠ j in atTop, ∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lifts j i) → cusp (lifts j h) →
      (∀ᶠ w in cofinite, (harmonicEigen w (L w) (D w) (x w i))^2 =
        (harmonicEigen w (L w) (D w) (x w h))^2) →
      ∃ ψ, harmonicContinuousWitness Y₀ x (ω j) ψ i h)
    (inductionData : ∀ᶠ j in atTop, let lift := lifts j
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
    (pol : ℕ → ι → P → ℂ → ℂ) (full : Λ → ℂ → ℂ)
    (bad : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse)
    (euler : ∀ u, cusp u → adjointFullRay (β u) (full u)) :
    (∀ᶠ j in atTop, let lift := lifts j
    (∃ (ω : ι → Xχ) (agree : ι → ι → P → Prop)
      (induces : ∀ a, (mellinClass (K₀ a) →* ℂˣ) → ι → Prop)
      (arch : ∀ a, (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ),
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, ω i = ω h) ∧
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lift i) → cusp (lift h) → lift i = lift h →
        ∀ᶠ w in cofinite, agree i h w) ∧
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lift i) → cusp (lift h) → (∀ᶠ w in cofinite, agree i h w) →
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
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1))) ∧
    (∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) →
      adjointDetRay E (α₀ j i) (harmonicScalarExtension (pol j i)) (full (lifts j i))) := by
  have away : ∀ᶠ w in cofinite, w ∉ E := eventually_cofinite.mpr
    (E.finite_toSet.subset fun w hw => not_not.mp hw)
  refine ⟨(harmonic_satake_lift_input E η Y₀ x H D Q K₀ t N hN support γ e d ρ row cusp lifts β ω
    same ?_ ramakrishnan inductionData).2.2,?_⟩
  · filter_upwards [satake] with j hj
    intro i hi ci
    exact away.mono fun w hw => hj i hi ci w hw
  filter_upwards [satake,bad] with j hj hb
  intro i hi ci
  refine harmonic_satake_det_ray E _ (β (lifts j i)) _ _ ?_ (hj i hi ci) (hb i hi ci) (euler _ ci)
  intro w hw
  have out : localExponent N w = 0 := by
    by_contra hn
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp hn))
  have hs := (((row j i).mp hi).2.1 w).trans out
  exact (harmonic_class_coordinate w (L w) (D w) (x w i)
    (harmonic_class_roots w (L w) (D w) (x w i)) hs).1

end QuadraticTwists.Hilbert.Hecke
