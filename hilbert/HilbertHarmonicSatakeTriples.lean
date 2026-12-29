import HilbertHarmonicSatakeWitness
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! §29, lines 6889–6895. The unordered Satake triple determines
the local adjoint value and hence the squared spherical trace. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical
set_option maxHeartbeats 3000000

def harmonicSatakeThree (a : ℂˣ) : Fin 3 → ℂ :=
  ![(a : ℂ)^2,((a : ℂ)^2)⁻¹,1]

theorem harmonic_satake_eval (a : Fin 3 → ℂ) (z : ℂ) :
    Polynomial.eval z (Matrix.diagonal a).charpoly.reverse =
      ∏ j, (1 - a j * z) := by
  rw [Matrix.reverse_charpoly,Matrix.charpolyRev,← Polynomial.coe_evalRingHom,
    RingHom.map_det,← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.map_apply,Matrix.smul_apply]
  simp [Matrix.map_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,h]

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

theorem harmonic_satake_triple_factor (w : P) (a : ℂˣ) (β : P × Fin 3 → ℂ)
    (matchPoly : (Matrix.diagonal (fun i => β (w,i))).charpoly =
      (Matrix.diagonal (harmonicSatakeThree a)).charpoly) (s : ℂ) :
    adjointTriple β w s = adjointEulerFactor w a s := by
  unfold adjointTriple
  rw [← harmonic_satake_eval (fun i => β (w,i)),matchPoly,harmonic_satake_eval,
    Fin.prod_univ_three]
  rw [show harmonicSatakeThree a 0 = (a:ℂ)^2 from rfl,
    show harmonicSatakeThree a 1 = ((a:ℂ)^2)⁻¹ from rfl,
    show harmonicSatakeThree a 2 = 1 from rfl,one_mul,mul_inv,mul_inv]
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



/-- Ramakrishnan, Theorem 4.1.2 as quoted in v1, is an input
for the squared trace implication. The lift compatibility only uses
unordered characteristic polynomials at almost every finite place. -/
theorem harmonic_satake_lift_input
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
    (satake : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ᶠ w in cofinite,
      (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (α₀ j i w))).charpoly)
    (ramakrishnan : ∀ᶠ j in atTop, ∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lifts j i) → cusp (lifts j h) →
      (∀ᶠ w in cofinite, (harmonicEigen w (L w) (D w) (x w i))^2 =
        (harmonicEigen w (L w) (D w) (x w h))^2) →
      ∃ ψ, harmonicContinuousWitness Y₀ x (ω j) ψ i h)
    (dihedral : ∀ᶠ j in atTop, let lift := lifts j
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
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1)) :
    (∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ᶠ w in cofinite,
      ∀ s, adjointTriple (β (lifts j i)) w s = adjointEulerFactor w (α₀ j i w) s) ∧
    (∀ pol : ℕ → ι → P → ℂ → ℂ, ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) →
      ∀ᶠ w in cofinite, harmonicFullLocal E α₀ j i (pol j i) w = adjointTriple (β (lifts j i)) w 1) ∧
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
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1))) := by
  have away : ∀ᶠ w in cofinite, w ∉ E := eventually_cofinite.mpr
    (E.finite_toSet.subset fun w hw => not_not.mp hw)
  have factors : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ᶠ w in cofinite,
      ∀ s, adjointTriple (β (lifts j i)) w s = adjointEulerFactor w (α₀ j i w) s := by
    filter_upwards [satake] with j hj
    intro i hi ci
    filter_upwards [hj i hi ci] with w hw
    exact harmonic_satake_triple_factor w _ _ hw
  refine ⟨factors,?_,?_⟩
  · intro pol
    filter_upwards [factors] with j hj
    intro i hi ci
    filter_upwards [away,hj i hi ci] with w hw he
    rw [harmonicFullLocal,if_neg hw,he]
  filter_upwards [same,factors,ramakrishnan,dihedral] with j hj hf hr hd
  obtain ⟨induces,arch,unique,ind⟩ := hd
  let agree := fun i h w => (harmonicEigen w (L w) (D w) (x w i))^2 =
    (harmonicEigen w (L w) (D w) (x w h))^2
  refine ⟨ω j,agree,induces,arch,hj,?_,hr,unique,ind⟩
  intro i hi h hh ci ch eq
  filter_upwards [away,hf i hi ci,hf h hh ch] with w hw fi fh
  have out : localExponent N w = 0 := by
    by_contra hn
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp hn))
  apply (harmonic_satake_factor_iff w (L w) (D w) (x w i) (x w h)
    ((((row j i).mp hi).2.1 w).trans out) ((((row j h).mp hh).2.1 w).trans out)).mp
  exact (fi 1).symm.trans ((congrArg (fun u => adjointTriple (β u) w 1) eq).trans (fh 1))

end QuadraticTwists.Hilbert.Hecke
