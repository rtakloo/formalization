import HilbertHarmonicEventualLift
import HilbertHarmonicWitnessUnramified
import HilbertHarmonicInducingModulus

/-! §29, lines 6856–6878. Uniform inducing ray moduli on the original
rows. The induction formulas are those of Gelbart–Jacquet §3.7 and
Schmidt Theorem 2.3.2 as quoted in v1. -/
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


theorem harmonic_original_ray
    (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    (below : ∀ e, FinitePlace (K₀ e) → P)
    (finite : ∀ e, ∀ p ∈ E, {u | below e u = p}.Finite)
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (data : ∀ w, harmonicRelativeInput w (L w) (D w) (t w) (r w))
    (c : P → ℕ) (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (hl : ∀ w ∉ E, c w = 0) (ρ : ℕ → Finset ι)
    (row : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (mult : ∀ k, ∀ i ∈ ρ k, ∀ j ∈ ρ k, (∀ v, x v i = x v j) → i = j) :
    ∃ (T : ∀ a, Finset (FinitePlace (K₀ a))) (m : ∀ a, FinitePlace (K₀ a) → ℕ),
      (∀ a, ∀ u ∉ T a, m a u = 0) ∧
      (∀ a u, u ∈ T a ↔ below a u ∈ E) ∧
      (∀ a u, m a u = 2 * c (below a u)) ∧
    ∀ (Λ : Type) (X : Finset Xχ) (k : ℕ) (bad : Finset ι) (lift : ι → Λ), bad ⊆ ρ k →
    ∀ (ω : ι → Xχ) (twisted : Xχ → ι → ι → Prop) (agree : ι → ι → P → Prop),
    (∀ i ∈ ρ k, ∀ j ∈ ρ k, ω i = ω j) →
    (∀ i ∈ ρ k \ bad, ∀ j ∈ ρ k \ bad, lift i = lift j → ∀ᶠ w in cofinite, agree i j w) →
    (∀ i ∈ ρ k \ bad, ∀ j ∈ ρ k \ bad, (∀ᶠ w in cofinite, agree i j w) → ∃ χ, twisted χ i j) →
    (∀ χ i j, i ∈ ρ k → j ∈ ρ k → twisted χ i j →
      (∀ z, ω j z = χ (z^2) * ω i z) ∧
      (∃ (U : Finset P) (n : P → ℕ), (∀ w ∉ U, n w = 0) ∧
        ∀ y : I₀, adjointRayIdele n y → χ (y : mellinClass F) = 1) ∧
      ∀ v, ∃ U : (L v).D.X (x v i) ≃ₗᵢ[ℂ] (L v).D.X (x v j),
        ∀ (g : InvertibleAt v) (y : I₀), (∀ l, 0 < (mellinRealUnit l y).val) →
          (mellinFiniteUnit v y).val = g.val.det → (∀ l ≠ v, mellinFiniteUnit l y = 1) →
          ∀ z, (L v).D.ρ (x v j) ((L v).H.e (projAt v g)) (U z) =
            (χ (y:mellinClass F)).val • U ((L v).D.ρ (x v i) ((L v).H.e (projAt v g)) z)) →
    ∀ ext : ι → Xχ, (∀ i ∈ bad, ext i ≠ 1 ∧ twisted (ext i) i i) →
    ∀ sign : ι → InfinitePlace F → Bool,
    (∀ a ∈ X.erase 1, (∀ z, a z ^ 2 = 1) →
      let s := bad.filter fun i => ext i = a
      s.Nonempty →
      ∃ (χ : ι → mellinClass (K₀ a) →* ℂˣ)
        (arch : (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ)
        (ν : ι → ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
        Set.InjOn χ ↑s ∧
        (∀ i ∈ s, ∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
          χ i (y : mellinClass (K₀ a)) = arch (sign i) y.val.1 *
            ∏ᶠ w, ν i w (mellinFiniteUnit w y)) ∧
        (∀ i ∈ s, ∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), ν i w z = 1) ∧
        ∀ i ∈ s, ∀ w, harmonicInducingFormula (below a w) w (ν i w)
          ((D (below a w)).label (x (below a w) i)).1) →
    (∀ χ i j, i ∈ ρ k → j ∈ ρ k → twisted χ i j → ∀ z, χ z ^ 2 = 1) ∧
    harmonicRayRow E K₀ m X (ρ k) bad lift := by
  choose T m mem supp depth bound using fun a =>
    harmonic_inducing_modulus E c (fun _ => 0) (below a) (finite a)
  refine ⟨T,m,supp,mem,?_,?_⟩
  · intro a u
    by_cases h : u ∈ T a
    · simpa using depth a u h
    rw [supp a u h,hl _ (mt (mem a u).mpr h),mul_zero]
  intro Λ X k bad lift sub ω twisted agree same eq ram law ext self sign induce
  have quadratic (χ i j) (hi : i ∈ ρ k) (hj : j ∈ ρ k) (h : twisted χ i j) (z) :
      χ z ^ 2 = 1 := by
    have he := (law χ i j hi hj h).1 z
    rw [← same i hi j hj,map_pow] at he
    exact mul_right_cancel (he.symm.trans (one_mul _).symm)
  have level (i) (hi : i ∈ ρ k) (v) : ((D v).label (x v i)).1 = c v :=
    ((row k i).mp hi).2.1 v
  choose χ₀ sq₀ sep cont exh fell irr bls maps using data
  let rel := fun χ i j => i ∈ ρ k ∧ twisted χ i j
  obtain ⟨unique,unram⟩ := harmonic_witness_fibers (ρ k) E L D x
    (fun i hi v hv => (level i hi v).trans (hl v hv)) (fun v _ j _ => irr v (x v j))
    sep (mult k) rel (fun χ i j h hj => (law χ i j h.1 hj h.2).2.2)
  refine ⟨quadratic,sub,ω,rel,agree,same,eq,?_,unique,?_,ext,?_,sign,?_⟩
  · intro i hi j hj h
    obtain ⟨χ,hχ⟩ := ram i hi j hj h
    exact ⟨χ,(mem_sdiff.mp hi).1,hχ⟩
  · intro χ i j hi hj h
    have l := law χ i j hi hj h.2
    exact ⟨l.1,l.2.1,unram χ i j hi hj h⟩
  · exact fun i hi => ⟨(self i hi).1,sub hi,(self i hi).2⟩
  intro a ha s
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨hb,he⟩ := mem_filter.mp hi
    have qa : ∀ z, a z ^ 2 = 1 := he ▸ quadratic _ _ _ (sub hb) (sub hb) (self i hb).2
    obtain ⟨χ,arch,ν,inj,factor,smooth,formula⟩ := induce a ha qa ⟨i,hi⟩
    refine ⟨χ,arch,ν,inj,factor,?_⟩
    intro j hj w
    have lev := level j (sub (mem_filter.mp hj).1)
    exact (bound a (fun v => ((D v).label (x v j)).1) (ν j)
      (fun v _ => by simp [lev]) (fun v hv => (lev v).trans (hl v hv))
      (smooth j hj) (formula j hj) w).2
  refine ⟨fun _ => 1,fun _ _ => 1,fun _ _ => 1,?_,?_,?_⟩
  · exact fun i hi => (hs ⟨i,hi⟩).elim
  · exact fun i hi => (hs ⟨i,hi⟩).elim
  · exact fun i hi => (hs ⟨i,hi⟩).elim

end QuadraticTwists.Hilbert.Hecke
