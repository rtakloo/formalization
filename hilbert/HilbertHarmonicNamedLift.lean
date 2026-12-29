import HilbertHarmonicSatakeImage

/-! §29, lines 6889–6899. Preserve the prescribed adjoint label,
three roots and original and translated local polynomials. Count the
fibers on the actual translated packet before forgetting these data. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F]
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
section Named
variable {Λ Χ : Type}

/-- The same three roots compute the deletion for either choice of
local polynomial. The product identity holds even at the zeros of
the scalar factor removed in the determinant formulation. -/
theorem harmonic_named_deletion (E : Finset P) (p q : P → ℂ → ℂ)
    (a b : P → ℂˣ) (β : P × Fin 3 → ℂ) (g : ℂ → ℂ)
    (bad : ∀ w ∈ E, ∀ z : ℂ, p w z =
      Polynomial.eval z (Matrix.diagonal (fun l => β (w,l))).charpoly.reverse)
    (agree : ∀ w ∈ E, p w = q w)
    (signed : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1 ∧
      (b w = a w ∨ b w = -a w ∨ b w = (a w)⁻¹ ∨ b w = -(a w)⁻¹))
    (ray : adjointDetRay E a (harmonicScalarExtension p) g) :
    (∀ z : ℂ, (∏ w ∈ E, p w (adjointPrimePower w z)) = adjointDeletion E β z ∧
      (∏ w ∈ E, q w (adjointPrimePower w z)) = adjointDeletion E β z) ∧
    adjointDetRay E b (harmonicScalarExtension q) g := by
  constructor
  · intro z
    have h : (∏ w ∈ E, p w (adjointPrimePower w z)) = adjointDeletion E β z := by
      rw [adjointDeletion,prod_product]
      apply prod_congr rfl
      intro w hw
      rw [bad w hw,harmonic_satake_eval]
    exact ⟨h,(show (∏ w ∈ E, q w (adjointPrimePower w z)) =
      ∏ w ∈ E, p w (adjointPrimePower w z) from
        prod_congr rfl fun w hw => congrFun (agree w hw).symm _).trans h⟩
  obtain ⟨B,hB⟩ := (adjoint_signed_det_ray E a b _ _ signed ray).2
  refine ⟨B,fun y hy => ?_⟩
  have he : adjointDetProduct E (harmonicScalarExtension p) y =
      adjointDetProduct E (harmonicScalarExtension q) y := by
    apply prod_congr rfl
    intro w hw
    unfold harmonicScalarExtension
    rw [agree w hw]
  rw [hB y hy,he]

/-- Only the choice of a map recording the character action is hidden.
The discarded set is exactly the noncuspidal locus. -/
def harmonicNamedLift (E : Finset P) (B : ℕ) (X : Finset Χ) (cusp : Λ → Prop)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (K : ℝ) (Ω : Finset ι)
    (t : ι → ι) (a : ι → P → ℂˣ) (lift : ι → Λ) (pol : ι → P → ℂ → ℂ)
    (β : Λ → P × Fin 3 → ℂ) : Prop :=
  let D := Ω.filter fun i => ¬ cusp (lift i)
  D.card ≤ B ∧ (D.card:ℝ) ≤ (B:ℝ) * K^(1/16:ℝ) ∧ Function.Involutive t ∧
  (∃ act : Χ → ι → ι, ∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, act χ i = j) ∧
  (∀ i ∈ Ω \ D, lift i ∈ family (K^(2+1:ℝ))) ∧
  (∀ i ∈ Ω \ D, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧
    (a (t i) w = a i w ∨ a (t i) w = -a i w ∨
      a (t i) w = (a i w)⁻¹ ∨ a (t i) w = -(a i w)⁻¹)) ∧
  (∀ i ∈ Ω \ D, let g := full (lift i)
    let R := harmonicScalarExtension (pol i)
    adjointDetModels E (fun w s => R w (adjointPrimePower w s)) ∧
    adjointDetRay E (a i) R g ∧
    (∃ c < Real.pi/3, ∃ C, g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (C * Real.exp (c * |z.im|))) ∧
    (∀ z : ℂ, z.re = 2 → ‖g z‖ ≤ K^(6:ℝ)) ∧
    (∀ z : ℂ, z.re = -1 → ‖g z‖ ≤ K^(6:ℝ) * (2+|z.im|)^(5 * Module.finrank ℚ F))) ∧
  ∀ i ∈ Ω \ D, (∀ w ∈ E, ∀ z : ℂ, pol i w z =
      Polynomial.eval z (Matrix.diagonal (fun l => β (lift i) (w,l))).charpoly.reverse) ∧
    (∀ w ∈ E, pol i w = pol (t i) w) ∧
    (∀ z : ℂ, (∏ w ∈ E, pol i w (adjointPrimePower w z)) = adjointDeletion E (β (lift i)) z ∧
      (∏ w ∈ E, pol (t i) w (adjointPrimePower w z)) = adjointDeletion E (β (lift i)) z) ∧
    adjointDetRay E (a (t i)) (harmonicScalarExtension (pol (t i))) (full (lift i))

variable {E : Finset (FinitePlace F)} {B : ℕ} {X : Finset Χ} {cusp : Λ → Prop}
    {family : ℝ → Finset Λ} {full : Λ → ℂ → ℂ} {K : ℝ} {Ω : Finset ι}
    {t : ι → ι} {a : ι → FinitePlace F → ℂˣ} {lift : ι → Λ}
    {pol : ι → FinitePlace F → ℂ → ℂ} {β : Λ → FinitePlace F × Fin 3 → ℂ}

theorem harmonicNamedLift.image
    (h : harmonicNamedLift E B X cusp family full K Ω t a lift pol β) :
    adjointImageLift (Χ:=Χ) E 6 (5 * Module.finrank ℚ F) B X.card 0 family full K Ω t a := by
  obtain ⟨_,small,ht,⟨act,hit⟩,mem,signed,models,_⟩ := h
  exact ⟨Ω.filter (fun i => ¬ cusp (lift i)),∅,X,lift,act,a,
    fun i => harmonicScalarExtension (pol i),small,le_rfl,by simp,ht,mem,hit,
    fun i hi _ => signed i hi,models⟩

/-- The exceptional factors agree across a whole cuspidal fiber, even
when one compares the translated index to a different original. -/
theorem harmonicNamedLift.same_polynomial
    (h : harmonicNamedLift E B X cusp family full K Ω t a lift pol β)
    (i j : ι) (hi : i ∈ Ω) (hj : j ∈ Ω) (ci : cusp (lift i)) (eq : lift i = lift j)
    (w : FinitePlace F) (hw : w ∈ E) :
    pol (t i) w = pol j w ∧ pol i w = pol (t j) w := by
  obtain ⟨_,_,_,_,_,_,_,laws⟩ := h
  have cj : cusp (lift j) := eq ▸ ci
  obtain ⟨ei,ti,_⟩ := laws i (mem_sdiff.mpr ⟨hi,fun hn => (mem_filter.mp hn).2 ci⟩)
  obtain ⟨ej,tj,_⟩ := laws j (mem_sdiff.mpr ⟨hj,fun hn => (mem_filter.mp hn).2 cj⟩)
  have orig : pol i w = pol j w := by
    funext z
    rw [ei w hw,ej w hw,eq]
  exact ⟨(ti w hw).symm.trans orig,orig.trans (tj w hw)⟩

/-- On the translated packet, count the adjoints by pulling the labels
back through the involution. The single-fiber bound for a cuspidal
label has no contribution from the dihedral bound B. -/
theorem harmonicNamedLift.fibers
    (h : harmonicNamedLift E B X cusp family full K Ω t a lift pol β) :
    let π := Ω.image t
    let translated := fun j => lift (t j)
    (∀ u, cusp u →
      (π.filter fun j => translated j = u).card = (Ω.filter fun i => lift i = u).card ∧
      (Ω.filter fun i => lift i = u).card ≤ X.card) ∧
    ∀ S ⊆ π, S.card ≤ B + ((S.filter fun j => cusp (translated j)).image translated).card * X.card := by
  intro π translated
  let D := Ω.filter fun i => ¬ cusp (lift i)
  obtain ⟨count,_,ht,⟨act,hit⟩,_⟩ := h
  have good (i) (hi : i ∈ Ω) (hc : cusp (lift i)) : i ∈ Ω \ D :=
    mem_sdiff.mpr ⟨hi,fun hD => (mem_filter.mp hD).2 hc⟩
  constructor
  · intro u hu
    constructor
    · unfold π translated
      rw [filter_image,card_image_of_injective _ ht.injective]
      simp only [show ∀ i, t (t i) = i from ht]
    have incl : (Ω.filter fun i => lift i = u) ⊆ ((Ω \ D).filter fun i => lift i ∈ ({u} : Finset Λ)) := by
      intro i hi
      obtain ⟨hi,e⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨good i hi (e.symm ▸ hu),mem_singleton.mpr e⟩
    simpa using (card_le_card incl).trans (adjoint_twist_fibers (Ω \ D) {u} X lift act hit)
  intro S sub
  let U := (S.filter fun j => cusp (translated j)).image translated
  have incl : S.image t ⊆ D ∪ ((Ω \ D).filter fun i => lift i ∈ U) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hm : t j ∈ Ω := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hj)
      rwa [ht i]
    by_cases hc : cusp (translated j)
    · exact mem_union_right _ (mem_filter.mpr ⟨good _ hm hc,
        mem_image_of_mem translated (mem_filter.mpr ⟨hj,hc⟩)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hm,hc⟩)
  rw [← card_image_of_injective S ht.injective]
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add count (adjoint_twist_fibers (Ω \ D) U X lift act hit)))

end Named

variable [IsTotallyReal F] [Countable F]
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

/-- Choose the uniform arithmetic constants before the analytic family.
Only cuspidal labels require a local parameter or a full L-function. -/
theorem harmonic_named_lift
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
    (pol : ℕ → ι → P → ℂ → ℂ)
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
    (_parameters : ∀ᶠ k in atTop, ∀ i ∈ ρ k, cusp (lifts k i) →
      E ⊆ places k i ∧
      ∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E))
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
    (∀ᶠ j in atTop, harmonicNamedLift E B X cusp family full (K j) (ρ j) tw
      (α₀ j) (lifts j) (pol j) β) ∧
    (∀ᶠ j in atTop, adjointImageLift (Χ:=Xχ) E 6 (5 * Module.finrank ℚ F)
      B X.card 0 family full (K j) (ρ j) tw (α₀ j)) ∧
    (∀ᶠ j in atTop, ((ρ j).filter fun i => ¬ cusp (lifts j i)).card ≤ B ∧
      ∀ U : Finset Λ, ((ρ j).filter fun i => lifts j i ∈ U).card ≤ B + U.card * X.card) := by
  intro K c
  obtain ⟨T,m,supp,_,_,classify⟩ := harmonic_fixed_ray E η Y₀ x H D Q K₀
    t r hr χ hs fc V inter sep exh fell irr bls N hN support γ e d ρ row mult
  obtain ⟨X,B,one,fibers⟩ := harmonic_ray_fibers E K₀ T m supp
  refine ⟨X,B,one,?_⟩
  intro Λ cusp central cond family full criterion entire pol places cost lifts β ω same satake
    ramakrishnan inductionData bad euler parameters regular
  have out (w : P) (hw : w ∉ E) : c w = 0 := by
    by_contra h
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp h))
  have signed := harmonic_original_signed E η Y₀ x H D Q t r hr χ hs fc V inter c γ e d out
    ρ tw row classes
  obtain ⟨witness,rays⟩ := harmonic_satake_euler_input E η Y₀ x H D Q K₀ t N hN support γ e d
    ρ row cusp lifts β ω same satake ramakrishnan inductionData pol full bad euler
  let level := fun w => (c w : ℝ)
  have edges := harmonic_lift_edges (ι:=ι) E level family cusp central cond full criterion entire
  have hd : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,IsTotallyReal.finrank F]
  rw [← eventually_and,← eventually_and]
  filter_upwards [witness,rays,bad,parameters,regular,hK.eventually edges,
    hK.eventually (eventually_ge_atTop 1)] with j hw hray hbad hp hreg he h1
  let exc := (ρ j).filter fun i => ¬ cusp (lifts j i)
  obtain ⟨arith,good,_⟩ := classify X Λ cusp j (lifts j) hw
  obtain ⟨sub,ω',twisted,agree,same',equal,ram,uniq,law,ext,self,sign,induce⟩ := arith
  obtain ⟨_,count,_,card,act,hit,build⟩ :=
    fibers ι Λ (ρ j) exc sub (lifts j) ω' twisted agree same' equal ram uniq law ext self sign induce
  have small := (build (K j) h1).1
  let R := fun i => harmonicScalarExtension (pol j i)
  have size : (∏ v, ((2*H j v : ℕ):ℝ)) = K j := by simp [K]
  have roots := fun i (hi : i ∈ ρ j \ exc) => signed j i (mem_sdiff.mp hi).1
  have step := he (k₀ j) (fun w => by have := hh₀ j w; dsimp; omega) size (ρ j) exc
    (lifts j) (α₀ j) R (fun i hi w h => (roots i hi w h).1)
  obtain ⟨members,models⟩ := step (by
    intro i hi
    obtain ⟨hm,ci⟩ := (good i).mp hi
    obtain ⟨incl,wd⟩ := hp i hm ci
    obtain ⟨center,param,ε,bound,b,rest⟩ := hreg i hm ci
    have data := harmonic_shared_adjoint E (places j i) incl (cost j i) level (pol j i)
      (fun w h => (harmonic_paired_parameter w _ _ _ _ _ (wd w h)).1)
    exact ⟨ci,center,data.2.1,hray i hm ci,places j i,cost j i,param,ε,bound,b,incl,
      data.2.2.1,rest⟩)
  rw [hd] at models
  have named : harmonicNamedLift E B X cusp family full (K j) (ρ j) tw
      (α₀ j) (lifts j) (pol j) β := by
    refine ⟨count,small,ht,⟨act,hit⟩,members,roots,models,?_⟩
    intro i hi
    obtain ⟨hm,ci⟩ := (good i).mp hi
    obtain ⟨incl,wd⟩ := hp i hm ci
    have samePol (w : P) (h : w ∈ E) : pol j i w = pol j (tw i) w :=
      (harmonic_paired_parameter w _ _ _ _ _ (wd w (incl h))).2 h
    exact ⟨hbad i hm ci,samePol,harmonic_named_deletion E _ _ _ _ _ _ (hbad i hm ci) samePol
      (roots i hi) (hray i hm ci)⟩
  exact ⟨named,named.image,count,card⟩

end QuadraticTwists.Hilbert.Hecke
