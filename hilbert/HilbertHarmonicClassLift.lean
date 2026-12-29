import HilbertHarmonicClassEuler
import HilbertHarmonicPatternRow
import HilbertHarmonicIndexedCount
import HilbertAdjointIntrinsicRows
import HilbertHarmonicAuxiliaryMatch

/-! §29, lines 6897–6919. A rational quadratic twist preserves the
adjoint parameters throughout the original family off the fixed set.
All pattern rows inherit the same bounds. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "B" => D.natAbs.primeFactors
local notation "E" => harmonicRatSupport N D
local notation "w" => (fun p : ↥S => W (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))
open Asymptotics Filter Topology QuadraticTwists.Hilbert.Density
variable {ι Λ Χ : Type}

theorem harmonic_class_signed (v : P) (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D)
    (M : TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : MixedFamily v M) (i j : M.D.Ω) (U : M.D.X i ≃ₗᵢ[ℂ] M.D.X j)
    (un : ∀ m z, M.D.ρ j (M.H.e (projAt v m)) (U z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        U (M.D.ρ i (M.H.e (projAt v m)) z))
    (hi : (A.label i).1 = 0) :
    let a := harmonicClassAlpha v M A i
    let b := harmonicClassAlpha v M A j
    ‖(a:ℂ)‖ = 1 ∧ (b = a ∨ b = -a ∨ b = a⁻¹ ∨ b = -a⁻¹) := by
  intro a b
  have hj := (harmonic_unramified_kronecker D hD v hd M A i j U un).1.trans hi
  have h := harmonic_root_spherical v M A (mixed_trace_exact v) D hD hd i j U un hi
  have ha := harmonic_class_coordinate v M A i (harmonic_class_roots v M A i) hi
  have hb := harmonic_class_coordinate v M A j (harmonic_class_roots v M A j) hj
  have eq : (b:ℂ)+(b:ℂ)⁻¹ =
      (rationalKronecker D (harmonicRatNorm v):ℂ) * ((a:ℂ)+(a:ℂ)⁻¹) :=
    hb.2.1.symm.trans ((harmonic_class_roots v M A j).1.trans
      (h.trans (congrArg _ ha.2.2.2.symm)))
  refine ⟨ha.1,?_⟩
  obtain ⟨u,hu⟩ := harmonic_rat_unit D hD v hd
  rw [← hu] at eq
  rcases Int.units_eq_one_or u with rfl|rfl
  · norm_num at eq
    rcases harmonic_reciprocal_trace a b eq.symm with h|h
    · exact Or.inl h
    exact Or.inr (Or.inr (Or.inl h))
  have neg : ((-a:ℂˣ):ℂ)+((-a:ℂˣ):ℂ)⁻¹ = (b:ℂ)+(b:ℂ)⁻¹ := by
    rw [eq]
    simp [neg_add,add_comm]
  rcases harmonic_reciprocal_trace (-a) b neg with h|h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (Or.inr (by simpa using h)))

theorem harmonic_lift_subset (G : ℝ) (d : ℕ) (HD HX HU : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (K : ℝ)
    (s : Finset ι) (tw : ι → ι) (a : ι → P → ℂˣ)
    (lifted : adjointImageLift (Χ:=Χ) E G d HD HX HU family full K s tw a)
    (r : Finset ι) (sub : r ⊆ s) :
    adjointImageLift (Χ:=Χ) E G d HD HX HU family full K r tw a := by
  obtain ⟨bad,U,X,f,T,b,R,hb,hx,hu,inv,mem,fib,sg,an⟩ := lifted
  have sub' : r \ bad ⊆ s \ bad := sdiff_subset_sdiff sub (Subset.refl _)
  refine ⟨bad,U,X,f,T,b,R,hb,hx,?_,inv,fun i hi => mem i (sub' hi),
    fun i hi j hj => fib i (sub' hi) j (sub' hj),fun i hi => sg i (sub' hi),
    fun i hi => an i (sub' hi)⟩
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))) hu

include hN in
theorem harmonic_class_lift
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (x : ∀ v, ι → (M v).D.Ω) (adm : ℕ → ι → Prop) (s : ℕ → Finset ι)
    (base : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v, ((A v).label (x v i)).1 = l v)
    (tw : ι → ι) (inv : Function.Involutive tw)
    (classes : ∀ k i, adm k i → ∀ v, x v (tw i) = t v (x v i))
    (G : ℝ) (d : ℕ) (HD HX : ℝ) (family : ℝ → Finset Λ)
    (full : Λ → ℂ → ℂ) (K : ℕ → ℝ)
    (analytic : ∀ᶠ k in atTop,
      let a := fun i v => harmonicClassAlpha v (M v) (A v) (x v i)
      ∃ (bad : Finset ι) (X : Finset Χ) (lift : ι → Λ) (T : Χ → ι → ι)
        (R : ι → P → ℂ → ℂ),
        (bad.card:ℝ) ≤ HD * (K k)^(1/16:ℝ) ∧ (X.card:ℝ) ≤ HX ∧
        (∀ i ∈ s k \ bad, lift i ∈ family ((K k)^(2+1:ℝ))) ∧
        (∀ i ∈ s k \ bad, ∀ j ∈ s k \ bad, lift i = lift j → ∃ χ ∈ X, T χ i = j) ∧
      (∀ i ∈ s k \ bad, let f := full (lift i)
        adjointDetModels E (fun v z => R i v (adjointPrimePower v z)) ∧
        adjointDetRay E (a i) (R i) f ∧
        (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
        (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ (K k)^G) ∧
        (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ (K k)^G * (2+|z.im|)^d)))
    :
    let a := fun i v => harmonicClassAlpha v (M v) (A v) (x v i)
    let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (w p)).label (x (w p) i)).2
    ∀ᶠ k in atTop, adjointImageLift (Χ:=Χ) E G d HD HX 0 family full (K k) (s k) tw a ∧
      ∀ e, adjointImageLift (Χ:=Χ) E G d HD HX 0 family full (K k) (patternRow s lab e k) tw a := by
  intro a lab
  filter_upwards [analytic] with k hk
  obtain ⟨bad,X,f,T,R,hb,hx,mem,fib,an⟩ := hk
  have all : adjointImageLift (Χ:=Χ) E G d HD HX 0 family full (K k) (s k) tw a := by
    refine ⟨bad,∅,X,f,T,a,R,hb,hx,by simp,inv,mem,fib,?_,an⟩
    intro i hi _ v hv
    obtain ⟨had,lev⟩ := (base k i).mp (mem_sdiff.mp hi).1
    unfold a
    rw [classes k i had v]
    have hd := harmonic_rat_away N D hN hD v hv
    exact harmonic_class_signed D hD v hd (M v) (A v) _ _ (V v _) (un v hd _)
      ((lev v).trans (harmonic_rat_outside N D hN hD v hv))
  exact ⟨all,fun _ => harmonic_lift_subset N D G d HD HX 0 family full (K k) (s k) tw a
    all _ (filter_subset _ _)⟩

variable (σ : P → ℤˣ)
    (hb : ∀ p ∈ D.natAbs.primeFactors, (σ (W p):ℤ) = rationalUnitChar D p (-1))
    (hs : ∀ p ∈ patternPrimes N D, (σ (W p):ℤ) = rationalKronecker D p)

include hN hD hb hs in
theorem harmonic_class_carrier
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (irr : ∀ v i, harmonicHilbertIrred (M v).D i)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W p)).D.ρ (t (W p) i) ((M (W p)).H.e (projAt (W p) m)) (V (W p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W p) i ((M (W p)).D.ρ i ((M (W p)).H.e (projAt (W p) m)) z))
    (x : ∀ v, ι → (M v).D.Ω) (adm : ℕ → ι → Prop) (s : ℕ → Finset ι)
    (base : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v, ((A v).label (x v i)).1 = l v) 
    (tw : ι → ι) (inv : Function.Involutive tw)
    (wt : ∀ k i, adm k i ↔ adm k (tw i))
    (classes : ∀ k i, adm k i → ∀ v, x v (tw i) = t v (x v i))
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (M v) (A v) (t v) (r v)) :
    adjointCarrierBound E l r adm (fun v i => (A v).label (x v i)) tw s := by
  have row := harmonic_pattern_row N D hN hD σ hb hs M A t irr V un ram x adm s base
  intro k i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (w p)).label (x (w p) i)).2
  let e := lab k j
  have hit : j ∈ patternRow s lab e k := mem_filter.mpr ⟨hj,rfl⟩
  have bound := (harmonic_indexed_carrier M A x E t r l (squarefreeSigns w σ e)
    (fun _ => none) (fun _ => none) adm (patternRow s lab e) tw data
    (harmonic_rat_outside N D hN hD) inv wt
    (fun k i hi v => congrArg (A v).label (classes k i hi v))
    (fun k i hi v hv => by
      have hd := harmonic_rat_away N D hN hD v hv
      dsimp only
      rw [classes k i hi v]
      exact (harmonic_unramified_kronecker D hD v hd (M v) (A v) _ _
        (V v _) (un v hd _)).1) (row e)).1
  exact bound k _ (mem_image_of_mem tw hit)

end QuadraticTwists.Hilbert.Hecke
