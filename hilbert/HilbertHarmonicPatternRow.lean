import HilbertHarmonicPatternMass

/-! §30, lines 7030–35 and 7040–42. Residual pattern rows on the entire original level. -/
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
variable (σ : P → ℤˣ)
    (hb : ∀ p ∈ D.natAbs.primeFactors, (σ (W p):ℤ) = rationalUnitChar D p (-1))
    (hs : ∀ p ∈ patternPrimes N D, (σ (W p):ℤ) = rationalKronecker D p)

include hN hD hb hs in
theorem harmonic_pattern_row {ι : Type}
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
    (base : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v, ((A v).label (x v i)).1 = l v) :
    let L := fun v i => (A v).label (x v i)
    let T := fun v i => (A v).label (t v (x v i))
    let lab := fun (_ : ℕ) i p => squarefreeUnit (L (w p) i).2
    ∀ e k i, i ∈ patternRow s lab e k ↔ harmonicOriginal E l (squarefreeSigns w σ e)
      (fun _ => none) (fun _ => none) adm L T k i := by
  intro L T lab e k i
  rw [patternRow,mem_filter,base]
  simp only [harmonicOriginal,harmonicPrescribe,reduceCtorEq,false_implies,
    implies_true,and_true,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun lc => Iff.symm ?_
  have inj : Function.Injective w := fun a b h => Subtype.ext
    (harmonic_rat_support_inj N D (mem_union_right _ a.property) (mem_union_right _ b.property) h)
  have inside (p : ↥S) : w p ∈ E := by
    rw [harmonic_rat_support N D hN hD]
    exact mem_image.mpr ⟨p,mem_union_right _ p.property,rfl⟩
  refine squarefree_pattern_iff E w inj inside σ (fun v => (T v i).2) e ?_ (lab k i) ?_
  · intro v hv out
    rw [harmonic_rat_support N D hN hD] at hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    have prime := harmonic_rat_support_prime N D p hp
    have hd : p ∈ B := (mem_union.mp hp).resolve_right fun h => out ⟨⟨p,h⟩,rfl⟩
    letI : Fact p.Prime := ⟨prime⟩
    letI : NeZero (rationalModulus D p) :=
      ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ prime.ne_zero⟩
    have small : ((A (W p)).label (x (W p) i)).1 ≤ 1 := by
      rw [lc]
      rw [(harmonic_rat_place p prime).2]
      by_cases h : p ∣ N
      · exact (Nat.factorization_eq_one_of_squarefree hN prime h).le
      exact (Nat.factorization_eq_zero_of_not_dvd h).le.trans (Nat.zero_le _)
    let a := fun v => x v i
    let b := fun v => t v (a v)
    obtain ⟨_,sign,_⟩ := harmonic_gauss_actual_scalar M A a b hD hd (V (W p) _) (by
      intro m z
      rw [← RingHom.map_det]
      exact ram p hd _ m z) (irr _) small
    have eig : harmonicAxisW M A b (W p) =
        (labelSign (T (W p) i).2:ℂ) • harmonicAxisNew M A b (W p) :=
      ((A (W p)).family.fricke _).eigen
    rw [harmonic_padic_minus_one] at sign
    have eq := smul_left_injective ℂ (harmonic_axis_new_nonzero M A b (W p)) (eig.symm.trans sign)
    apply (squarefree_label _ _).mp
    rw [hb p hd]
    exact_mod_cast eq
  intro p
  have hn := (harmonic_rat_place p.val (Nat.prime_of_mem_primeFactors (mem_filter.mp p.property).1)).2
  have hd : ¬ (harmonicRatNorm (w p):ℤ) ∣ D := by rw [hn]; exact (mem_filter.mp p.property).2
  obtain ⟨_,sign,_⟩ := harmonic_unramified_kronecker D hD (w p) hd (M _) (A _)
    (x (w p) i) _ (V _ _) (un _ hd _)
  dsimp only at sign
  have lev : N.factorization (harmonicRatNorm (W p.val)) = 1 := harmonic_rat_level N D hN p.val p.property
  rw [lc,lev,pow_one,hn,← hs _ p.property] at sign
  apply (squarefree_label _ _).mp
  have eq : labelSign (L (w p) i).2 = ((lab k i p:ℤ):ℝ) := by
    apply (squarefree_label _ _).mpr
    change _ = squarefreeBool (squarefreeUnit _)
    cases (L (w p) i).2 <;> decide
  rw [Units.val_mul,Int.cast_mul,← eq]
  exact_mod_cast sign

include hN hD hb hs in
theorem harmonic_pattern_positive_iff (e : ↥S → ℤˣ) (n : ℕ) :
    (-1:ℝ)^(n+1) * (∏ v ∈ E, labelSign (squarefreeSigns w σ e v)) = 1 ↔
    (-1:ℤ)^(n+1) * (Int.sign D * rationalKronecker D (∏ p ∈ S, p) *
      ((∏ p, e p : ℤˣ):ℤ)) = 1 := by
  obtain ⟨τ,hb',hs',phase⟩ := harmonic_pattern_phases N D hN hD
  have eq (v) (hv : v ∈ E) : σ v = τ v := by
    rw [harmonic_rat_support N D hN hD] at hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    apply Units.ext
    rcases mem_union.mp hp with h|h
    · exact (hb _ h).trans (hb' _ h).symm
    exact (hs _ h).trans (hs' _ h).symm
  let m := (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)
  have hm : (∏ v ∈ E, labelSign (squarefreeSigns w σ e v)) =
      m (∏ v ∈ E, squarefreeUnit (squarefreeSigns w τ e v)) := by
    rw [map_prod]
    refine prod_congr rfl fun v hv => ?_
    simp only [squarefreeSigns,eq v hv,squarefree_unit_bool]
    exact (squarefree_label _ _).mpr rfl
  rw [hm]
  change (-1:ℝ)^(n+1) * (((∏ v ∈ E, squarefreeUnit (squarefreeSigns w τ e v) : ℤˣ):ℤ):ℝ) = 1 ↔ _
  rw [(phase e).2]
  norm_cast

end QuadraticTwists.Hilbert.Hecke
