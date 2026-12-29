import HilbertTTOrbitReindex

/-! §27, v1 lines 6124–6146. Nonvanishing of the regular finite
orbital product forces both shifted coordinates into the same
fractional lattice. The denominator precedes all dyadic choices. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal MeasureTheory IsDedekindDomain
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "D" => (Ideal (𝓞 F))⁰
local notation "R" => 𝓞 F
local notation "Reg" => {t : F // t ≠ 0 ∧ t ≠ 1}
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 150000

variable (S : Set (Ideal (𝓞 F))) (X : ℝ)

theorem tt_shift_factor_bound (r : Places S X → ℕ) (x : F) (A : P → ℤ)
    (hv : ∀ w, Valued.v (ttEmb w x) = ttVal (A w))
    (hn : ttShiftFactor r (fun j => A (goodPlace j)) ≠ 0) (j : Places S X) :
    goodPlace j x ≤ normP j ^ r j := by
  unfold ttShiftFactor at hn
  have hp := prod_ne_zero_iff.mp hn j (mem_univ _)
  have he : ((r j:ℤ)+A (goodPlace j)+1).toNat ≠ 0 := Nat.cast_ne_zero.mp hp
  have h := tt_place_bound (goodPlace j) x _ (r j) (hv _) (by omega)
  rw [goodPlace,FinitePlace.maximalIdeal_mk] at h
  exact h

theorem tt_omitted_factor_bound (x : F) (hx : x ≠ 0) (A : P → ℤ)
    (hv : ∀ w, Valued.v (ttEmb w x) = ttVal (A w))
    (hn : (∏ᶠ w, ttOmittedShift S X A w) ≠ 0) (w : P) (hw : ttOmitted S X w) :
    w x ≤ 1 := by
  have he : (A w+1).toNat ≠ 0 := by
    intro hz
    exact hn (finprod_eq_zero _ w (by simp [ttOmittedShift,hw,hz])
      (tt_omitted_finite S X x hx A (fun v _ => hv v)))
  simpa using tt_place_bound w x _ 0 (hv w) (by omega)

variable (E : Finset (FinitePlace F)) (f : LocalTests F)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)

theorem tt_orbit_bad_hits (t : Reg) (hn : ttOrbitBad E f ν t ≠ 0) (w : P) (hw : w ∈ E) :
    ttHits w f t.val := by
  unfold ttOrbitBad at hn
  have hi := prod_ne_zero_iff.mp hn (⟨w,hw⟩ : E) (mem_univ _)
  by_contra hh
  apply hi
  have ht : ttEmb w t.val ≠ 1 :=
    fun he => t.property.2 ((ttEmb w).injective (he.trans (map_one _).symm))
  have hz : ttRegularValue w (f.test w) (ttEmb w t.val) ht = 0 := by
    funext p
    by_contra h
    exact hh ⟨p.1,p.2,⟨ttRegularMatrix (ttEmb w t.val) p, by
      rw [ttRegularMatrix_det]
      exact mul_ne_zero (mul_ne_zero p.1.ne_zero p.2.ne_zero) (sub_ne_zero.mpr ht.symm)⟩,rfl,h⟩
  change (∫ x, ttRegularValue w (f.test w) (ttEmb w t.val) ht x ∂(ν w).prod (ν w)) = 0
  rw [hz]
  simp

variable [∀ w, (ν w).IsHaarMeasure] (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
include mass in
theorem tt_orbit_good_bounds (m : D) (hm : (Ideal.absNorm m.val:ℝ) ≤ X)
    (t : Reg) (hn : ttOrbitGood X S ν m t ≠ 0) :
    let u := t.val/(1-t.val)
    ∀ x ∈ ({u,1+u} : Set F),
      (∀ j : Places S X, goodPlace j x ≤ normP j ^ heckeExponents m.val j) ∧
      (∀ w : P, ttOmitted S X w → w x ≤ 1) := by
  intro u
  have hd := sub_ne_zero.mpr t.property.2.symm
  have hu : u ≠ 0 := div_ne_zero t.property.1 hd
  have hy : 1+u ≠ 0 := by
    rw [show 1+u = (1-t.val)⁻¹ by unfold u; field_simp]
    exact inv_ne_zero hd
  let A := fun w : P => FractionalIdeal.count F w.maximalIdeal (spanSingleton R⁰ u)
  let B := fun w : P => FractionalIdeal.count F w.maximalIdeal (spanSingleton R⁰ (1+u))
  have ha (w : P) : Valued.v (ttEmb w u) = ttVal (A w) := tt_principal_val w _ hu
  have hb (w : P) : Valued.v (ttEmb w (1+u : F)) = ttVal (B w) := tt_principal_val w _ hy
  rw [ttOrbitGood,tt_good_product ν mass t.val t.property.2 (heckeExponents (S:=S) (K:=X) m.val)
      (fun j => A (goodPlace j)) (fun j => B (goodPlace j))
      (fun j => ha (goodPlace j)) (fun j => hb (goodPlace j)),
    tt_omitted_product S X ν mass m.val (nonZeroDivisors.coe_ne_zero m) hm t.val
      t.property.1 t.property.2 A B (fun w _ => ha w) (fun w _ => hb w)] at hn
  have hi := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have ho := right_ne_zero_of_mul hn
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact ⟨tt_shift_factor_bound S X _ _ A ha (left_ne_zero_of_mul hi),
      tt_omitted_factor_bound S X _ hu A ha (left_ne_zero_of_mul ho)⟩
  exact ⟨tt_shift_factor_bound S X _ _ B hb (right_ne_zero_of_mul hi),
    tt_omitted_factor_bound S X _ hy B hb (right_ne_zero_of_mul ho)⟩

variable [IsTotallyReal F]

theorem tt_orbit_lattice :
    ∃ (H : Finset (Ideal R)) (B : ℝ) (C : D → Ideal R) (α : D → F) (L : Ideal R),
      1 ≤ B ∧ L ≠ 0 ∧ (∀ c ∈ H, c ≠ 0) ∧ (∀ m, C m ∈ H) ∧
      (∀ m, spanSingleton R⁰ (α m) = (↑(C m * m.val):J)) ∧
      ∀ (c : Ideal R) (T X : ℝ), 1 ≤ T →
      (∀ m, ttInBlock C c E T X m → ∀ v : V,
        let Y := T ^ (1 / (Fintype.card V : ℝ))
        Y/B ≤ a₀ (α m) v ∧ a₀ (α m) v ≤ B*Y) ∧
      ∀ (S : Set (Ideal R)) (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure],
      (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
      (∀ w : P, w.maximalIdeal.asIdeal ∈ S → w ∈ E) →
      ∀ (m : {m : D // ttInBlock C c E T X m}) (t : Reg),
        ttOrbitGood X S ν m.val t * ttOrbitBad E f ν t ≠ 0 →
        let x := ttOrbitPair (α m.val) t
        x.1 ∈ groupOf ((1:J)/(L:J)) ∧ x.2 ∈ groupOf ((1:J)/(L:J)) := by
  let W := E.image FinitePlace.maximalIdeal
  obtain ⟨H,B,C,α,L,hB,hL,hH,h⟩ := tt_narrow_shift F f W
  refine ⟨H,B,C,α,L,hB,hL,hH,fun m => (h m).1,fun m => (h m).2.1,?_⟩
  intro c T X ht
  constructor
  · intro m hm
    exact ((h m).2.2 T X ht hm.2.1 hm.2.2.1 hm.2.2.2.1).1
  intro S ν hν mass hS m t hn
  obtain ⟨_,hl,hu,hx,hcop⟩ := m.property
  have hb := tt_orbit_good_bounds S X ν mass m.val hx t (left_ne_zero_of_mul hn)
  have he (v) (hv : v ∈ W) : ttHits (FinitePlace.mk v) f t.val := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [FinitePlace.mk_maximalIdeal]
    exact tt_orbit_bad_hits E f ν t (right_ne_zero_of_mul hn) w hw
  have ho (v : HeightOneSpectrum R) (hv : v ∉ W)
      (hvg : ∀ j : Places S X, goodPrime j ≠ v) : ttOmitted S X (FinitePlace.mk v) := by
    constructor
    · intro hs
      exact hv (mem_image.mpr ⟨_,hS _ hs,FinitePlace.maximalIdeal_mk v⟩)
    · intro hg
      obtain ⟨j,_,hj⟩ := mem_image.mp hg
      exact hvg j (FinitePlace.mk_eq_iff.mp hj)
  obtain ⟨_,_,hz,hy,_⟩ := ((h m.val).2.2 T X ht hl hu hx).2 S ν mass
    (fun w hw => hcop w (hS w hw)) t.val t.property.1 t.property.2
    (fun x hx => (hb x hx).1) he (fun v hv hg x hx => (hb x hx).2 _ (ho v hv hg))
  exact ⟨hz,hy⟩

end QuadraticTwists.Hilbert.Hecke
