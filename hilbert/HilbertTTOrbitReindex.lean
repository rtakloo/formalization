import HilbertTTFullRegularTail

/-! §27, v1 lines 6124–6146 and 6196–6215. Fix the representative
and one generator per ideal as in tt_dyadic_selection. The regular
parameter excludes both singular values. No sum over units occurs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal MeasureTheory
open scoped Classical nonZeroDivisors ENNReal
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "D" => (Ideal (𝓞 F))⁰
local notation "R" => 𝓞 F
local notation "Reg" => {t : F // t ≠ 0 ∧ t ≠ 1}
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 150000

def ttOrbitPair (a : F) (t : Reg) : F × F :=
  let u := t.val / (1-t.val)
  (-a*u,a*(1+u))

theorem tt_orbit_coordinates {a : F} (ha : a ≠ 0) (t : Reg) :
    let x := ttOrbitPair a t
    x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1+x.2 = a ∧ -x.1/x.2 = t.val := by
  have hd := sub_ne_zero.mpr t.property.2.symm
  have he : 1+t.val/(1-t.val) = 1/(1-t.val) := by field_simp
  have hy := mul_ne_zero ha (div_ne_zero one_ne_zero hd)
  simp only [ttOrbitPair,he]
  refine ⟨mul_ne_zero (neg_ne_zero.mpr ha) (div_ne_zero t.property.1 hd),hy,?_,?_⟩
  · field_simp
    ring
  apply (div_eq_iff hy).mpr
  ring

theorem tt_orbit_inverse (z y : F) (hz : z ≠ 0) (hy : y ≠ 0) (ha : z+y ≠ 0) :
    ∃ t : Reg, ttOrbitPair (z+y) t = (z,y) := by
  have ht : -z/y ≠ 1 := by
    intro e
    have he := (div_eq_iff hy).mp e
    rw [one_mul] at he
    exact ha (by rw [← he,add_neg_cancel])
  refine ⟨⟨-z/y,div_ne_zero (neg_ne_zero.mpr hz) hy,ht⟩,?_⟩
  have he : 1 - -z/y = (z+y)/y := by field_simp; ring
  simp only [ttOrbitPair,he,div_div_div_cancel_right₀ hy]
  apply Prod.ext
  · dsimp
    field_simp
    ring
  · dsimp
    field_simp

variable [NumberField F]
variable (C : (Ideal (𝓞 F))⁰ → Ideal (𝓞 F)) (α : (Ideal (𝓞 F))⁰ → F) (c : Ideal (𝓞 F))
    (E : Finset (FinitePlace F)) (T X : ℝ)
local notation "Block" => {m : D // ttInBlock C c E T X m}

theorem tt_block_gen_ne (hc : c ≠ 0)
    (hg : ∀ m : D, spanSingleton R⁰ (α m) = (↑(C m * m.val):J)) (m : Block) :
    α m.val ≠ 0 := by
  apply (spanSingleton_ne_zero_iff (S:=R⁰)).mp
  rw [hg,m.property.1]
  exact coeIdeal_ne_zero.mpr (mul_ne_zero hc (nonZeroDivisors.coe_ne_zero m.val))

theorem tt_orbit_injective (hc : c ≠ 0)
    (hg : ∀ m : D, spanSingleton R⁰ (α m) = (↑(C m * m.val):J)) :
    Function.Injective (fun p : Block × Reg => ttOrbitPair (α p.1.val) p.2) := by
  rintro ⟨m,t⟩ ⟨n,s⟩ he
  obtain ⟨_,_,hm,ht⟩ := tt_orbit_coordinates (tt_block_gen_ne C α c E T X hc hg m) t
  obtain ⟨_,_,hn,hs⟩ := tt_orbit_coordinates (tt_block_gen_ne C α c E T X hc hg n) s
  change ttOrbitPair (α m.val) t = ttOrbitPair (α n.val) s at he
  rw [he] at hm ht
  exact Prod.ext (Subtype.ext (tt_generator_inj C α c hc hg m.property.1 n.property.1
    (hm.symm.trans hn))) (Subtype.ext (ht.symm.trans hs))

def ttOrbitSupport (I : J) (x : F × F) : Prop :=
  x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
    ∃ m, ttInBlock C c E T X m ∧ α m = x.1+x.2

theorem tt_orbit_reindex (hc : c ≠ 0)
    (hg : ∀ m : D, spanSingleton R⁰ (α m) = (↑(C m * m.val):J))
    (I : J) (g : F × F → ℂ) (hs : Summable (fun x => ‖g x‖))
    (hz : ∀ x, g x ≠ 0 → ttOrbitSupport C α c E T X I x) :
    let b := fun p : Block × Reg => g (ttOrbitPair (α p.1.val) p.2)
    Summable (fun p => ‖b p‖) ∧ Summable b ∧
    (∑' m : Block, ∑' t : Reg, b (m,t)) = ∑' x, g x ∧
    (∑' t : Reg, ∑' m : Block, b (m,t)) = ∑' x, g x ∧
    (∑' m : Block, ∑' t : Reg, ‖b (m,t)‖) = ∑' x, ‖g x‖ := by
  intro b
  let e := fun p : Block × Reg => ttOrbitPair (α p.1.val) p.2
  have hi : Function.Injective e := tt_orbit_injective C α c E T X hc hg
  have ha : Summable (fun p => ‖b p‖) := hs.comp_injective hi
  have hb : Summable b := ha.of_norm
  have hr : Function.support g ⊆ Set.range e := by
    rintro ⟨z,y⟩ hx
    obtain ⟨_,_,hz0,hy0,m,hm,he⟩ := hz _ hx
    change α m = z+y at he
    have hn : z+y ≠ 0 := he ▸ tt_block_gen_ne C α c E T X hc hg ⟨m,hm⟩
    obtain ⟨t,ht⟩ := tt_orbit_inverse z y hz0 hy0 hn
    refine ⟨(⟨m,hm⟩,t),?_⟩
    change ttOrbitPair (α m) t = _
    rw [he,ht]
  have hsum : (∑' p, b p) = ∑' x, g x := hi.tsum_eq hr
  refine ⟨ha,hb,hb.tsum_prod.symm.trans hsum,?_,ha.tsum_prod.symm.trans ?_⟩
  · exact (Summable.tsum_comm (f:=fun m t => b (m,t)) hb).trans (hb.tsum_prod.symm.trans hsum)
  exact hi.tsum_eq (f:=fun x => ‖g x‖) (fun x hx => hr (norm_ne_zero_iff.mp hx))

variable (S : Set (Ideal (𝓞 F))) (μ : Measure ℝˣ)
    (f : LocalTests F) (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
    [∀ w, (ν w).IsHaarMeasure] (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)

def ttOrbitGood (m : D) (t : Reg) : ℂ :=
  (∏ j : Places S X, ttGoodIntegral (goodPlace j) (ν (goodPlace j)) t.val
    (heckeExponents m.val j)) *
  (∏ᶠ w : FinitePlace F, if ttOmitted S X w then
    ttGoodIntegral w (ν w) t.val (localExponent m.val w) else 1)

def ttOrbitBad (t : Reg) : ℂ :=
  ∏ w : E, ∫ x, ttRegularValue w.val (f.test w.val) (ttEmb w.val t.val)
    (fun he => t.property.2 ((ttEmb w.val).injective (he.trans (map_one _).symm))) x
    ∂(ν w.val).prod (ν w.val)

omit [∀ w, (ν w).IsHaarMeasure] in
theorem tt_orbit_bad_pair (z y : F) (t : Reg) (hr : -z/y = t.val) :
    ttStrataValue E f (fun w => ν w.val) z y = ttOrbitBad E f ν t := by
  rcases t with ⟨t,ht⟩
  change -z/y = t at hr
  subst t
  rw [ttStrataValue,dif_pos ht.2]
  rfl

variable [IsTotallyReal F]

def ttOrbitWeighted (h : V → ℕ) (U : D → ℂ) (m : D) (t : Reg) : ℂ :=
  (↑‖U m‖ / U m) * Complex.ofReal ((Ideal.absNorm m.val:ℝ)^(-(1:ℝ)/2)) *
    (ttOrbitGood X S ν m t * ttOrbitBad E f ν t * ttRegularReal μ h t.val)

include mass in
theorem tt_orbit_weight (hc : c ≠ 0) (ht : 1 ≤ T)
    (hg : ∀ m : D, spanSingleton R⁰ (α m) = (↑(C m * m.val):J))
    (hS : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∈ S → w ∈ E)
    (h : V → ℕ) (U : D → ℂ) (A : F → ℂ) (m : Block) (t : Reg)
    (hA : A (α m.val) = ttDualWeight T m.val (U m.val)) :
    let u := fun x : F × F => A (x.1+x.2) * ttStrataValue E f (fun w => ν w.val) x.1 x.2
    ttRegularWeighted S c μ h T u (ttOrbitPair (α m.val) t) =
      ttOrbitWeighted E X S μ f ν h U m.val t := by
  intro u
  obtain ⟨_,_,hs,hr⟩ := tt_orbit_coordinates (tt_block_gen_ne C α c E T X hc hg m) t
  obtain ⟨hm,hl,_,hx,ho⟩ := m.property
  have he := tt_divisor_product S X ν mass m.val.val c hc (ht.trans hl) hx
    (fun w hw => ho w (hS w hw)) (α m.val) (by rw [hg,hm]) t.val t.property.1 t.property.2
  let x := ttOrbitPair (α m.val) t
  have hb := tt_orbit_bad_pair E f ν x.1 x.2 t hr
  have hn := ht.trans hl
  let N : ℝ := Ideal.absNorm m.val.val
  have hn0 : 0 < N := zero_lt_one.trans_le hn
  have ht0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le ht).ne'
  have hp : Complex.ofReal (N^(-(1:ℝ)/2)) * Complex.ofReal (N^(-(1:ℝ)/2)) = (↑N:ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul,← Real.rpow_add hn0,show -(1:ℝ)/2 + -1/2 = -1 by norm_num,
      Real.rpow_neg_one,Complex.ofReal_inv]
  unfold ttRegularWeighted
  dsimp only [u]
  rw [hs,hA,hb,hr,ttOrbitWeighted,ttOrbitGood,he,ttDualWeight,Complex.ofReal_div]
  change ((↑T / (↑N:ℂ) * (↑‖U m.val‖ / U m.val)) * ttOrbitBad E f ν t) *
    (_ * _ * ttRegularReal μ h t.val) / ↑T = _
  rw [show ∀ q r : ℂ, ((↑T:ℂ)/↑N * q) * r = ↑T * ((↑N:ℂ)⁻¹ * q * r) by
    intro q r; ring, mul_assoc (↑T:ℂ),mul_div_cancel_left₀ _ ht0]
  simp only [ttOrbitPair,Complex.ofReal_inv]
  rw [← hp]
  unfold N
  ring

variable [μ.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
include mass hm

theorem tt_regular_orbit_block (L : Ideal R) (H : ℝ) (hc : c ≠ 0) (hl : L ≠ 0) (hH : 1 ≤ H)
    (hg : ∀ m : D, spanSingleton R⁰ (α m) = (↑(C m * m.val):J))
    (hS : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∈ S → w ∈ E) :
    let I := (1:J)/(L:J)
    ∃ M : ℝ, 0 < M ∧ ∀ (T X : ℝ) (h : V → ℕ), 1 ≤ T → (∀ v, 2 ≤ h v) →
    let Y := T^(1/(d:ℝ))
    let K := ∏ v, 2*(h v:ℝ)
    let B := {m : D // ttInBlock C c E T X m}
    T ≤ K^(2/3:ℝ) →
    (∀ m, ttInBlock C c E T X m → ∀ v, Y/H ≤ a₀ (α m) v ∧ a₀ (α m) v ≤ H*Y) →
    (∀ (m : B) (t : Reg), ttOrbitGood X S ν m.val t * ttOrbitBad E f ν t ≠ 0 →
      let x := ttOrbitPair (α m.val) t
      x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I) →
    ∃ r : Finset (F × F), (∀ x, x ∈ r ↔ ttOrbitSupport C α c E T X I x ∧
      2^(ttPartitionKey T x).1 ≤ K^6) ∧
    ∀ U : D → ℂ, ∃ A : F → ℂ, (∀ x, ‖A x‖ ≤ 1) ∧
      (∀ m, ttInBlock C c E T X m → A (α m) = ttDualWeight T m (U m)) ∧
      let u := fun x : F × F => A (x.1+x.2) * ttStrataValue E f (fun w => ν w.val) x.1 x.2
      let g := (setOf (ttOrbitSupport C α c E T X I)).indicator (ttRegularWeighted S c μ h T u)
      let b := fun p : B × Reg => ttOrbitWeighted E X S μ f ν h U p.1.val p.2
      Summable (fun p => ‖b p‖) ∧ Summable b ∧
      (∑' m : B, ∑' t : Reg, b (m,t)) = ∑' x, g x ∧
      (∑' t : Reg, ∑' m : B, b (m,t)) = ∑' x, g x ∧
      (∑' m : B, ∑' t : Reg, ‖b (m,t)‖) ≤ M*K ∧
      ‖(∑' m : B, ∑' t : Reg, b (m,t)) - ∑ x ∈ r, g x‖ ≤ M/K := by
  intro I
  obtain ⟨M,hM,hfull⟩ := tt_dual_regular_tail μ hm E f (fun w => ν w.val)
    (fun w => mass w.val) S c L hc hl H hH
  refine ⟨M,hM,?_⟩
  intro T X h ht hh Y K B htk ha hs
  obtain ⟨r,hr,hu⟩ := hfull T X h ht hh htk C α hg ha
  refine ⟨r,hr,?_⟩
  intro U
  obtain ⟨A,hA,_,hdual,_,habs,_,hb,_,htail⟩ := hu U
  refine ⟨A,hA,hdual,?_⟩
  intro u g b
  have he : b = fun p : B × Reg => g (ttOrbitPair (α p.1.val) p.2) := by
    funext p
    let x := ttOrbitPair (α p.1.val) p.2
    have hw : ttRegularWeighted S c μ h T u x = b p :=
      tt_orbit_weight C α c E T X S μ f ν mass hc ht hg hS h U A p.1 p.2
        (hdual _ p.1.property)
    by_cases hx : ttOrbitSupport C α c E T X I x
    · exact hw.symm.trans (Set.indicator_of_mem
        (show x ∈ setOf (ttOrbitSupport C α c E T X I) from hx) _).symm
    have hz : ttOrbitGood X S ν p.1.val p.2 * ttOrbitBad E f ν p.2 = 0 := by
      by_contra hn
      obtain ⟨hz,hy⟩ := hs p.1 p.2 hn
      obtain ⟨hz0,hy0,he,_⟩ := tt_orbit_coordinates
        (tt_block_gen_ne C α c E T X hc hg p.1) p.2
      exact hx ⟨hz,hy,hz0,hy0,p.1.val,p.1.property,he.symm⟩
    have hzero : g x = 0 := Set.indicator_of_not_mem
      (show x ∉ setOf (ttOrbitSupport C α c E T X I) from hx) _
    change b p = g x
    rw [hzero]
    simp only [b,ttOrbitWeighted,hz,zero_mul,mul_zero]
  rw [he]
  obtain ⟨h1,h2,h3,h4,h5⟩ := tt_orbit_reindex C α c E T X hc hg I g habs
    (fun x hx => by
      by_contra hn
      exact hx (Set.indicator_of_not_mem (show x ∉ setOf (ttOrbitSupport C α c E T X I) from hn) _))
  exact ⟨h1,h2,h3,h4,h5.trans_le hb,(congrArg (fun z : ℂ => ‖z - ∑ x ∈ r, g x‖) h3).trans_le htail⟩

end QuadraticTwists.Hilbert.Hecke
