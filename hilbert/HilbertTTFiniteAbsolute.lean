import HilbertTTQuarterRegular
import HilbertTTAbsoluteBox
import HilbertTTExceptionalMass

/-! §26, v1 lines 5796–5813. Absorb the finite family of determinant shells at
each exceptional place into one integral ideal b. The same two divisor
products bound the integral of the norm at these places and force both
shifted arguments into (bm)⁻¹. The good places are evaluated before
taking norms, using their nonnegative spherical integrands. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation FractionalIdeal MeasureTheory Real
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 150000
variable {F : Type} [Field F] [NumberField F]
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "D" => (Ideal (𝓞 F))⁰
local notation "R" => 𝓞 F
local notation "N" => Ideal.absNorm
local notation "Reg" => {t : F // t ≠ 0 ∧ t ≠ 1}
local notation "cnt" => FractionalIdeal.count

def ttLocalDiv (I : J) (w : P) : ℝ := ((cnt F w.maximalIdeal I + 1).toNat : ℝ)

theorem tt_div_finite (S : Set (Ideal R)) (I : J) :
    (Function.mulSupport (fun w : P => if w.maximalIdeal.asIdeal ∈ S then (1:ℂ)
      else ((cnt F w.maximalIdeal I + 1).toNat : ℂ))).Finite := by
  have h := FractionalIdeal.finite_factors I
  rw [Filter.eventually_cofinite] at h
  have h' := h.preimage (FinitePlace.equivHeightOneSpectrum (K:=F)).injective.injOn
  apply h'.subset
  intro w hw
  change ¬ cnt F w.maximalIdeal I = 0
  intro hz
  apply hw
  simp [hz]

theorem tt_div_integral (I : J) (hi : I ≠ 0) (hn : ttDivisorAway ∅ I ≠ 0) :
    I ≤ 1 := by
  have hh (v : IsDedekindDomain.HeightOneSpectrum R) : 0 ≤ cnt F v I := by
    by_contra! h
    have hz : (cnt F v I + 1).toNat = 0 := by omega
    apply hn
    exact finprod_eq_zero _ (FinitePlace.mk v) (by simp only [FinitePlace.maximalIdeal_mk,hz]; simp) (tt_div_finite ∅ I)
  conv_lhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hi]
  apply finprod_induction (fun z : J => z ≤ 1) le_rfl
  · intro x y hx hy
    exact (FractionalIdeal.mul_le_mul_left hy x).trans (by simpa using hx)
  intro v
  rw [← Int.toNat_of_nonneg (hh v), zpow_natCast, ← coeIdeal_pow]
  exact coeIdeal_le_one

theorem tt_absorb_places (S : Set (Ideal R)) (E : Finset P)
    (he : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (I L : J) (hl : L ≠ 0) (hle : L ≤ I)
    (hs : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → w ∈ E) :
    ‖ttDivisorAway S I‖ * (∏ w ∈ E, ttLocalDiv L w) ≤ ‖ttDivisorAway ∅ L‖ := by
  let a := fun w : P => if w.maximalIdeal.asIdeal ∈ S then (1:ℂ)
      else ((cnt F w.maximalIdeal I + 1).toNat : ℂ)
  let g := fun (T : Set (Ideal R)) (w : P) => if w.maximalIdeal.asIdeal ∈ T then (1:ℂ)
      else ((cnt F w.maximalIdeal L + 1).toNat : ℂ)
  let b := g ∅
  let s := (tt_div_finite S I).toFinset ∪ (tt_div_finite ∅ L).toFinset ∪ E
  have ha : Function.mulSupport a ⊆ (s : Set P) := by
    intro w hw
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ((Set.Finite.mem_toFinset _).mpr hw))))
  have hb : Function.mulSupport b ⊆ (s : Set P) := by
    intro w hw
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ((Set.Finite.mem_toFinset _).mpr hw))))
  have ht : E ⊆ s := subset_union_right
  change ‖∏ᶠ w, a w‖ * _ ≤ ‖∏ᶠ w, b w‖
  rw [finprod_eq_prod_of_mulSupport_subset _ ha,finprod_eq_prod_of_mulSupport_subset _ hb,
    norm_prod,norm_prod, ← prod_sdiff ht, ← prod_sdiff ht (f:=fun w => ‖b w‖)]
  have ha1 : (∏ w ∈ E, ‖a w‖) = 1 := prod_eq_one fun w hw => by simp [a,he w hw]
  have hb1 : (∏ w ∈ E, ‖b w‖) = ∏ w ∈ E, ttLocalDiv L w := by simp [b,g,ttLocalDiv]
  rw [ha1,mul_one,hb1]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun w _ => by unfold ttLocalDiv; positivity)
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun w hw => ?_
  have h : w.maximalIdeal.asIdeal ∉ S := fun h => (mem_sdiff.mp hw).2 (hs w h)
  have hc := count_mono F w.maximalIdeal hl hle
  simp [a,b,g,h]
  omega

theorem tt_good_fractional (S : Set (Ideal R))
    (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (X : ℝ) (m : D) (hx : (N m.val:ℝ) ≤ X)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ m.val)
    (t : Reg) :
    let u := t.val/(1-t.val)
    ttOrbitGood X S ν m t =
      ttDivisorAway S ((m.val:J) * spanSingleton R⁰ u) *
      ttDivisorAway S ((m.val:J) * spanSingleton R⁰ (1+u)) *
      Complex.ofReal ((N m.val:ℝ)^(-(1:ℝ)/2)) := by
  intro u
  have hi := nonZeroDivisors.coe_ne_zero m
  have hl : 1 ≤ (N m.val:ℝ) :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi))
  have hd := sub_ne_zero.mpr t.property.2.symm
  have hu : u ≠ 0 := div_ne_zero t.property.1 hd
  have hy : 1+u ≠ 0 := by
    rw [show 1+u = (1-t.val)⁻¹ by unfold u; field_simp]
    exact inv_ne_zero hd
  let A := fun w : P => cnt F w.maximalIdeal (spanSingleton R⁰ u)
  let B := fun w : P => cnt F w.maximalIdeal (spanSingleton R⁰ (1+u))
  have hc (x : F) (h : x ≠ 0) (w : P) :
      cnt F w.maximalIdeal ((m.val:J) * spanSingleton R⁰ x) =
      (localExponent m.val w:ℤ) + cnt F w.maximalIdeal (spanSingleton R⁰ x) := by
    rw [count_mul F _ (coeIdeal_ne_zero.mpr hi) (spanSingleton_ne_zero_iff.mpr h),
      count_coe F _ hi]
    rfl
  rw [ttOrbitGood,tt_divisor_split S X _ hi hx _ A (hc u hu)
        (tt_omitted_finite S X _ hu A (fun w _ => tt_principal_val w u hu)),
      tt_divisor_split S X _ hi hx _ B (hc _ hy)
        (tt_omitted_finite S X _ hy B (fun w _ => tt_principal_val w _ hy)),
      tt_good_ideal_product ν mass _ t.property.2 m.val hl hx cop (fun j => A (goodPlace j))
        (fun j => B (goodPlace j)) (fun j => tt_principal_val _ u hu)
        (fun j => tt_principal_val _ _ hy),
      tt_omitted_product S X ν mass _ hi hx _ t.property.1 t.property.2 A B
        (fun w _ => tt_principal_val w u hu) (fun w _ => tt_principal_val w _ hy)]
  ring

variable (E : Finset (FinitePlace F)) (f : LocalTests F)

def ttBadAbsAt (ν : ∀ w : P, Measure (fieldAt w)ˣ) (t : Reg) (w : P) : ℝ :=
  ∫ x, ‖ttRegularValue w (f.test w) (ttEmb w t.val)
    (fun he => t.property.2 ((ttEmb w).injective (he.trans (map_one _).symm))) x‖
    ∂((ν w).prod (ν w))

def ttBadAbs (ν : ∀ w : P, Measure (fieldAt w)ˣ) (t : Reg) : ℝ :=
  ∏ w ∈ E, ttBadAbsAt f ν t w

theorem tt_bad_abs_norm (ν : ∀ w : P, Measure (fieldAt w)ˣ) (t : Reg) :
    ‖ttOrbitBad E f ν t‖ ≤ ttBadAbs E f ν t := by
  unfold ttOrbitBad ttBadAbs
  rw [norm_prod, ← prod_attach E]
  refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro w _
  unfold ttBadAbsAt
  exact norm_integral_le_integral_norm _

theorem tt_bad_abs_divisors :
    ∃ (b : Ideal R) (C : ℝ), b ≠ 0 ∧ 0 ≤ C ∧
      ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure],
      (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
      ∀ (m : D) (t : Reg),
      let u := t.val/(1-t.val)
      let L := fun x : F => (↑(b*m.val):J) * spanSingleton R⁰ x
      ttBadAbs E f ν t ≤ C * (∏ w ∈ E, ttLocalDiv (L u) w) *
        (∏ w ∈ E, ttLocalDiv (L (1+u)) w) := by
  choose H B hB hH using fun w : P => tt_exceptional_mass w _ (f.cont w) (f.compact w)
  let b := ∏ w ∈ E, w.maximalIdeal.asIdeal ^ (H w).sup id
  have hb : b ≠ 0 := prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.maximalIdeal.ne_bot
  refine ⟨b,∏ w ∈ E, B w * (H w).card,hb,prod_nonneg (fun w _ =>
    mul_nonneg (hB w) (Nat.cast_nonneg _)),?_⟩
  intro ν hν mass m t u L
  have hd := sub_ne_zero.mpr t.property.2.symm
  have hu : u ≠ 0 := div_ne_zero t.property.1 hd
  have hy : 1+u ≠ 0 := by
    rw [show 1+u = (1-t.val)⁻¹ by unfold u; field_simp]
    exact inv_ne_zero hd
  have hi := mul_ne_zero hb (nonZeroDivisors.coe_ne_zero m)
  unfold ttBadAbs
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod (fun w _ => ?_) ?_
  · unfold ttBadAbsAt
    exact integral_nonneg fun _ => norm_nonneg _
  intro w hw
  let A := fun x : F => cnt F w.maximalIdeal (spanSingleton R⁰ x)
  let e := ttEmb w
  have ht : e t.val ≠ 1 := fun he => t.property.2 (e.injective (he.trans (map_one _).symm))
  have h₁ := tt_principal_val w u hu
  have h₂ := tt_principal_val w (1+u) hy
  have h := hH w (ν w) (mass w) (e t.val) ht (A u) (A (1+u))
    (by simpa only [e,ttEmb,u,map_div₀,map_sub,map_one] using h₁)
    (by simpa only [e,ttEmb,u,map_add,map_div₀,map_sub,map_one] using h₂)
  have hle (x : F) (hx : x ≠ 0) (r : ℕ) (hr : r ∈ H w) :
      (((r:ℤ)+A x+1).toNat : ℝ) ≤ ttLocalDiv (L x) w := by
    have hp : b*m.val ≤ w.maximalIdeal.asIdeal ^ r := by
      apply Ideal.dvd_iff_le.mp
      refine dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (Finset.le_sup (f:=id) hr)) ?_) _
      exact dvd_prod_of_mem (fun v : P => v.maximalIdeal.asIdeal ^ (H v).sup id) hw
    have hc := count_mono F w.maximalIdeal (coeIdeal_ne_zero.mpr hi)
      ((coeIdeal_le_coeIdeal F).mpr hp)
    rw [coeIdeal_pow,count_pow_self] at hc
    unfold ttLocalDiv L A
    rw [count_mul F _ (coeIdeal_ne_zero.mpr hi) (spanSingleton_ne_zero_iff.mpr hx)]
    exact Nat.cast_le.mpr (by omega)
  refine h.2.trans ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hB w)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun r hr => mul_le_mul (hle u hu r hr) (hle _ hy r hr)
    (Nat.cast_nonneg _) (by unfold ttLocalDiv; positivity)

variable [IsTotallyReal F]

theorem tt_full_div_bound (I : Ideal R) (hi : I ≠ 0) (x : F) (hx : x ≠ 0)
    {e : ℝ} (he : 0 < e)
    (hn : ttDivisorAway ∅ ((I:J) * spanSingleton R⁰ x) ≠ 0) :
    x ∈ groupOf ((1:J)/(I:J)) ∧
    ‖ttDivisorAway ∅ ((I:J) * spanSingleton R⁰ x)‖ ≤
      divisorCost F e * ((N I:ℝ) * (∏ v : V, |a₀ x v|))^e := by
  have hI : (I:J) ≠ 0 := coeIdeal_ne_zero.mpr hi
  have hZ : (I:J) * spanSingleton R⁰ x ≠ 0 := mul_ne_zero hI (spanSingleton_ne_zero_iff.mpr hx)
  have h := tt_div_integral _ hZ hn
  refine ⟨spanSingleton_le_iff_mem.mp ((le_div_iff_mul_le hI).mpr (by rwa [mul_comm])),?_⟩
  obtain ⟨L,hL⟩ := le_one_iff_exists_coeIdeal.mp h
  have hl : L ≠ 0 := coeIdeal_ne_zero.mp (hL.symm ▸ hZ)
  have hh := congrArg (FractionalIdeal.absNorm : J →*₀ ℚ) hL
  rw [coeIdeal_absNorm,map_mul,coeIdeal_absNorm,FractionalIdeal.absNorm_span_singleton] at hh
  have hh' := congrArg (fun z : ℚ => (z:ℝ)) hh
  simp only [Rat.cast_natCast,Rat.cast_mul] at hh'
  rw [arch_norm,← hh']
  exact tt_divisor_majorant ∅ _ L hl hL.le he

def ttAbsArithmetic (b m : Ideal R) (e : ℝ) (t : Reg) : ℝ :=
  let x := t.val/(1-t.val)
  let Q := ∏ v, |a₀ (x*(1+x)) v|
  if ∀ u ∈ ({x,1+x} : Set F), u ∈ groupOf ((1:J)/((↑(b*m)):J)) then
    (N m:ℝ)^(-(1:ℝ)/2)*((N m:ℝ)^2*Q)^e
  else 0

theorem tt_full_div_pair (b m : Ideal R) (hb : b ≠ 0) (hm : m ≠ 0)
    {e : ℝ} (he : 0 < e) (t : Reg) :
    let u := t.val/(1-t.val)
    let L := fun x : F => (↑(b*m):J) * spanSingleton R⁰ x
    (N m:ℝ)^(-(1:ℝ)/2) * (‖ttDivisorAway ∅ (L u)‖ * ‖ttDivisorAway ∅ (L (1+u))‖) ≤
      (divisorCost F e ^ 2 * ((N b:ℝ)^2)^e) * ttAbsArithmetic b m e t := by
  intro u L
  have h0 : 0 ≤ ttAbsArithmetic b m e t := by
    unfold ttAbsArithmetic
    dsimp only
    split <;> positivity
  have hp : 0 ≤ (divisorCost F e ^ 2 * ((N b:ℝ)^2)^e) * ttAbsArithmetic b m e t :=
    mul_nonneg (by positivity) h0
  by_cases hx : ttDivisorAway ∅ (L u) = 0
  · simpa [hx] using hp
  by_cases hz : ttDivisorAway ∅ (L (1+u)) = 0
  · simpa [hz] using hp
  have hd := sub_ne_zero.mpr t.property.2.symm
  have hu : u ≠ 0 := div_ne_zero t.property.1 hd
  have hy : 1+u ≠ 0 := by
    rw [show 1+u = (1-t.val)⁻¹ by unfold u; field_simp]
    exact inv_ne_zero hd
  obtain ⟨h₁,hx'⟩ := tt_full_div_bound _ (mul_ne_zero hb hm) u hu he hx
  obtain ⟨h₂,hz'⟩ := tt_full_div_bound _ (mul_ne_zero hb hm) _ hy he hz
  have hs : ∀ x ∈ ({u,1+u} : Set F), x ∈ groupOf ((1:J)/((↑(b*m)):J)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro _ (rfl|rfl)
    · exact h₁
    · exact h₂
  have hl := mul_le_mul hx' hz' (norm_nonneg _) ((norm_nonneg _).trans hx')
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (N m:ℝ)^(-(1:ℝ)/2))).trans_eq ?_
  rw [ttAbsArithmetic,if_pos hs]
  simp only [arch,map_mul,abs_mul,prod_mul_distrib,Nat.cast_mul]
  rw [Real.mul_rpow (by positivity : 0 ≤ (N b:ℝ) * (N m:ℝ)) (by positivity),
      Real.mul_rpow (by positivity : 0 ≤ (N b:ℝ) * (N m:ℝ)) (by positivity),
      Real.mul_rpow (by positivity : 0 ≤ (N b:ℝ)) (by positivity)]
  simp only [sq, Real.mul_rpow (by positivity : 0 ≤ (N b:ℝ)) (by positivity : 0 ≤ (N b:ℝ))]
  simp only [u]
  repeat rw [Real.mul_rpow (by positivity) (by positivity)]
  ring

def ttGoodAbsAt (w : P) (ν : Measure (fieldAt w)ˣ) (t : F) (r : ℕ) : ℝ :=
  ∫ p, ‖sphericalMatrix w r (ttRegularMatrix (ttEmb w t) p)‖ ∂ν.prod ν

omit [IsTotallyReal F] in
theorem tt_good_abs_product (S : Set (Ideal R)) (ν : ∀ w : P, Measure (fieldAt w)ˣ)
    (m : D) (t : Reg) :
    ‖∏ᶠ w : P, if w.maximalIdeal.asIdeal ∉ S then
      ttGoodIntegral w (ν w) t.val (localExponent m.val w) else 1‖ =
      ∏ᶠ w : P, if w.maximalIdeal.asIdeal ∉ S then
        ttGoodAbsAt w (ν w) t.val (localExponent m.val w) else 1 := by
  let g := fun w : P => if w.maximalIdeal.asIdeal ∉ S then
    ttGoodAbsAt w (ν w) t.val (localExponent m.val w) else 1
  have h : 0 ≤ ∏ᶠ w, g w := by
    refine finprod_nonneg fun w => ?_
    unfold g
    split
    · unfold ttGoodAbsAt
      exact integral_nonneg fun _ => norm_nonneg _
    exact zero_le_one
  have he : (∏ᶠ w : P, if w.maximalIdeal.asIdeal ∉ S then
      ttGoodIntegral w (ν w) t.val (localExponent m.val w) else 1) =
      Complex.ofRealHom.toMonoidHom (∏ᶠ w, g w) := by
    rw [MonoidHom.map_finprod_of_injective _ (show Function.Injective
        Complex.ofRealHom.toMonoidHom from Complex.ofReal_injective)]
    apply finprod_congr
    intro w
    change _ = (g w:ℂ)
    unfold g
    split
    · unfold ttGoodIntegral ttGoodAbsAt
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      refine .of_forall fun p => ?_
      have hs := congrFun (tt_spherical_indicator w (ttEmb w t.val) (localExponent m.val w)) p
      change sphericalMatrix w _ (ttRegularMatrix (ttEmb w t.val) p) = _
      dsimp only
      rw [hs]
      unfold Set.indicator
      split
      · simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (shell_positive w (localExponent m.val w)).le]
      simp
    · simp
  rw [he]
  exact (Complex.norm_real _).trans ((Real.norm_eq_abs _).trans (abs_of_nonneg h))

theorem tt_abs_arithmetic_cost (b m : Ideal R) (e : ℝ) (t : Reg) :
    let x := t.val/(1-t.val)
    let Q := ∏ v, |a₀ (x*(1+x)) v|
    ttAbsArithmetic b m e t * (∏ v, ttAbsHeight x v)⁻¹ * (1/√Q) =
      ttAbsOrbitCost b m e t := by
  intro x Q
  unfold ttAbsOrbitCost ttAbsArithmetic
  dsimp only
  split <;> simp [x,Q]

theorem tt_finite_absolute (S : Set (Ideal R)) (hS : ∀ w : P, w.maximalIdeal.asIdeal ∈ S ↔ w ∈ E)
    {e : ℝ} (he : 0 < e) :
    ∃ (b : Ideal R) (C : ℝ), b ≠ 0 ∧ 0 ≤ C ∧
      ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure],
      (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
      ∀ (m : D), (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m.val) →
      ∀ t : Reg,
      let G := ∏ᶠ w : P, if w.maximalIdeal.asIdeal ∉ S then
        ttGoodIntegral w (ν w) t.val (localExponent m.val w) else 1
      ‖G‖ * ttBadAbs E f ν t ≤ C * ttAbsArithmetic b m.val e t ∧
      ‖G * ttOrbitBad E f ν t‖ ≤ C * ttAbsArithmetic b m.val e t := by
  obtain ⟨b,C,hb,hC,h⟩ := tt_bad_abs_divisors E f
  refine ⟨b,C * (divisorCost F e ^ 2 * ((N b:ℝ)^2)^e),hb,by positivity,?_⟩
  intro ν hν mass m cop t G
  suffices hh : ‖G‖ * ttBadAbs E f ν t ≤
      C * (divisorCost F e ^ 2 * ((N b:ℝ)^2)^e) * ttAbsArithmetic b m.val e t by
    refine ⟨hh,?_⟩
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (tt_bad_abs_norm E f ν t) (norm_nonneg _)).trans hh
  let u := t.val/(1-t.val)
  let I := fun x : F => (m.val:J) * spanSingleton R⁰ x
  let L := fun x : F => (↑(b*m.val):J) * spanSingleton R⁰ x
  let A := fun x => ‖ttDivisorAway S (I x)‖
  let B := fun x => ∏ w ∈ E, ttLocalDiv (L x) w
  let Z := fun x => ‖ttDivisorAway ∅ (L x)‖
  let M := (N m.val:ℝ)^(-(1:ℝ)/2)
  have hp : 0 ≤ M := by unfold M; positivity
  have hm := nonZeroDivisors.coe_ne_zero m
  have hd := sub_ne_zero.mpr t.property.2.symm
  have hu : u ≠ 0 := div_ne_zero t.property.1 hd
  have hy : 1+u ≠ 0 := by
    rw [show 1+u = (1-t.val)⁻¹ by unfold u; field_simp]
    exact inv_ne_zero hd
  have hab (x : F) (hx : x ≠ 0) : A x * B x ≤ Z x := by
    have hz := mul_ne_zero (coeIdeal_ne_zero.mpr (mul_ne_zero hb hm) : (↑(b*m.val):J) ≠ 0)
      (spanSingleton_ne_zero_iff.mpr hx)
    have hl : L x ≤ I x := by
      unfold L I
      rw [coeIdeal_mul,mul_assoc,mul_comm (b:J)]
      exact (FractionalIdeal.mul_le_mul_left coeIdeal_le_one _).trans_eq (mul_one _)
    exact tt_absorb_places S E (fun w => (hS w).mpr) _ _ hz hl (fun w => (hS w).mp)
  have hG : ‖G‖ = A u * A (1+u) * M := by
    unfold G
    rw [← tt_orbit_good_unrestricted S ν mass (N m.val:ℝ) m le_rfl t,
      tt_good_fractional S ν mass _ m le_rfl (fun w hw => cop w ((hS w).mp hw)) t,
      norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  have hn : 0 ≤ A (1+u) * B (1+u) := mul_nonneg (norm_nonneg _)
    (prod_nonneg fun w _ => by unfold ttLocalDiv; positivity)
  calc
    _ ≤ ‖G‖ * (C * B u * B (1+u)) :=
      mul_le_mul_of_nonneg_left (h ν mass m t) (norm_nonneg _)
    _ = C * (M * ((A u * B u) * (A (1+u) * B (1+u)))) := by rw [hG]; ring
    _ ≤ C * (M * (Z u * Z (1+u))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul (hab _ hu) (hab _ hy) hn (norm_nonneg _)) hp) hC
    _ ≤ C * ((divisorCost F e ^ 2 * ((N b:ℝ)^2)^e) * ttAbsArithmetic b m.val e t) :=
      mul_le_mul_of_nonneg_left (tt_full_div_pair b m.val hb hm he t) hC
    _ = _ := (mul_assoc _ _ _).symm

end QuadraticTwists.Hilbert.Hecke
