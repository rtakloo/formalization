import HilbertTTStrataTransfer

/-! §27, v1 lines 6142–6165. The cleared denominator of u and 1+u
is integral, so each order is at most the order of its own cleared
numerator. No bound on the valuation of the sum is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
variable {F : Type} [Field F] [NumberField F]

theorem tt_shell_envelope (D : Finset ℕ) (A B : ℤ) (L : ℕ) (ha : A ≤ L) (hb : B ≤ L) :
    (∑ r ∈ D, (((r:ℤ)+A+1).toNat * ((r:ℤ)+B+1).toNat : ℝ)) ≤
      (∑ r ∈ D, ((r:ℝ)+1)^2) * ((L:ℝ)+1)^2 := by
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro r _
  have hh (a : ℤ) (h : a ≤ L) :
      (((r:ℤ)+a+1).toNat : ℝ) ≤ ((r:ℝ)+1)*((L:ℝ)+1) := by
    have he : ((r:ℤ)+a+1).toNat ≤ r+L+1 := by omega
    exact (show (((r:ℤ)+a+1).toNat : ℝ) ≤ r+(L:ℝ)+1 by exact_mod_cast he).trans
      (by nlinarith [show (0:ℝ) ≤ (r:ℝ)*L by positivity])
  rw [← mul_pow,pow_two]
  exact mul_le_mul (hh A ha) (hh B hb) (by positivity) (by positivity)

variable (w : FinitePlace F)
local notation "K" => fieldAt w

theorem tt_numerator_bound (x a : F) (hx : x ≠ 0) (ha : a ≠ 0)
    (hi : ∃ b : 𝓞 F, (b:F) = a) (j : ℕ)
    (hj : Valued.v (ttEmb w x) = ttVal (j:ℤ)) :
    ∃ A : ℤ, Valued.v (ttEmb w (x/a)) = ttVal A ∧ A ≤ j := by
  have hne {b : F} (h : b ≠ 0) : ttEmb w b ≠ 0 := (map_ne_zero _).mpr h
  obtain ⟨A,hA⟩ := tt_layer_cover Valued.v (Units.mk0 _ (hne (div_ne_zero hx ha)))
  obtain ⟨i,hi'⟩ := tt_layer_cover Valued.v (Units.mk0 _ (hne ha))
  change Valued.v (ttEmb w (x/a)) = ttVal A at hA
  change Valued.v (ttEmb w a) = ttVal i at hi'
  have h0 : 0 ≤ i := by
    rw [← ttVal_le,← hi']
    obtain ⟨b,rfl⟩ := hi
    apply (completion_le w.maximalIdeal _).mp
    exact FinitePlace.norm_le_one w.maximalIdeal b
  have he : A+i = j := by
    apply (ttVal_eq _ _).mp
    rw [← ttVal_mul,← hA,← hi',← map_mul,← map_mul,div_mul_cancel₀ _ ha,hj]
  exact ⟨A,hA,by omega⟩

theorem tt_shift_orders (d z y : F) (hd : d ≠ 0) (hz : z ≠ 0) (hy : y ≠ 0)
    (hr : -z/y ≠ 1) (hi : ∃ b : 𝓞 F, (b:F) = d*(z+y))
    (L : ℕ) (hj : ∃ j : Fin (L+1), Valued.v (ttEmb w (d*z)) = ttVal (j.val:ℤ))
    (hk : ∃ k : Fin (L+1), Valued.v (ttEmb w (d*y)) = ttVal (k.val:ℤ)) :
    let t := ttEmb w (-z/y)
    ∃ A B : ℤ, Valued.v (t/(1-t)) = ttVal A ∧ Valued.v (1+t/(1-t)) = ttVal B ∧
      A ≤ L ∧ B ≤ L := by
  intro t
  have hs : z+y ≠ 0 := by
    intro h
    exact hr ((div_eq_one_iff_eq hy).mpr (by linear_combination -h))
  obtain ⟨j,hj⟩ := hj
  obtain ⟨k,hk⟩ := hk
  have hneg : Valued.v (ttEmb w (-(d*z))) = ttVal (j.val:ℤ) := by
    rw [map_neg,Valuation.map_neg,hj]
  obtain ⟨A,hA,ha⟩ := tt_numerator_bound w _ _ (neg_ne_zero.mpr (mul_ne_zero hd hz))
    (mul_ne_zero hd hs) hi j.val hneg
  obtain ⟨B,hB,hb⟩ := tt_numerator_bound w _ _ (mul_ne_zero hd hy)
    (mul_ne_zero hd hs) hi k.val hk
  have he : 1-(-z/y) = (z+y)/y := by field_simp; ring
  have h1 : -(d*z)/(d*(z+y)) = (-z/y)/(1-(-z/y)) := by rw [he]; field_simp; ring
  have h2 : d*y/(d*(z+y)) = 1+(-z/y)/(1-(-z/y)) := by rw [he]; field_simp; ring
  rw [h1,map_div₀,map_sub,map_one] at hA
  rw [h2,map_add,map_div₀,map_sub,map_one] at hB
  exact ⟨A,B,hA,hB,by omega,by omega⟩

variable [IsTotallyReal F] (I : FractionalIdeal (𝓞 F)⁰ F) (E : Finset (FinitePlace F))
variable (f : LocalTests F)

theorem tt_strata_amplitude :
    ∃ C P : ℝ, 0 < C ∧ 0 ≤ P ∧
    ∀ (ν : ∀ w : E, Measure (fieldAt w.val)ˣ) [∀ w : E, (ν w).IsHaarMeasure],
      (∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1) →
      ∀ (B : ℕ) (z y : F), ttStrataPoint I C B z → ttStrataPoint I C B y →
      ‖ttStrataValue E f ν z y‖ ≤ P * (((Nat.log 2 B:ℝ)+1)^2)^E.card := by
  obtain ⟨d,hd,hi⟩ := clear_group I
  have hn : Algebra.norm ℚ d ≠ 0 := Algebra.norm_ne_zero_iff.mpr hd
  let C := (↑|Algebra.norm ℚ d| : ℝ)
  choose D R hR using fun w : E =>
    tt_exceptional_mass w.val (f.test w.val) (f.cont w.val) (f.compact w.val)
  let m := fun w : E => R w * ∑ r ∈ D w, ((r:ℝ)+1)^2
  have hm (w : E) : 0 ≤ m w :=
    mul_nonneg (hR w).1 (sum_nonneg fun _ _ => sq_nonneg _)
  have hp := prod_nonneg (s:=univ) (fun w _ => hm w)
  refine ⟨C,∏ w, m w,by unfold C; positivity,hp,?_⟩
  intro ν hν mass B z y hz hy
  have hcoord (v : E) (x : F) (hx : ttStrataPoint I C B x) :
      ∃ j : Fin (Nat.log 2 B + 1), Valued.v (ttEmb v.val (d*x)) = ttVal (j.val:ℤ) := by
    apply tt_cleared_order v.val d x hd hx.2.1 (hi _ hx.1) B
    rw [map_mul,abs_mul,Rat.cast_mul]
    have h := hx.2.2
    rw [arch_norm] at h
    exact h
  unfold ttStrataValue
  split
  · rename_i hr
    rw [norm_prod,← Fintype.card_coe E,← card_univ,← prod_const,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => norm_nonneg _)
    intro v _
    obtain ⟨A,H,hA,hH,ha,hh⟩ := tt_shift_orders v.val d z y hd hz.2.1 hy.2.1 hr
      (hi _ ((groupOf I).add_mem hz.1 hy.1)) (Nat.log 2 B) (hcoord v z hz) (hcoord v y hy)
    have ht : ttEmb v.val (-z/y) ≠ 1 :=
      fun he => hr ((ttEmb v.val).injective (he.trans (map_one _).symm))
    refine (norm_integral_le_integral_norm _).trans
      (((hR v).2 (ν v) (mass v) _ ht A H hA hH).2.trans ?_)
    unfold m
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tt_shell_envelope (D v) A H _ ha hh) (hR v).1
  · rw [norm_zero]
    exact mul_nonneg hp (pow_nonneg (sq_nonneg _) _)

end QuadraticTwists.Hilbert.Hecke
