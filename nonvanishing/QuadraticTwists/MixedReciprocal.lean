import QuadraticTwists.MixedCharacter

/-! # The reciprocal by a finite hyperbola identity

Keep the second cutoff y fixed, then let the hyperbola grow. This
uses convergence of the signed sum and the periodic character tail,
without multiplying two conditionally convergent series.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedInput
open Real Finset Filter Topology MixedSeries MixedCharacter MixedDiagonal TraceError

theorem hyperbola (f g : ℕ → ℝ) {x y : ℝ} (hy : 1 ≤ y) (hx : y ≤ x) :
    (∑ a ∈ cut x, f a * ∑ b ∈ cut (x/a), g b) =
    (∑ a ∈ cut (x/y), f a * ∑ b ∈ cut (x/a), g b) +
    ∑ b ∈ cut y, g b * ((∑ a ∈ cut (x/b), f a) - ∑ a ∈ cut (x/y), f a) := by
  have yp : 0 < y := by linarith
  have xp : 0 < x := by linarith
  have hsub : cut (x/y) ⊆ cut x := fun _ h => member (mem_Icc.mp h).1
    ((bounds h).2.trans (div_le_self xp.le hy))
  let T := cut x \ cut (x/y)
  have h₁ (a : ℕ) (ha : a ∈ T) :
      f a * ∑ b ∈ cut (x/a), g b =
        ∑ b ∈ cut y, if (a:ℝ)*b ≤ x then f a * g b else 0 := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp ha
    have hp := (bounds h).1
    have hu : x/a ≤ y := by
      rw [div_le_iff₀ hp,mul_comm]
      exact le_of_not_ge (fun hh => h' (member (mem_Icc.mp h).1 ((le_div_iff₀ yp).mpr hh)))
    have he : cut (x/a) = (cut y).filter (fun b : ℕ => (a:ℝ)*b ≤ x) := by
      ext b
      rw [mem_filter,mul_comm (a:ℝ),← le_div_iff₀ hp]
      exact ⟨fun h => ⟨member (mem_Icc.mp h).1 ((bounds h).2.trans hu),(bounds h).2⟩,
        fun h => member (mem_Icc.mp h.1).1 h.2⟩
    rw [he,mul_sum,sum_filter]
  rw [← sum_sdiff hsub,add_comm, sum_congr rfl h₁, sum_comm (s := T)]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  have hp := (bounds hb).1
  have he : T.filter (fun a : ℕ => (a:ℝ)*b ≤ x) = cut (x/b) \ cut (x/y) := by
    ext a
    rw [mem_filter,mem_sdiff,mem_sdiff,← le_div_iff₀ hp]
    have h₀ : (1:ℝ) ≤ b := by exact_mod_cast (mem_Icc.mp hb).1
    exact ⟨fun h => ⟨member (mem_Icc.mp h.1.1).1 h.2,h.1.2⟩,
      fun h => ⟨⟨member (mem_Icc.mp h.1).1
        ((bounds h.1).2.trans (div_le_self xp.le h₀)),h.2⟩,(bounds h.1).2⟩⟩
  have hs : cut (x/y) ⊆ cut (x/b) := fun _ h => member (mem_Icc.mp h).1
    ((bounds h).2.trans (div_le_div_of_nonneg_left xp.le hp (bounds hb).2))
  rw [← sum_filter,he,← sum_sdiff_eq_sub hs,← sum_mul,mul_comm]

variable (R : Pair)

theorem psi_mul (a b : ℕ) : ψ R (a*b) = ψ R a * ψ R b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← real_cast,← real_cast,← real_cast,Nat.cast_mul,map_mul]

theorem psi_one : ψ R 1 = 1 := by
  simp [ψ,Twist.value]

theorem unit_convolution {x : ℝ} (hx : 1 ≤ x) :
    (∑ a ∈ cut x, signed R a / a * summatory (ψ R) (x/a)) = 1 := by
  let u := fun i : ℕ => (ArithmeticFunction.moebius i : ℝ)
  have hu (i : ℕ) : MixedSeries.coeff u i = if i = 1 then 1 else 0 := by
    have h := congrArg (fun g : ArithmeticFunction ℝ => g i)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    dsimp only at h
    rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply,Nat.divisors,
      Nat.Ico_succ_right] at h
    rw [MixedSeries.coeff,cut,Nat.floor_natCast,← sum_filter]
    exact h
  rw [← show (∑ i ∈ cut x, MixedSeries.coeff u i * (ψ R i / i)) = 1 by
    simp_rw [hu,ite_mul,one_mul,zero_mul]
    rw [sum_ite_eq',if_pos (member le_rfl (by simpa using hx)),psi_one]
    simp, divisor_sum u (fun i => ψ R i / i)]
  refine sum_congr rfl fun a ha => ?_
  rw [summatory,mul_sum,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [signed_value,psi_mul,Nat.cast_mul]
  simp only [u,div_eq_mul_inv,mul_inv]
  ring

def edge (y x : ℝ) := ∑ b ∈ cut y, ψ R b / b *
    (summatory (signed R) (x/b) - summatory (signed R) (x/y))

theorem inverse_error {x y : ℝ} (hy : 1 ≤ y) (hx : y ≤ x) :
    |1 - edge R y x - summatory (signed R) (x/y) * Lproduct R| ≤ period R / y := by
  have yp : 0 < y := by linarith
  have xp : 0 < x := by linarith
  have hp : 0 < period R := by change 0 < (MixedTrace.Q R:ℝ); exact_mod_cast MixedTrace.Q_pos R
  have ht := hyperbola (fun a => signed R a / a) (fun b => ψ R b / b) hy hx
  rw [← unit_convolution R (hy.trans hx),edge,summatory]
  simp only [summatory]
  rw [ht,add_sub_cancel_right,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _a ∈ cut (x/y), period R / x) (sum_le_sum ?_) ?_
  · intro a ha
    have ha' := (bounds ha).1
    have hax := (bounds ha).2.trans (div_le_self xp.le hy)
    have hh := tail_bound R (x/a) ((one_le_div ha').mpr hax)
    rw [← mul_sub,abs_mul,abs_div,abs_of_pos ha']
    exact (mul_le_mul (div_le_div_of_nonneg_right (signed_bound R a) ha'.le)
      hh (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (count _ ((one_le_div yp).mpr hx))
      (by positivity : 0 ≤ period R/x)).trans_eq (by field_simp; ring)

theorem inverse_limit {V : ℝ} (hv : Tendsto (summatory (signed R)) atTop (𝓝 V)) :
    V * Lproduct R = 1 := by
  have h (y : ℝ) (hy : 1 ≤ y) : |1 - V * Lproduct R| ≤ period R / y := by
    have ht : Tendsto (fun x : ℝ => x/y) atTop atTop :=
      tendsto_id.atTop_div_const (by linarith)
    have he : Tendsto (edge R y) atTop (𝓝 0) := by
      have h₁ (b : ℕ) (hb : b ∈ cut y) : Tendsto (fun x : ℝ => ψ R b / b *
          (summatory (signed R) (x/b) - summatory (signed R) (x/y))) atTop (𝓝 0) := by
        have htb : Tendsto (fun x : ℝ => x/b) atTop atTop :=
          tendsto_id.atTop_div_const (bounds hb).1
        simpa only [Function.comp_def,sub_self,mul_zero] using
          ((hv.comp htb).sub (hv.comp ht)).const_mul (ψ R b / b)
      simpa only [edge,sum_const_zero] using tendsto_finset_sum (cut y) h₁
    have hl := ((he.const_sub 1).sub ((hv.comp ht).mul_const (Lproduct R))).abs
    rw [sub_zero] at hl
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop y] with x hx using inverse_error R hy hx
  have hu : |1 - V * Lproduct R| ≤ 0 := by
    have hl : Tendsto (fun y : ℝ => period R / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop 1] with y hy using h y hy
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hu)).symm

end QuadraticTwists.Arithmetic.MixedInput
