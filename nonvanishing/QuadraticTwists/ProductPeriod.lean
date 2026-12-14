import QuadraticTwists.Poisson

/-! # Two distinct Poisson periods in §20.1

The periods are c q₁ and c q₂. In the second congruence the coefficient
of the inverse class is q₂, allowing the smaller gcd in the estimate. -/
noncomputable section
namespace QuadraticTwists.Poisson.ProductPeriod
open Finset
open scoped Classical
variable {c : ℕ} [NeZero c] (D E : Primitive)

def term (v a b : ℤ) (h : (ZMod c)ˣ) : ℂ :=
  D.complete c (D.q*v*rep h + a) * E.complete c (E.q*rep h⁻¹ + b)

def coeff (c : ℕ) [NeZero c] (v a b : ℤ) : ℂ :=
  (∑ h : (ZMod c)ˣ, term D E v a b h) / c

theorem zero (v : ℤ) (hlt : E.q < D.q) : coeff D E c v 0 0 = 0 := by
  unfold coeff
  rw [sum_eq_zero,zero_div]
  intro h _
  by_contra hs
  simp only [term,add_zero,mul_assoc] at hs
  have hc := NeZero.pos c
  have hd := (frequency additive (individual D) hc
    (m := v * rep h) (by simpa [individual] using left_ne_zero_of_mul hs)).1
  have he := (frequency additive (individual E) hc
    (m := rep h⁻¹) (by simpa [individual] using right_ne_zero_of_mul hs)).2 (coprime h⁻¹)
  exact not_le_of_gt hlt (Nat.le_of_dvd E.pos (he ▸ hd))

theorem congruences {v a b : ℤ} (h : (ZMod c)ˣ) (ht : term D E v a b h ≠ 0) :
    (c:ℤ) ∣ D.q*v*rep h+a ∧ (c:ℤ) ∣ E.q*rep h⁻¹+b := by
  obtain ⟨m,hm,_⟩ := D.supported additive (NeZero.pos c) (left_ne_zero_of_mul ht)
  obtain ⟨n,hn,_⟩ := E.supported additive (NeZero.pos c) (right_ne_zero_of_mul ht)
  exact ⟨⟨m,hm⟩,⟨n,hn⟩⟩

theorem support {v a b : ℤ} (hp : coeff D E c v a b ≠ 0) :
    (c:ℤ) ∣ D.q*E.q*v-a*b ∧ (c.gcd D.q:ℤ) ∣ a ∧ (c.gcd E.q:ℤ) ∣ b := by
  unfold coeff at hp
  obtain ⟨h,_,hh⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.mp hp).1
  obtain ⟨ha,hb⟩ := congruences D E h hh
  have hc (q : ℕ) : (c.gcd q:ℤ) ∣ (c:ℤ) := by exact_mod_cast Nat.gcd_dvd_left c q
  have hq (q : ℕ) : (c.gcd q:ℤ) ∣ (q:ℤ) := by exact_mod_cast Nat.gcd_dvd_right c q
  refine ⟨?_,(dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hq D.q) v) _)).mp
    ((hc _).trans ha),(dvd_add_right (dvd_mul_of_dvd_left (hq E.q) _)).mp ((hc _).trans hb)⟩
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (inverse h)
  refine ⟨(D.q:ℤ)*E.q*v*k + D.q*v*rep h*n - m*b,?_⟩
  linear_combination (D.q:ℤ)*E.q*v*hk + (D.q:ℤ)*v*rep h*hn - b*hm

theorem bound (v a b : ℤ) :
    ‖coeff D E c v a b‖ ≤ (c.gcd E.q:ℝ) / (c * Real.sqrt ((D.q:ℝ)*E.q)) := by
  let S := univ.filter (fun h : (ZMod c)ˣ => term D E v a b h ≠ 0)
  have hs : S.card ≤ c.gcd E.q := count_classes (b := b) S fun h hh =>
    (congruences D E h (mem_filter.mp hh).2).2
  have hc := NeZero.pos c
  have hb : ‖∑ h ∈ S, term D E v a b h‖ ≤
      (c.gcd E.q:ℝ) * (1/Real.sqrt D.q * (1/Real.sqrt E.q)) := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g := fun _ => 1/Real.sqrt D.q * (1/Real.sqrt E.q)) ?_).trans
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    · intro h _
      rw [term,norm_mul]
      exact mul_le_mul (D.norm_bound additive hc _) (E.norm_bound additive hc _)
        (norm_nonneg _) (by positivity)
  unfold coeff
  rw [norm_div,Complex.norm_natCast,
    ← sum_filter_of_ne (p := fun h => term D E v a b h ≠ 0) (fun _ _ h => h)]
  refine (div_le_div_of_nonneg_right hb (Nat.cast_nonneg c)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity)]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

end QuadraticTwists.Poisson.ProductPeriod
