import QuadraticTwists.ProductFrequency

/-! # Cancellation of the complete-sum normalization against the saddle bound (§20.1) -/
noncomputable section
namespace QuadraticTwists.Poisson.ProductPeriod
open Real Finset SaddleSum Arithmetic Arithmetic.TraceError
open scoped Classical

variable (D E : Primitive) (v : ℕ)

def entry (t : Triple) : ℂ :=
  if h : 0 < t.1 then
    letI : NeZero t.1 := ⟨h.ne'⟩
    coeff D E t.1 v t.2.1 t.2.2
  else 0

theorem one_bound {A : ℝ} (hA : 0 ≤ A) {t : Triple} (ht : Candidate (D.q*E.q*v) t)
    {I : ℂ} (hi : ‖I‖ ≤ t.1 * √((D.q:ℝ)*E.q) * A / factor (D.q*E.q*v) t) :
    ‖entry D E v t * I‖ ≤ A * charge E.q (D.q*E.q*v) t := by
  letI : NeZero t.1 := ⟨ht.1.ne'⟩
  rw [entry,dif_pos ht.1,norm_mul]
  by_cases he : coeff D E t.1 v t.2.1 t.2.2 = 0
  · rw [he,norm_zero,zero_mul]
    exact mul_nonneg hA charge_nonneg
  have hb := (support D E he).2.2
  have hd : E.q ∣ D.q*E.q*v := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hc := charge_covers ht E.pos (Nat.gcd_pos_of_pos_right t.1 E.pos)
    (Nat.gcd_dvd_right _ _) hd hb
  have h₁ := D.pos
  have h₂ := E.pos
  have h₃ := ht.1
  have hx : 0 < (t.1:ℝ)*√((D.q:ℝ)*E.q) := by positivity
  refine (mul_le_mul (bound D E _ _ _) hi (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc hA)
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hx.ne',mul_div_assoc,mul_comm]
  ring

theorem sum_bound {A U : ℝ} (hA : 0 ≤ A) (hv : 0 < v)
    (hb : ∀ m : ℕ, 0 < m → m ≤ D.q*E.q*v → tau m ≤ U)
    (I : Triple → ℂ) (hi : ∀ t ∈ candidates (D.q*E.q*v),
      ‖I t‖ ≤ t.1 * √((D.q:ℝ)*E.q) * A / factor (D.q*E.q*v) t) :
    ‖∑ t ∈ candidates (D.q*E.q*v), entry D E v t * I t‖ ≤
      4*U^3*A*√((D.q:ℝ)*E.q*v) := by
  have hz := Nat.mul_pos (Nat.mul_pos D.pos E.pos) hv
  have hd : E.q ∣ D.q*E.q*v := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hs := hb E.q E.pos (Nat.le_of_dvd hz hd)
  have hc := charge_sum (fun _ ht => mem_candidates.mp ht) hz hd hb
  refine (norm_sum_le _ _).trans ((sum_le_sum fun t ht =>
    one_bound D E v hA (mem_candidates.mp ht) (hi t ht)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hs
    (by positivity))) hA).trans_eq ?_
  push_cast
  ring

/-- A pointwise estimate for the full finite saddle sum, uniform in the
conductors. The analytic cost A may include all retained dyadic boxes. -/
theorem uniform_sum (H : Cost.DivisorBound) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D E : Primitive, ∀ v : ℕ, 0 < v →
      ∀ K A : ℝ, 1 ≤ K → (D.q:ℝ)*E.q*v ≤ K → 0 ≤ A →
      ∀ I : Triple → ℂ, (∀ t ∈ candidates (D.q*E.q*v),
        ‖I t‖ ≤ t.1 * √((D.q:ℝ)*E.q) * A / factor (D.q*E.q*v) t) →
      ‖∑ t ∈ candidates (D.q*E.q*v), entry D E v t * I t‖ ≤
        C*K^ε*A*√((D.q:ℝ)*E.q*v) := by
  obtain ⟨B,hB,h⟩ := H (ε/3) (by positivity)
  refine ⟨4*B^3,by positivity,?_⟩
  intro D E v hv K A hk hz hA I hi
  have h0 := zero_le_one.trans hk
  have hb (m : ℕ) (hm : 0 < m) (hl : m ≤ D.q*E.q*v) : tau m ≤ B*K^(ε/3) :=
    (h m hm).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
      ((show (m:ℝ) ≤ (D.q:ℝ)*E.q*v by exact_mod_cast hl).trans hz) (by positivity)) hB.le)
  refine (sum_bound D E v hA hv hb I hi).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast h0,show ε/3 * (↑(3:ℕ):ℝ) = ε by push_cast; ring]
  ring

end QuadraticTwists.Poisson.ProductPeriod
