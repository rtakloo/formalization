import QuadraticTwists.FirstCube

/-! # Error propagation for a growing polynomial in the first-moment trace -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError Transfer MeasureTheory Finset Real
open scoped Classical

variable (D : Twist) (S : Finset ℕ) (j : ℕ)

def term (r d : ℕ) : C(Cube S,ℝ) :=
  ⟨fun x => basis r x * (1 + (-short D S x)/j)^d,
    (basis_continuous S r).mul ((continuous_const.add ((short_cont D S).neg.div_const _)).pow _)⟩

theorem term_step (hp : ∀ p ∈ S, Nat.Prime p) {r : ℕ} (hr : 0 < r) (d : ℕ) :
    term D S j r (d+1) = term D S j r d + ∑ p : ↥S, (-alpha D p.val / j) •
      (term D S j (p.val*r) d + if p.val ∣ r then term D S j (r/p.val) d else 0) := by
  ext x
  have he (p : ↥S) : (x p).val * basis r x =
      basis (p.val*r) x + if p.val ∣ r then basis (r/p.val) x else 0 := by
    have h := hp _ p.property
    rw [← basis_prime p h, basis_hecke x _ _ h.pos hr,h.divisors,sum_insert (by simp [h.ne_one.symm])]
    simp [Nat.div_self h.pos]
  simp only [ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  let z := (1 + (-short D S x)/j)^d
  have e (p : ↥S) :
      (term D S j (p.val*r) d + if p.val ∣ r then term D S j (r/p.val) d else 0) x =
      (x p).val * basis r x * z := by
    rw [he,add_mul]
    split <;> simp [term,z]
  simp only [ContinuousMap.add_apply] at e
  simp_rw [e]
  change basis r x * (1 + (-short D S x)/j)^(d+1) = basis r x * z + _
  rw [pow_succ]
  change basis r x * (z * (1 + (-short D S x)/j)) = _
  rw [mul_add,mul_one,mul_add,short,← sum_neg_distrib,sum_div,mul_sum,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

theorem walk_bound (hp : ∀ p ∈ S, Nat.Prime p) {Y R E : ℝ}
    (hy : 2 ≤ Y) (hs : ∀ p ∈ S, (p:ℝ) ≤ Y) (hc : (S.card:ℝ) ≤ Y)
    (hj : 0 < j) (he : 0 ≤ E) (L : C(Cube S,ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ r, LocalIndex S r → (r:ℝ) ≤ R → |L (term D S j r 0)| ≤ E)
    (d r : ℕ) (hr : LocalIndex S r) (hd : (r:ℝ)*Y^d ≤ R) :
    |L (term D S j r d)| ≤ (Y^3)^d * E := by
  have hy' : 1 ≤ Y := by linarith
  have hY : 0 < Y := by linarith
  induction d generalizing r with
  | zero => simpa using h r hr (by simpa using hd)
  | succ d ih =>
    let A := (Y^3)^d * E
    have ha : 0 ≤ A := by unfold A; positivity
    have hl : (r:ℝ)*Y^d ≤ R := by
      rw [pow_succ,← mul_assoc] at hd
      exact (le_mul_of_one_le_right (by positivity) hy').trans hd
    rw [term_step D S j hp hr.1,map_add,map_sum]
    apply (abs_add_le _ _).trans
    refine (add_le_add (ih _ hr hl) (abs_sum_le_sum_abs _ _)).trans ?_
    have bound (p : ↥S) : |L ((-alpha D p.val / j) •
        (term D S j (p.val*r) d + if p.val ∣ r then term D S j (r/p.val) d else 0))| ≤ 2*A := by
      have hα : |-alpha D p.val / j| ≤ 1 := by
        rw [abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        exact (div_le_self (abs_nonneg _) (by exact_mod_cast hj : (1:ℝ) ≤ j)).trans
          (FirstMoment.character _ _)
      rw [map_smul,smul_eq_mul,abs_mul,map_add,two_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hα).trans
      apply (abs_add_le _ _).trans
      apply add_le_add
      · apply ih _ (Correction.prime_step (hp _ p.property) p.property hr)
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs _ p.property)
          (Nat.cast_nonneg _)) (by positivity : 0 ≤ Y^d)).trans (by rw [pow_succ] at hd; convert hd using 1; ring)
      · split
        · rename_i hdiv
          exact ih _ (Correction.divide_step (hp _ p.property) hr hdiv)
            ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self _ _)) (by positivity)).trans hl)
        · simpa using ha
    have hu := sum_le_sum (s := (univ : Finset ↥S)) (fun p _ => bound p)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe] at hu
    refine (add_le_add le_rfl (hu.trans (mul_le_mul_of_nonneg_right hc (by positivity)))).trans ?_
    change A + Y*(2*A) ≤ _
    calc
      _ = (1+2*Y)*A := by ring
      _ ≤ Y^3*A := by
        apply mul_le_mul_of_nonneg_right _ ha
        nlinarith [sq_nonneg (Y-2), mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg Y)]
      _ = _ := by unfold A; rw [pow_succ]; ring

end QuadraticTwists.Arithmetic.Joint.LogTilt
