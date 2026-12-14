import QuadraticTwists.ProductLocal

/-! # Absolute bound on a single active saddle contribution -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Real DoublePoisson TraceError SaddleSum SaddleGeometry Sieve Saddle
open MixedTrace (Q)
variable {J L : Instance} {q u v : ℕ} {t : Triple} {b : Grid} {B W : ℝ}

theorem value_bound (hW : 0 ≤ W)
    (hj : ∀ z, |SmoothMellin.weight J z| ≤ W)
    (hl : ∀ z, |SmoothMellin.weight L z| ≤ W) :
    ‖value J L q u v t b‖ ≤ W^2 := by
  rw [value,norm_mul,Complex.norm_real,Real.norm_eq_abs,Dyadic.box,Dyadic.cut,Dyadic.cut,abs_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · rw [abs_of_nonneg (Dyadic.bump_bounds _).1,abs_of_nonneg (Dyadic.bump_bounds _).1]
    exact mul_le_one₀ (Dyadic.bump_bounds _).2 (Dyadic.bump_bounds _).1 (Dyadic.bump_bounds _).2
  · rw [weights,Complex.norm_real,Real.norm_eq_abs,abs_mul,sq W]
    exact mul_le_mul (hj _) (hl _) (abs_nonneg _) hW

theorem active_bound (hk : 2 ≤ K J) (hB : 32 ≤ B) (hq : 0 < q)
    (ht : Candidate (q^2*v) t) (hs : √((q^2*v:ℕ):ℝ) ≤ K J) (hu : 0 < u)
    (ha : SaddleGeometry.Active 32 (K J) q v t b)
    (hd : LocalData B J L q u v t b)
    (hw : ‖value J L q u v t b‖ ≤ W^2) :
    ‖CandidateSum.piece J L q u v t b‖ ≤
      (unitCost B+W^2)*((t.1:ℝ)*q / SaddleSum.factor (q^2*v) t) / √(K J) := by
  have hp : 0 < K J := by linarith
  have hb : 0 < B := by linarith
  have hn : 0 < K J-1 := by linarith
  have hx := factor_pos ht
  have hu' : 0 ≤ unitCost B := by unfold unitCost; have := boxConst_pos hb; positivity
  have ha' : SaddleGeometry.Active B (K J) q v t b :=
    ⟨ha.1.trans (mul_le_mul_of_nonneg_right hB (delta_pos ht b).le),
      ha.2.trans (mul_le_mul_of_nonneg_right hB hp.le)⟩
  have he := piece_bound hp hn hb (by linarith) (by linarith) hq ht (build ht ha' hd)
  let p := principalTerm (K J-1) q (q^2*v) t (value J L q u v t b)
  let a := (t.1:ℝ)*q/(√(K J)*SaddleSum.factor (q^2*v) t)
  have h₁ : ‖CandidateSum.piece J L q u v t b - p‖ ≤ unitCost B * a := by
    rw [normalization hu]
    refine he.trans ?_
    change unitCost B * ((t.1:ℝ)*q)/(√(K J)*SaddleSum.factor (q^2*v) t) *
      (√((q^2*v:ℕ):ℝ)/K J) ≤ _
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr hs)
  have h₂ : ‖p‖ ≤ a * W^2 := by
    have hπ : K J ≤ 2*π*(K J-1) := by nlinarith [Real.two_le_pi]
    have hu₀ : 0 ≤ (t.1:ℝ)*q/(√(2*π*(K J-1))*SaddleSum.factor (q^2*v) t) := by positivity
    simp only [p,principalTerm,leading,norm_mul,Complex.norm_real,Real.norm_eq_abs,wave_norm,mul_one]
    rw [← SaddleSum.factor,abs_of_nonneg hu₀]
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hπ) hx.le)) hw (norm_nonneg _) (by unfold a; positivity)
  have h := norm_add_le (CandidateSum.piece J L q u v t b - p) p
  rw [sub_add_cancel] at h
  refine (h.trans (add_le_add h₁ h₂)).trans_eq ?_
  unfold a; ring

theorem period_scale (P : Pair) (hv : 0 < v) (hs : (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P)) :
    √((Q P^2*v:ℕ):ℝ) ≤ K (left P) := by
  have hq : Q P ≤ P.D₁.q*P.D₂.q :=
    Nat.le_of_dvd (Nat.mul_pos P.D₁.positive P.D₂.positive)
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hu : (Q P:ℝ)*v ≤ K (left P) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (Q P:ℝ) ≤ (P.D₁.q:ℝ)*P.D₂.q)
      (by positivity)).trans hs
  rw [Nat.cast_mul,Nat.cast_pow]
  refine sqrt_le_iff.mpr ⟨zero_le_one.trans (weight_gt _).le,?_⟩
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast hv) (by decide)) (sq_nonneg _)

theorem negligible_bound {k D : ℝ} (hk : 1 ≤ k) (hd : 0 ≤ D) (hq : 0 < q)
    (ht : Candidate (q^2*v) t) (hs : √((q^2*v:ℕ):ℝ) ≤ k) :
    D*k^(-(5:ℝ)) ≤ D*((t.1:ℝ)*q / SaddleSum.factor (q^2*v) t) / √k := by
  have hp := one_pos.trans_le hk
  have hf := factor_pos ht
  have h : k^(-(5:ℝ)) ≤ k^(-(2:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  rw [rpow_neg hp.le 2,rpow_two] at h
  refine (mul_le_mul_of_nonneg_left h hd).trans ?_
  rw [← div_eq_mul_inv]
  refine (CandidateBoxes.allowance_lower hk hd hq ht).trans ?_
  unfold allowance
  exact (mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr hs)).trans_eq (by ring)

end QuadraticTwists.Arithmetic.ProductTail
