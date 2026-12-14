import QuadraticTwists.FiniteTrace
import QuadraticTwists.SaddleMellin
import QuadraticTwists.CandidateSum

/-!
# Recovering the dyadic weights at the stationary point, §6

The box supporting a point is retained unless one of its two scales
is too large. The sign of each frequency is handled before taking
absolute values in the balance identity.
-/
noncomputable section
namespace QuadraticTwists.SaddleCut
open Real Finset Arithmetic Arithmetic.Sieve DoublePoisson SaddleSum SaddleMellin
open scoped Classical

def point (J : Instance) (Q v : ℕ) (t : Triple) :=
  (mStar (K J-1) Q (Q^2*v) t, nStar (K J-1) Q (Q^2*v) t)

abbrev pieces := CandidateSum.boxes

variable {J : Instance} {Q v : ℕ} {ξ : ℝ} {t : Triple} {b : ℤ × ℤ}

theorem q_pos (ht : Candidate (Q^2*v) t) : 0 < Q := by
  by_contra! h
  have hz := ht.2.2.1
  simp [Nat.eq_zero_of_le_zero h] at hz

theorem v_pos (ht : Candidate (Q^2*v) t) : 0 < v :=
  Nat.pos_of_mul_pos_left ((x_pos ht).trans ht.2.2.1)

theorem positive (ht : Candidate (Q^2*v) t) (J : Instance) :
    0 < (point J Q v t).1 ∧ 0 < (point J Q v t).2 := by
  have hk : 0 < K J-1 := sub_pos.mpr (weight_gt _)
  have hq := q_pos ht
  have hc := ht.1
  have ha := A_pos ht
  have hb := B_pos ht
  have hy := y_pos ht
  simp only [point,mStar,nStar,(ratios ht).1,(ratios ht).2]
  constructor <;> positivity

theorem balance (ht : Candidate (Q^2*v) t) (J : Instance) :
    (point J Q v t).1 * A t = (point J Q v t).2 * B t := by
  have ha := A_pos ht
  have hb := B_pos ht
  have he : √(B t/A t) * A t = √(A t/B t) * B t := by
    rw [Real.sqrt_div hb.le,Real.sqrt_div ha.le]
    have ha' := Real.sqrt_pos_of_pos ha
    have hb' := Real.sqrt_pos_of_pos hb
    field_simp
    linear_combination A t * Real.sq_sqrt hb.le - B t * Real.sq_sqrt ha.le
  simp only [point,mStar,nStar,(ratios ht).1,(ratios ht).2]
  rw [mul_assoc _ _ (A t),mul_assoc _ _ (B t),he]

def unit (J : Instance) (Q v : ℕ) (t : Triple) :=
  (K J-1) * t.1 * Q / (4 * π * √(y (Q^2*v) t:ℝ))

theorem product (ht : Candidate (Q^2*v) t) (J : Instance) :
    (point J Q v t).1 * (point J Q v t).2 = (unit J Q v t)^2 := by
  have ha := A_pos ht
  have hb := B_pos ht
  have he : √(B t/A t) * √(A t/B t) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show B t/A t * (A t/B t) = 1 by field_simp,
      Real.sqrt_one]
  simp only [point,mStar,nStar,(ratios ht).1,(ratios ht).2,unit]
  rw [mul_mul_mul_comm,he,mul_one,← sq]

theorem cutoff (ht : Candidate (Q^2*v) t) (J : Instance) :
    (K J-1) * t.1 ≤ 4 * π * √(v * (point J Q v t).1 * (point J Q v t).2) := by
  have hq := q_pos ht
  have hc := ht.1
  have hy := y_pos ht
  have hk : 0 < K J-1 := sub_pos.mpr (weight_gt _)
  have hu : 0 < unit J Q v t := by unfold unit; positivity
  have h : (y (Q^2*v) t : ℝ) ≤ (Q:ℝ)^2*v := by
    exact_mod_cast (Nat.sub_le (Q^2*v) (x t))
  rw [mul_assoc (v:ℝ),product ht,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hu.le]
  have hl := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hl
  calc
    _ = 4*π * (√(y (Q^2*v) t:ℝ)/Q * unit J Q v t) := by
      unfold unit
      field_simp
      ring
    _ ≤ _ := by
      have hd : √(y (Q^2*v) t:ℝ)/Q ≤ √(v:ℝ) :=
        (div_le_iff₀ (by positivity : 0 < (Q:ℝ))).mpr (hl.trans_eq (mul_comm _ _))
      gcongr

theorem lower (ht : Candidate (Q^2*v) t)
    (hb : Dyadic.box b (point J Q v t) ≠ 0) :
    K J-1 ≤ 2 * Frequency.angular v (Dyadic.scale b.1) (Dyadic.scale b.2) t.1 := by
  obtain ⟨hx,hy⟩ := positive ht J
  have hc := ht.1
  have hm := (Dyadic.cut_support (left_ne_zero_of_mul hb)).2
  have hn := (Dyadic.cut_support (right_ne_zero_of_mul hb)).2
  have hv : 0 ≤ (v:ℝ) * Dyadic.scale b.1 * Dyadic.scale b.2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Dyadic.scale_pos _).le) (Dyadic.scale_pos _).le
  have hp : (v:ℝ)*(point J Q v t).1*(point J Q v t).2 ≤
      (v * Dyadic.scale b.1 * Dyadic.scale b.2) * (2:ℝ)^2 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg v)) hn.le hy.le
      (mul_nonneg (Nat.cast_nonneg _) (hx.le.trans hm.le))).trans_eq (by ring)
  rw [Frequency.angular,← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (cutoff ht J).trans ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt hp)
    (show 0 ≤ 4 * π by positivity)).trans_eq ?_)
  rw [Real.sqrt_mul hv,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem mass (ht : Candidate (Q^2*v) t) (J : Instance) (ξ : ℝ) :
    0 ≤ ∑ b ∈ pieces J Q v ξ t, Dyadic.box b (point J Q v t) ∧
    ∑ b ∈ pieces J Q v ξ t, Dyadic.box b (point J Q v t) ≤ 1 := by
  obtain ⟨hx,hy⟩ := positive ht J
  have hh := Dyadic.unity (point J Q v t) hx hy
  have h (b : ℤ × ℤ) : 0 ≤ Dyadic.box b (point J Q v t) :=
    Dyadic.partition.nonneg _ _
  exact ⟨sum_nonneg (fun b _ => h b), (hh.summable.sum_le_tsum _
    (fun b _ => h b)).trans_eq hh.tsum_eq⟩

theorem coords (hk : 6 ≤ K J) (hZ : (Q:ℝ)^2*v ≤ K J) (ht : Candidate (Q^2*v) t)
    (hb : Dyadic.box b (point J Q v t) ≠ 0) :
    t.2 ∈ Frequency.square (8*Frequency.angular v (Dyadic.scale b.1) (Dyadic.scale b.2) t.1) := by
  have h : (↑(Q^2*v:ℕ):ℝ) ≤ 8*Frequency.angular v (Dyadic.scale b.1)
      (Dyadic.scale b.2) t.1 := by
    rw [Nat.cast_mul,Nat.cast_pow]
    linarith [lower ht hb]
  have hc : (↑(Q^2*v:ℕ):ℤ) ≤ ⌈8*Frequency.angular v (Dyadic.scale b.1) (Dyadic.scale b.2) t.1⌉ :=
    by exact_mod_cast h.trans (Int.le_ceil _)
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp (mem_filter.mp (mem_candidates.mpr ht)).1).2
  rw [Frequency.square,mem_product]
  exact ⟨Icc_subset_Icc (neg_le_neg hc) hc h₁,Icc_subset_Icc (neg_le_neg hc) hc h₂⟩

theorem balanced {a b m n M N : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : m*a = n*b) (hm : M/2 < m) (hn : n < N*2) :
    M*a < 4*(N*b) := by
  linarith [mul_lt_mul_of_pos_right hm ha,mul_lt_mul_of_pos_right hn hb]

theorem radius {a b c : ℝ} (hc : 0 < c)
    (h : 4*a*b ≤ c^2) (hab : 0 < a*b) (hr : |a| < 4*|b|) : |a| < 8*c := by
  have hp := mul_lt_mul_of_pos_right hr (abs_pos.mpr (left_ne_zero_of_mul hab.ne'))
  rw [mul_assoc,← abs_mul b a,mul_comm b,abs_of_pos hab,← sq,sq_abs] at hp
  nlinarith [abs_nonneg a,sq_abs a]

theorem frequencies (ht : Candidate (Q^2*v) t)
    (hb : Dyadic.box b (point J Q v t) ≠ 0) :
    ¬ Frequency.region (Frequency.angular v (Dyadic.scale b.1) (Dyadic.scale b.2) t.1)
        (Frequency.step (Dyadic.scale b.1) t.1 Q)
        (Frequency.step (Dyadic.scale b.2) t.1 Q) t.2 := by
  let M := Dyadic.scale b.1
  let N := Dyadic.scale b.2
  let X := Frequency.step M t.1 Q
  let Y := Frequency.step N t.1 Q
  let C := Frequency.angular v M N t.1
  have hq := q_pos ht
  have hv := v_pos ht
  have h₁ := ht.1
  have hm : 0 < M := Dyadic.scale_pos _
  have hn : 0 < N := Dyadic.scale_pos _
  have hx : 0 < X := by unfold X Frequency.step; positivity
  have hy : 0 < Y := by unfold Y Frequency.step; positivity
  have hc : 0 < C := by unfold C Frequency.angular; positivity
  have he : X*t.2.1*(Y*t.2.2) = X*Y*((t.2.1:ℝ)*t.2.2) := by ring
  have hz : (t.2.1:ℝ)*t.2.2 < (Q:ℝ)^2*v := by
    exact_mod_cast ((ab_eq ht).symm.trans_lt (Int.ofNat_lt.mpr ht.2.2.1))
  have hab : 0 < X*t.2.1*(Y*t.2.2) :=
    he.symm ▸ mul_pos (mul_pos hx hy) (show 0 < (t.2.1:ℝ)*t.2.2 by exact_mod_cast ht.2.1)
  have hs : 4*(X*t.2.1)*(Y*t.2.2) ≤ C^2 := by
    have hp : (8*C)^2 = X*Y*(256*(Q:ℝ)^2*v) :=
      FiniteTrace.scaled hm hn (by positivity) (by positivity) (by positivity)
    rw [mul_assoc,he]
    linarith only [mul_lt_mul_of_pos_left hz (mul_pos hx hy),hp]
  obtain ⟨hm₁,hm₂⟩ := Dyadic.cut_support (left_ne_zero_of_mul hb)
  obtain ⟨hn₁,hn₂⟩ := Dyadic.cut_support (right_ne_zero_of_mul hb)
  have hr₁ := balanced (A_pos ht) (B_pos ht) (balance ht J) hm₁ hn₂
  have hr₂ := balanced (B_pos ht) (A_pos ht) (balance ht J).symm hn₁ hm₂
  have hd : 0 < 2*π / ((t.1:ℝ)*Q) := by positivity
  have ea : |X*t.2.1| = (2*π / ((t.1:ℝ)*Q)) * (M*A t) := by
    rw [abs_mul,abs_of_pos hx,A,Int.cast_natAbs,Int.cast_abs]
    unfold X Frequency.step
    ring
  have eb : |Y*t.2.2| = (2*π / ((t.1:ℝ)*Q)) * (N*B t) := by
    rw [abs_mul,abs_of_pos hy,B,Int.cast_natAbs,Int.cast_abs]
    unfold Y Frequency.step
    ring
  have hr : |X*t.2.1| < 4*|Y*t.2.2| := by
    rw [ea,eb,mul_left_comm 4]
    exact mul_lt_mul_of_pos_left hr₁ hd
  have ht' : |Y*t.2.2| < 4*|X*t.2.1| := by
    rw [ea,eb,mul_left_comm 4]
    exact mul_lt_mul_of_pos_left hr₂ hd
  have r₁ := radius hc hs hab hr
  rw [mul_right_comm] at hs
  rw [mul_comm] at hab
  have r₂ := radius hc hs hab ht'
  rw [mul_comm] at hab
  change ¬ Frequency.bad C (X*t.2.1) (Y*t.2.2)
  simp only [Frequency.bad,Frequency.radius,not_or,not_le,max_lt_iff]
  exact ⟨⟨r₁,r₂⟩,hab,by linarith [abs_nonneg (X*t.2.1)],by linarith [abs_nonneg (Y*t.2.2)]⟩

theorem retain (hk : 6 ≤ K J) (hZ : (Q:ℝ)^2*v ≤ K J) (hx : ξ ≤ 1/20)
    (ht : Candidate (Q^2*v) t) (hb : Dyadic.box b (point J Q v t) ≠ 0)
    (hm : Dyadic.scale b.1 < K J*Q*K J^ξ) (hn : Dyadic.scale b.2 < K J*Q*K J^ξ) :
    t.1-1 ∈ Window.moduli (K J) Q v ξ ∧ b ∈ Window.boxes J Q v ξ (t.1-1) ∧
    t.2 ∈ Frequency.kept J Q v (t.1-1) b := by
  have hq := q_pos ht
  have hv := v_pos ht
  have hc := ht.1
  have hw : Window.Data (K J) Q v ξ :=
    ⟨(weight_gt J).le, by exact_mod_cast hq, by exact_mod_cast hv, hZ, hx⟩
  have hr : b ∈ Window.boxes J Q v ξ (t.1-1) := by
    rw [Window.criterion hw,DyadicTail.Removed,Nat.sub_add_cancel hc]
    simp only [not_or,not_le]
    refine ⟨hm,hn,?_⟩
    let C := Frequency.angular v (Dyadic.scale b.1) (Dyadic.scale b.2) t.1
    have hL : K J-1 ≤ 2*C := lower ht hb
    have hC : 0 < C := by linarith
    have hle : K J < 4*C*exp 1 := by
      nlinarith [Real.add_one_le_exp 1]
    rw [Petersson.B,mul_comm]
    have hh := mul_lt_mul_of_pos_right hle (show 0 < (t.1:ℝ) by positivity)
    unfold C Frequency.angular at hh
    apply hh.trans_eq
    field_simp
    ring
  have hs : t.1-1 ∈ Window.moduli (K J) Q v ξ := by
    have hd := (Window.modulus_lt hw hr).le.trans (Nat.le_ceil _)
    exact mem_range.mpr (by exact_mod_cast hd : t.1-1+1 ≤ ⌈Window.bound (K J) Q v ξ⌉₊)
  refine ⟨hs,hr,?_⟩
  rw [Frequency.kept,Nat.sub_add_cancel hc,Frequency.retained,mem_filter]
  exact ⟨coords hk hZ ht hb,frequencies ht hb⟩

theorem recover (hk : 6 ≤ K J) (hZ : (Q:ℝ)^2*v ≤ K J) (hx : ξ ≤ 1/20)
    (ht : Candidate (Q^2*v) t) (hm : (point J Q v t).1 ≤ K J*Q*K J^ξ/2)
    (hn : (point J Q v t).2 ≤ K J*Q*K J^ξ/2) :
    ∑ b ∈ pieces J Q v ξ t, Dyadic.box b (point J Q v t) = 1 := by
  obtain ⟨hx',hy'⟩ := positive ht J
  have hh := Dyadic.unity (point J Q v t) hx' hy'
  refine HasSum.unique (hasSum_sum_of_ne_finset_zero (fun b hb => ?_)) hh
  by_contra h
  have hm' := (Dyadic.cut_support (left_ne_zero_of_mul h)).1
  have hn' := (Dyadic.cut_support (right_ne_zero_of_mul h)).1
  obtain ⟨h₁,h₂,h₃⟩ := retain hk hZ hx ht h (by linarith) (by linarith)
  exact hb (mem_filter.mpr ⟨h₂,h₁,h₃⟩)

end QuadraticTwists.SaddleCut
