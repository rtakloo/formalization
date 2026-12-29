import HilbertMollifierBoundaryStrip

/-! §28, TeX lines 6494–6512 (the sign statement at 6506) and
6573–6584. Every summand defining `x_a` has the sign of `μ(a)`, for
the sharp cutoff and for any nonnegative profile. Hence there is no
cancellation: `|x_a|` is the sum of `τ(b)/N b · N(ab)/φ(ab)` weighted by
the profile, and a smaller nonnegative profile gives a coefficient of
smaller absolute value. In particular the smooth coefficients of `M₀`
and the coefficients of `M - M₀` are dominated by the sharp `|x_a|`
itself, and the three absolute values add. All ideals are prime to `S`
and the cutoff `X` is exact. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Squarefree
open scoped Classical
variable {P : Type} [Fintype P]
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 900000

theorem mob_mul_self (a : Divisor P) : mob a * mob a = 1 := by
  unfold mob
  rw [← prod_mul_distrib]
  exact prod_eq_one fun q _ => by split <;> norm_num

theorem mob_abs (a : Divisor P) : |mob a| = 1 := by
  rw [mob,Finset.abs_prod]
  exact prod_eq_one fun j _ => by split <;> norm_num

theorem mob_rest_mul {a d : Divisor P} (h : submask a d) :
    mob (Hecke.rest a d) * mob d = mob a := by
  unfold mob
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  by_cases ha : a q = true
  · have hd := h q ha
    simp [Hecke.rest,ha,hd]
  · by_cases hd : d q = true <;> simp [Hecke.rest,ha,hd]

/-- The absolute summand `τ(b)/N b · N d/φ(d) · w(d)` with `d = ab`. -/
def absTerm (p : P → ℝ) (w : Divisor P → ℝ) (a d : Divisor P) :=
  divisors (Hecke.rest a d) / index p (Hecke.rest a d) * (index p d / phi p d) * w d

theorem absTerm_nonneg {p : P → ℝ} (hp : ∀ q, 1 < p q) {w : Divisor P → ℝ}
    (a d : Divisor P) (hw : 0 ≤ w d) : 0 ≤ absTerm p w a d := by
  have h1 : 0 ≤ divisors (Hecke.rest a d) := by
    unfold divisors
    exact prod_nonneg fun q _ => by split <;> norm_num
  have h2 (m : Divisor P) : 0 ≤ index p m := by
    unfold index
    exact prod_nonneg fun q _ => by
      split
      · linarith [hp q]
      · norm_num
  have h3 : 0 ≤ phi p d := by
    unfold phi
    exact prod_nonneg fun q _ => by
      split
      · linarith [hp q]
      · norm_num
  unfold absTerm
  exact mul_nonneg (mul_nonneg (div_nonneg h1 (h2 _)) (div_nonneg (h2 _) h3)) hw

theorem x_summand_sign (p : P → ℝ) (w : Divisor P → ℝ) {a d : Divisor P}
    (h : submask a d) :
    mob a * (mob (Hecke.rest a d) *
      (divisors (Hecke.rest a d) / index p (Hecke.rest a d)) * zValue p w d) =
      absTerm p w a d := by
  have e : (mob (Hecke.rest a d) * mob (Hecke.rest a d)) * (mob d * mob d) = 1 := by
    rw [mob_mul_self,mob_mul_self,one_mul]
  rw [← mob_rest_mul h]
  unfold zValue absTerm
  linear_combination
    (divisors (Hecke.rest a d) / index p (Hecke.rest a d) * (index p d / phi p d) * w d) * e

theorem xValue_sign (p : P → ℝ) (w : Divisor P → ℝ) (a : Divisor P) :
    mob a * xValue p w a = ∑ d ∈ univ.filter (submask a), absTerm p w a d := by
  unfold xValue
  rw [mul_sum]
  exact sum_congr rfl fun d hd => x_summand_sign p w (mem_filter.mp hd).2

theorem xValue_abs {p : P → ℝ} (hp : ∀ q, 1 < p q) {w : Divisor P → ℝ}
    (hw : ∀ d, 0 ≤ w d) (a : Divisor P) :
    |xValue p w a| = ∑ d ∈ univ.filter (submask a), absTerm p w a d := by
  have hn : 0 ≤ ∑ d ∈ univ.filter (submask a), absTerm p w a d :=
    sum_nonneg fun d _ => absTerm_nonneg hp a d (hw d)
  rw [← xValue_sign] at hn ⊢
  rw [← abs_of_nonneg hn,abs_mul,mob_abs,one_mul]

theorem xValue_dominated {p : P → ℝ} (hp : ∀ q, 1 < p q) {w v : Divisor P → ℝ}
    (hv : ∀ d, 0 ≤ v d) (hle : ∀ d, v d ≤ w d) (a : Divisor P) :
    |xValue p v a| ≤ |xValue p w a| := by
  rw [xValue_abs hp hv,xValue_abs hp (fun d => (hv d).trans (hle d))]
  refine sum_le_sum fun d _ => ?_
  have h := absTerm_nonneg hp (w := fun _ => (1:ℝ)) a d zero_le_one
  simp only [absTerm,mul_one] at h
  unfold absTerm
  exact mul_le_mul_of_nonneg_left (hle d) h

theorem xValue_abs_add {p : P → ℝ} (hp : ∀ q, 1 < p q) {w v : Divisor P → ℝ}
    (hv : ∀ d, 0 ≤ v d) (hle : ∀ d, v d ≤ w d) (a : Divisor P) :
    |xValue p w a| = |xValue p v a| + |xValue p (fun d => w d - v d) a| := by
  rw [xValue_abs hp hv,xValue_abs hp (fun d => (hv d).trans (hle d)),
    xValue_abs hp (fun d => sub_nonneg.mpr (hle d)),← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold absTerm
  ring

theorem sharp_ideal_sign (S : Set I) (X : ℝ) (a : I) :
    0 ≤ mob (bits (S:=S) (X:=X) a) * sharpIdealX S X a := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  rw [sharpIdealX,xValue_sign]
  refine sum_nonneg fun d _ => absTerm_nonneg hp _ d ?_
  unfold cut
  split <;> norm_num

theorem sharp_ideal_abs (S : Set I) (X : ℝ) (u : Divisor (Places S X)) :
    |sharpIdealX S X (sf u)| =
      ∑ J ∈ (eligible S X).filter (fun J => sf u ∣ J),
        divisors (Hecke.rest u (bits J)) / index normP (Hecke.rest u (bits J)) *
          ((N J:ℝ) / Nat.card (𝓞 F ⧸ J)ˣ) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  have hc (d : Divisor (Places S X)) : 0 ≤ cut (normP (S:=S) (X:=X)) X d := by
    unfold cut
    split <;> norm_num
  rw [sharpIdealX,xValue_abs hp hc,bits_sf]
  unfold eligible
  rw [sum_filter,sum_filter,sum_image (fun _ _ _ _ h => sf_injective h),sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [sf_dvd_mask,bits_sf,sf_norm,sf_totient]
  by_cases hd : index normP d ≤ X
  · rw [if_pos hd]
    by_cases h : submask u d
    · rw [if_pos h,if_pos h,absTerm,cut,if_pos hd,mul_one]
    · rw [if_neg h,if_neg h]
  · rw [if_neg hd]
    by_cases h : submask u d
    · rw [if_pos h,absTerm,cut,if_neg hd,mul_zero]
    · rw [if_neg h]

theorem smooth_ideal_split (hx : 1 < X) {g : ℝ → ℝ}
    (hb : ∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1) (hz : ∀ t, 1 ≤ t → g t = 0) (a : I) :
    let x₀ := xValue normP
      (fun d => g (log (index (normP (S:=S) (X:=X)) d) / log X)) (bits a)
    0 ≤ mob (bits (S:=S) (X:=X) a) * x₀ ∧
    0 ≤ mob (bits (S:=S) (X:=X) a) * stripIdealX S X g a ∧
    |sharpIdealX S X a| = |x₀| + |stripIdealX S X g a| ∧
    |x₀| ≤ |sharpIdealX S X a| ∧ |stripIdealX S X g a| ≤ |sharpIdealX S X a| := by
  intro x₀
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  let v : Divisor (Places S X) → ℝ := fun d => g (log (index normP d) / log X)
  have h1 (d : Divisor (Places S X)) : 1 ≤ index normP d := by
    have h0 : sf d ≠ 0 := prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
    rw [← sf_norm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h0)
  have ht (d : Divisor (Places S X)) : 0 ≤ log (index normP d) / log X :=
    div_nonneg (log_nonneg (h1 d)) (log_pos hx).le
  have hv (d : Divisor (Places S X)) : 0 ≤ v d := (hb _ (ht d)).1
  have hle (d : Divisor (Places S X)) : v d ≤ cut normP X d := by
    unfold cut
    by_cases h : index normP d ≤ X
    · rw [if_pos h]
      exact (hb _ (ht d)).2
    · rw [if_neg h]
      exact (smooth_supported hx hz d (not_le.mp h)).le
  have hs : stripIdealX S X g a =
      xValue normP (fun d => cut normP X d - v d) (bits a) := rfl
  have hadd := xValue_abs_add hp hv hle (bits (S:=S) (X:=X) a)
  refine ⟨?_,?_,hadd,?_,?_⟩
  · change 0 ≤ mob (bits a) * xValue normP v (bits a)
    rw [xValue_sign]
    exact sum_nonneg fun d _ => absTerm_nonneg hp _ d (hv d)
  · rw [hs,xValue_sign]
    exact sum_nonneg fun d _ => absTerm_nonneg hp _ d (sub_nonneg.mpr (hle d))
  · exact xValue_dominated hp hv hle _
  · rw [hs]
    exact xValue_dominated hp (fun d => sub_nonneg.mpr (hle d))
      (fun d => sub_le_self _ (hv d)) _

end QuadraticTwists.Hilbert.Hecke
