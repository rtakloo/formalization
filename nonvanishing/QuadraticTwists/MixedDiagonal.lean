import QuadraticTwists.EulerZero
import QuadraticTwists.Diagonal
import QuadraticTwists.Projected
import QuadraticTwists.MixedTrace
import QuadraticTwists.Cost

/-! # The unequal-character diagonal in §9 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedDiagonal
open Real Finset Filter Topology Sieve TraceError Functional EulerZero

def ψ (P : Pair) (m : ℕ) := (P.D₁.value m * P.D₂.value m).re

def term (P : Pair) (u v m : ℕ) :=
  ψ P m / (m:ℝ) * V (left P) (u*m) * V (Joint.second P) (v*m)

def Prefix (P : Pair) (B : ℝ) : Prop :=
  ∀ N : ℕ, |∑ m ∈ Icc 1 N, ψ P m| ≤ B

theorem shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ range N, f (m+1) = ∑ m ∈ Icc 1 N, f m := by
  refine sum_bij' (fun m _ => m+1) (fun m _ => m-1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    exact mem_Icc.mpr ⟨Nat.succ_pos m,mem_range.mp hm⟩
  · intro m hm
    rw [mem_Icc] at hm
    exact mem_range.mpr (show m-1 < N by omega)
  · intro;intro;rfl
  · intro m hm; exact Nat.sub_add_cancel (mem_Icc.mp hm).1
  · intro;intro;rfl

theorem converges (P : Pair) {B : ℝ} (hp : Prefix P B) :
    Tendsto (partialL P) atTop (𝓝 (Lproduct P)) := by
  let f (n : ℕ) := 1/((n:ℝ)+1)
  have ha : Antitone f := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa [f,one_div] using h.inv_tendsto_atTop
  have hb (n : ℕ) : ‖∑ i ∈ range n, ψ P (i+1)‖ ≤ B := by
    rw [Real.norm_eq_abs,shift]
    exact hp n
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete
    (ha.cauchySeq_series_mul_of_tendsto_zero_of_bounded ht hb)
  have hl : Tendsto (partialL P) atTop (𝓝 c) := by
    apply hc.congr
    intro n
    rw [partialL,← shift]
    apply sum_congr rfl
    intro i _
    rw [smul_eq_mul]
    simp [f,ψ,div_eq_mul_inv,mul_comm]
  rwa [Lproduct,hl.limUnder_eq]


def cap (t x : ℝ) := min 1 ((x/t)^2)
def c := costAt 0 2 + costAt 1 2
theorem c_pos : 0 < c := add_pos (cost_pos _ _) (cost_pos _ _)
def D := 2*c+3*c^2
theorem D_pos : 0 < D := by unfold D; have := c_pos; positivity

theorem cap_bound (H : MellinBounds.Inputs) (J : Instance) (hk : 8 ≤ K J)
    {w u x : ℝ} (hu : 0 < u) (hw : u ≤ w) (hx : 0 < x) (i : ℕ) (hi : i ≤ 1) :
    |L J i (u*x)| ≤ c ∧ |R J i (u*x)| ≤ c*cap (K J/w) x := by
  obtain ⟨hl,hr⟩ := LR J u H i 2 (by decide) (by norm_num;exact hk) hu hx
  have hc : costAt i 2 ≤ c := by
    interval_cases i
    · exact le_add_of_nonneg_right (cost_pos _ _).le
    · exact le_add_of_nonneg_left (cost_pos _ _).le
  have hK : 0 < K J := zero_lt_one.trans (weight_gt _)
  have hq : 1 ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have ht : K J/w ≤ T J u := by
    exact (div_le_div_of_nonneg_left hK.le hu hw).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hK.le hq) hu.le)
  refine ⟨hl.trans ((mul_le_of_le_one_right (cost_pos _ _).le (min_le_left _ _)).trans hc),?_⟩
  refine hr.trans (mul_le_mul hc (min_le_min le_rfl ?_) (by positivity) c_pos.le)
  exact pow_le_pow_left₀ (div_nonneg hx.le (T_pos J u hu).le)
    (div_le_div_of_nonneg_left hx.le (div_pos hK (hu.trans_le hw)) ht) _

variable (P : Pair) (u v : ℝ)
def scale := K (left P) / (u+v)
def beta (x : ℝ) := R (left P) 0 (u*x) + L (left P) 0 (u*x) * R (Joint.second P) 0 (v*x)
def delta (x : ℝ) := R (left P) 1 (u*x) + L (left P) 1 (u*x) * R (Joint.second P) 0 (v*x)
    + L (left P) 0 (u*x) * R (Joint.second P) 1 (v*x)

def f (x : ℝ) := -beta P u v x / x
def f' (x : ℝ) := (beta P u v x-delta P u v x) / x^2

theorem diff (hu : 0 < u) (hv : 0 < v) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (f P u v) (f' P u v x) x := by
  have ha := (R_step (left P) u 0 hu hx).add ((L_step (left P) u 0 hu hx).mul
    (R_step (Joint.second P) v 0 hv hx))
  convert ha.neg.div (hasDerivAt_id' x) hx.ne' using 1
  unfold f' beta delta
  field_simp
  ring


theorem pair_bound (H : MellinBounds.Inputs) (hk : 8 ≤ K (left P))
    (hu : 0 < u) (hv : 0 < v) {x : ℝ} (hx : 0 < x) :
    |beta P u v x| ≤ D*cap (scale P u v) x ∧
    |beta P u v x-delta P u v x| ≤ D*cap (scale P u v) x := by
  let t := scale P u v
  have h1 := cap_bound H (left P) hk hu (le_add_of_nonneg_right hv.le) hx 0 (by decide)
  have h2 := cap_bound H (left P) hk hu (le_add_of_nonneg_right hv.le) hx 1 (by decide)
  have h3 := cap_bound H (Joint.second P) hk hv (le_add_of_nonneg_left hu.le) hx 0 (by decide)
  have h4 := cap_bound H (Joint.second P) hk hv (le_add_of_nonneg_left hu.le) hx 1 (by decide)
  have hm {r s : ℝ} (hr : |r| ≤ c) (hs : |s| ≤ c*cap t x) :
      |r*s| ≤ c*(c*cap t x) := by
    rw [abs_mul]
    exact mul_le_mul hr hs (abs_nonneg _) c_pos.le
  have hb : |beta P u v x| ≤ c*cap t x+c*(c*cap t x) :=
    (abs_add_le _ _).trans (add_le_add h1.2 (hm h1.1 h3.2))
  have hd : |delta P u v x| ≤ c*cap t x+c*(c*cap t x)+c*(c*cap t x) :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add h2.2 (hm h2.1 h3.2))) (hm h1.1 h4.2))
  have hh := (abs_sub _ _).trans (add_le_add hb hd)
  have he : c*cap t x+c*(c*cap t x)+(c*cap t x+c*(c*cap t x)+c*(c*cap t x)) =
      D*cap t x := by unfold D;ring
  rw [he] at hh
  exact ⟨hb.trans ((le_add_of_nonneg_right ((abs_nonneg _).trans hd)).trans_eq he),hh⟩


theorem scale_pos (hu : 0 < u) (hv : 0 < v) : 0 < scale P u v :=
  div_pos (zero_lt_one.trans (weight_gt _)) (by positivity)

theorem endpoints (H : MellinBounds.Inputs) (hk : 8 ≤ K (left P))
    (hu : 0 < u) (hv : 0 < v) {x : ℝ} (hx : 0 < x) :
    |f P u v x| ≤ D/scale P u v ∧
    |f' P u v x| ≤ D/(scale P u v)^2 ∧ |f' P u v x| ≤ D/x^2 := by
  obtain ⟨h1,h2⟩ := pair_bound P u v H hk hu hv hx
  have ht := scale_pos P u v hu hv
  have he : cap (scale P u v) x ≤ x/scale P u v := by
    rcases le_total (x/scale P u v) 1 with hl|hl
    · exact (min_le_right _ _).trans (pow_le_of_le_one (by positivity) hl (by decide))
    · exact (min_le_left _ _).trans hl
  rw [f,f',abs_div,abs_neg,abs_of_pos hx,abs_div,abs_of_pos (by positivity : 0 < x^2)]
  have ht' := h1.trans (mul_le_mul_of_nonneg_left he D_pos.le)
  have hl := h2.trans (mul_le_mul_of_nonneg_left
    (show cap (scale P u v) x ≤ (x/scale P u v)^2 from min_le_right _ _) D_pos.le)
  refine ⟨(div_le_div_of_nonneg_right ht' hx.le).trans_eq ?_,
    (div_le_div_of_nonneg_right hl (sq_nonneg _)).trans_eq ?_,
    div_le_div_of_nonneg_right (h2.trans (mul_le_of_le_one_right D_pos.le (min_le_left _ _)))
      (sq_nonneg _)⟩ <;> field_simp <;> ring

theorem difference (H : MellinBounds.Inputs) (hk : 8 ≤ K (left P))
    (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    |f P u v ((n:ℝ)+1+1)-f P u v ((n:ℝ)+1)| ≤
      6*D * (1/(scale P u v + ((n:ℝ)+1)) - 1/(scale P u v + ((n:ℝ)+1+1))) := by
  let x := (n:ℝ)+1
  let t := scale P u v
  have hx : 0 < x := by unfold x; positivity
  have ht : 0 < t := scale_pos P u v hu hv
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := exists_hasDerivAt_eq_slope (f P u v) (f' P u v)
    (show x < x+1 by linarith)
    (fun _ h => (diff P u v hu hv (hx.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => diff P u v hu hv (hx.trans h.1))
  rw [add_sub_cancel_left,div_one] at he
  change |f P u v (x+1)-f P u v x| ≤ 6*D * (1/(t+x) - 1/(t+(x+1)))
  rw [← he]
  obtain ⟨_,hl,hr⟩ := endpoints P u v H hk hu hv (hx.trans hy)
  have hx' : 1 ≤ x := by unfold x; simp
  have a : 0 < t+x := by positivity
  have b : 0 < t+(x+1) := by positivity
  have hd := D_pos
  have hg (z : ℝ) (hz : t ≤ z) (hz' : x ≤ z) :
      D/z^2 ≤ 6*D*(1/(t+x)-1/(t+(x+1))) := by
    have hp := hx.trans_le hz'
    rw [show 1/(t+x)-1/(t+(x+1)) = 1/((t+x)*(t+(x+1))) by field_simp,
      mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show 6*D*z^2 = D*((2*z)*(3*z)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith)
      b.le (by positivity)) hd.le
  rcases le_total x t with h|h
  · exact hl.trans (hg t le_rfl h)
  · exact hr.trans (hg y (h.trans hy.le) hy.le)


theorem finite (H : MellinBounds.Inputs) (hk : 8 ≤ K (left P))
    (hu : 0 < u) (hv : 0 < v) {B : ℝ} (hB : 0 ≤ B) (hp : Prefix P B) (N : ℕ) :
    |∑ n ∈ range N, f P u v ((n:ℝ)+1) * ψ P (n+1)| ≤ 7*D*B/scale P u v := by
  let a (n : ℕ) := f P u v ((n:ℝ)+1)
  let g (n : ℕ) := ψ P (n+1)
  let t := scale P u v
  let b (n : ℕ) := 1/(t+((n:ℝ)+1))
  have ht : 0 < t := scale_pos P u v hu hv
  have hd := D_pos
  have hs (n : ℕ) : |∑ i ∈ range n, g i| ≤ B := by
    unfold g
    rw [shift]
    exact hp n
  have he := Finset.sum_range_by_parts a g N
  simp only [smul_eq_mul] at he
  change |∑ n ∈ range N, a n * g n| ≤ 7*D*B/t
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hf : |a (N-1)| ≤ D/t := (endpoints P u v H hk hu hv (by positivity)).1
  have hdiff (n : ℕ) : |a (n+1)-a n| ≤ 6*D*(b n-b (n+1)) := by
    simpa only [a,b,t,Nat.cast_add,Nat.cast_one] using difference P u v H hk hu hv n
  have htail : |∑ i ∈ range (N-1), (a (i+1)-a i)*(∑ j ∈ range (i+1),g j)| ≤
      (6*D*(1/t))*B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have haux := sum_le_sum (s := range (N-1)) (fun i _ =>
      mul_le_mul (hdiff i) (hs (i+1)) (abs_nonneg _) ((abs_nonneg _).trans (hdiff i)))
    simp_rw [abs_mul]
    apply haux.trans
    rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_range_sub']
    apply mul_le_mul_of_nonneg_right _ hB
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sub_le_self _ (by unfold b; positivity)).trans
      (one_div_le_one_div_of_le ht (le_add_of_nonneg_right (by positivity)))
  exact (add_le_add (mul_le_mul hf (hs N) (abs_nonneg _) (by positivity)) htail).trans_eq
    (by ring)


theorem sample {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    term P u v (m+1) - ψ P (m+1) / ((m+1:ℕ):ℝ) =
      f P u v ((m:ℝ)+1) * ψ P (m+1) := by
  have hu' := SmoothMellin.weight_nat (left P) (Nat.mul_pos hu (Nat.succ_pos m))
  have hv' := SmoothMellin.weight_nat (Joint.second P) (Nat.mul_pos hv (Nat.succ_pos m))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_succ] at hu' hv'
  simp only [term,f,beta,L,R,Function.iterate_zero_apply,hu',hv',Nat.cast_add,Nat.cast_one]
  ring

theorem estimate (H : MellinBounds.Inputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Pair, 8 ≤ K (left P) → ∀ B : ℝ, 0 ≤ B →
      (∀ N : ℕ, |∑ m ∈ Icc 1 N, ψ P m| ≤ B) → ∀ u v : ℕ, 0 < u → 0 < v →
      |(∑' m : ℕ, term P u v m) - Lproduct P| ≤ C * B * ((u:ℝ)+v) / K (left P) := by
  refine ⟨7*D,mul_pos (by norm_num) D_pos,?_⟩
  intro P hk B hB hp u v hu hv
  have hs : Summable (term P u v) := MixedTrace.summable_term P hu hv
  have hz : term P u v 0 = 0 := by simp [term]
  have ha := (summable_nat_add_iff (f := term P u v) 1).mpr hs
  have hl : Tendsto (fun n => ∑ m ∈ range n, term P u v (m+1)) atTop (𝓝 (∑' m, term P u v m)) := by
    rw [hs.tsum_eq_zero_add,hz,zero_add]
    exact ha.hasSum.tendsto_sum_nat
  apply le_of_tendsto ((hl.sub (converges P hp)).abs)
  apply Eventually.of_forall
  intro N
  change |(∑ m ∈ range N, term P u v (m+1)) - partialL P N| ≤ _
  rw [partialL,← shift,← sum_sub_distrib]
  change |∑ m ∈ range N, (term P u v (m+1) - ψ P (m+1) / ((m+1:ℕ):ℝ))| ≤ _
  simp_rw [sample P hu hv]
  apply (finite P u v H hk (by exact_mod_cast hu) (by exact_mod_cast hv) hB hp N).trans_eq
  rw [scale,div_div_eq_mul_div]


theorem pointwise (H : MellinBounds.Inputs) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Pair, 8 ≤ K (left P) → ∀ B : ℝ, 0 ≤ B → Prefix P B →
      ∀ r : ℕ, 0 < r →
        |MixedTrace.error P r| / √(r:ℝ) ≤ C*B*tau r/K (left P) := by
  obtain ⟨C,hC,h⟩ := estimate H
  refine ⟨8*C,by positivity,?_⟩
  intro P hk B hB hp r hr
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hK : 0 < K (left P) := by linarith
  have ht : (r.divisors.card:ℝ) ≤ tau r := by
    unfold tau
    apply Nat.cast_le.mpr
    rw [← Nat.image_fst_divisorsAntidiagonal]
    exact card_image_le
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ 8*C*B by positivity)) hK.le)
  rw [MixedTrace.error_formula,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)) (by norm_num))
  rw [Finset.sum_div,Finset.mul_sum,
      show 8*C*B*(r.divisors.card:ℝ)/K (left P) =
        ∑ _u ∈ r.divisors, 8*C*B/K (left P) by rw [sum_const,nsmul_eq_mul];ring]
  apply sum_le_sum
  intro u hu
  obtain ⟨hu',hv⟩ := MixedTrace.indices hu
  have h1 := MixedTrace.constant_bound P u (r/u)
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1] at h1
  have h2 : |(∑' m, MixedTrace.term P u (r/u) m) - Lproduct P| ≤
      C*B*((u:ℝ)+(↑(r/u):ℝ))/K (left P) := h P hk B hB hp u (r/u) hu' hv
  have h3 : (u:ℝ)+(↑(r/u):ℝ) ≤ 2*(r:ℝ) := by
    have hl : (u:ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd hr (Nat.mem_divisors.mp hu).1
    have hm : (↑(r/u):ℝ) ≤ r := by exact_mod_cast Nat.div_le_self r u
    linarith
  rw [abs_mul]
  have h4 := h2.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h3 (by positivity)) hK.le)
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul h1 h4 (abs_nonneg _) (by positivity)) (Real.sqrt_nonneg _)) (by norm_num))
  apply le_of_eq
  field_simp
  ring_nf
  rw [Real.sq_sqrt hr'.le]
  ring


theorem weighted (H : MellinBounds.Inputs) (hd : Cost.DivisorBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Pair, 8 ≤ K (left P) → ∀ B : ℝ, 0 ≤ B → Prefix P B →
      ∀ X : ℝ, 1 ≤ X → Aggregate.weighted X (MixedTrace.error P) ≤
        C*B*X^(1+ε)/K (left P) := by
  obtain ⟨A,hA,ha⟩ := pointwise H
  obtain ⟨D,hD,h⟩ := hd ε hε
  refine ⟨A*D,by positivity,?_⟩
  intro P hk B hB hp X hX
  have hx : 0 < X := by linarith
  have hK : 0 < K (left P) := by linarith
  unfold Aggregate.weighted
  have hu (r : ℕ) (hr : r ∈ Aggregate.indices X) :
      |MixedTrace.error P r| / √(r:ℝ) ≤ A*B*(D*X^ε)/K (left P) := by
    have hr' := (mem_Icc.mp hr).1
    exact (ha P hk B hB hp r hr').trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((h r hr').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg r) (Aggregate.le_index hr hx.le)
          hε.le) hD.le)) (by positivity)) hK.le)
  apply (sum_le_sum hu).trans
  rw [sum_const,nsmul_eq_mul,Real.rpow_add hx,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (Aggregate.card_indices hx.le)
    (by positivity : 0 ≤ A*B*(D*X^ε)/K (left P))).trans_eq (by ring)


open MeasureTheory

theorem derivative_l1 (H : MellinBounds.Inputs) (hk : 8 ≤ K (left P))
    (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (f' P u v) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0:ℝ), |f' P u v x|) ≤ 2*D*(u+v)/K (left P) := by
  have hc : ContinuousOn (f' P u v) (Set.Ioi 0) := by
    intro x hx
    have ha (i : ℕ) := (R_step (left P) u i hu (x := x) hx).continuousAt
    have hb (i : ℕ) := (L_step (left P) u i hu (x := x) hx).continuousAt
    have he (i : ℕ) := (R_step (Joint.second P) v i hv (x := x) hx).continuousAt
    exact (((ha 0).add ((hb 0).mul (he 0))).sub
      (((ha 1).add ((hb 1).mul (he 0))).add ((hb 0).mul (he 1))) |>.div
        (continuousAt_id.pow 2) (pow_ne_zero 2 (ne_of_gt hx))).continuousWithinAt
  have h := l1_generic (f' P u v) hc (j := 1) le_rfl D_pos (scale_pos P u v hu hv)
    (fun _ hx => (endpoints P u v H hk hu hv hx).2.1)
    (fun _ hx => (endpoints P u v H hk hu hv hx).2.2)
  rw [pow_one,scale,div_div_eq_mul_div] at h
  exact h

end QuadraticTwists.Arithmetic.MixedDiagonal
