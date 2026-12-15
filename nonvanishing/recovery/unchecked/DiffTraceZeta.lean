import QuadraticTwists.DiffTraceJet
import QuadraticTwists.CrossWidth
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity

/-! In §21.1 the normalized, pole-removed incomplete zeta function tends
to 1 uniformly on the unit disc in the scaled coordinate. This implies
coefficientwise convergence including all differentiated residue terms. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Filter Topology Finset QuadraticTwists.Exceptions

/-- The normalized factor (1-p^(-1-z/T))/(1-1/p). -/
def deletion (p : ℕ) (T : ℝ) (z : ℂ) :=
  1 + (1 - Complex.exp (-((Real.log p/T : ℝ) : ℂ)*z))/((p:ℂ)-1)

theorem deletion_bound {q p : ℕ} {T : ℝ} {z : ℂ} (hT : 0 < T)
    (hp : p ∈ q.primeFactors) (hq : (q:ℝ) ≤ Real.exp T) (hz : ‖z‖ ≤ 1) :
    ‖deletion p T z - 1‖ ≤ 4/T * (Real.log p / p) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hu : Real.log p ≤ T := by
    rw [← Real.log_exp T]
    exact Real.log_le_log (by linarith) ((Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)).trans hq)
  have hs : ‖-((Real.log p/T : ℝ):ℂ)*z‖ ≤ Real.log p/T := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hz
  have he := (Complex.norm_exp_sub_one_le (hs.trans ((div_le_one hT).mpr hu))).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hd : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [deletion,add_sub_cancel_left,norm_div,hd,norm_sub_rev,div_le_iff₀ (by linarith)]
  refine he.trans ?_
  have hp0 : 0 < (p:ℝ) := by linarith
  field_simp
  rw [div_le_div_iff₀ hT (by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg hl hT.le) (sub_nonneg.mpr h)]

def pole (z : ℂ) := if z = 0 then (1:ℂ) else z * riemannZeta (1+z)

theorem pole_diff : Differentiable ℂ pole := by
  have hd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ pole z := by
    intro z hz
    have hz' : 1+z ≠ 1 := by simpa using hz
    have hf : DifferentiableAt ℂ (fun w : ℂ => w * riemannZeta (1+w)) z :=
      differentiableAt_id.mul ((differentiableAt_riemannZeta hz').comp z (by fun_prop :
        DifferentiableAt ℂ (fun w : ℂ => 1+w) z))
    exact hf.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw using if_neg hw)
  intro z
  by_cases hz : z = 0
  · subst z
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Eventually.mono self_mem_nhdsWithin hd) ?_).differentiableAt
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp riemannZeta_residue_one ε hε
    refine ⟨δ,hδ,?_⟩
    intro w hw
    by_cases h : w = 0
    · simpa [h] using hε
    have hh := hb (Set.mem_compl_singleton_iff.mpr (show 1+w ≠ 1 by simpa using h))
      (by simpa using hw)
    simpa [pole,h] using hh
  exact hd z hz

def stripped (q : ℕ) (T : ℝ) (z : ℂ) :=
  pole (z/T) * ∏ p ∈ q.primeFactors, deletion p T z

theorem stripped_diff (q : ℕ) (T : ℝ) : Differentiable ℂ (stripped q T) := by
  apply Differentiable.mul (pole_diff.comp (differentiable_id.div_const _))
  apply Differentiable.finset_prod
  intro p _
  unfold deletion
  fun_prop

variable {T : ℕ → ℝ} {q : ℕ → ℕ}

theorem deletion_rate (ht : Tendsto T atTop atTop)
    (hq : ∀ᶠ n in atTop, q n ≠ 0 ∧ (q n:ℝ) ≤ Real.exp (T n)) :
    Tendsto (fun n => 4/T n * (4 * Real.log 2 * Ratio.splitJ (q n) + Real.log 2)) atTop (𝓝 0) := by
  let J (n : ℕ) : ℝ := Ratio.splitJ (q n)
  have hj : Tendsto (fun n => (J n / T n)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ ht.inv_tendsto_atTop
    filter_upwards [ht.eventually (eventually_gt_atTop 0),hq,
      PairEuler.MovingPair.width_bound (θ:=1) (B:=1) (by norm_num) (by norm_num)
        (Real.tendsto_exp_atTop.comp ht)] with n hn hq' hw
    specialize hw _ hq'.1 (by simpa using hq'.2)
    rw [Pi.inv_apply,div_pow,div_le_iff₀ (by positivity),sq (T n),← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
    simpa [J] using hw
  have hj' : Tendsto (fun n => J n/T n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun n => Real.sqrt ((J n/T n)^2)) atTop (𝓝 0) from by simpa using hj.sqrt)
    · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
      unfold J; positivity
    · exact Eventually.of_forall fun n => by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
  convert ((hj'.const_mul (16 * Real.log 2)).add
    (ht.inv_tendsto_atTop.const_mul (4 * Real.log 2))) using 1
  · funext n; dsimp [J]; ring
  · ring

theorem stripped_uniform (ht : Tendsto T atTop atTop)
    (hq : ∀ᶠ n in atTop, q n ≠ 0 ∧ (q n:ℝ) ≤ Real.exp (T n)) :
    TendstoUniformlyOn (fun n => stripped (q n) (T n)) (fun _ => 1) atTop (Metric.ball 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨A,hA,ha⟩ := Ratio.zeta_pole_uniform 1 (show 0 < ε/4 by positivity)
  have hr := (deletion_rate ht hq).rexp
  rw [Real.exp_zero] at hr
  filter_upwards [ht.eventually (eventually_ge_atTop A),hq,
    hr.eventually (gt_mem_nhds (show (1:ℝ) < 1+min 1 (ε/4) by
      have : 0 < min 1 (ε/4) := by positivity
      linarith))] with n hn hq' he
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa using (Metric.mem_ball.mp hz).le
  have ht' := hA.trans_le hn
  have hp : ‖pole (z/T n) - 1‖ ≤ ε/4 := by
    by_cases h : z = 0
    · simp [pole,h]; positivity
    simp only [pole,if_neg (div_ne_zero h (by exact_mod_cast ht'.ne' : (T n:ℂ) ≠ 0))]
    exact ha _ hn z h hz'
  let P := ∏ p ∈ (q n).primeFactors, deletion p (T n) z
  have hP : ‖P-1‖ ≤ min 1 (ε/4) := by
    apply (Ratio.prod_sub_one_le (q n).primeFactors (fun p => deletion p (T n) z)).trans
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    refine le_trans (Real.exp_le_exp.mpr ?_) he.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Ratio.primeFactors_logrecip (q n)) (by positivity))
    rw [Finset.mul_sum]
    exact sum_le_sum fun p h => deletion_bound ht' h hq'.2 hz'
  have hb : ‖P‖ ≤ 2 := by
    linarith [norm_sub_norm_le P 1, norm_one (α := ℂ), (le_min_iff.mp hP).1]
  rw [dist_comm,dist_eq_norm,stripped]
  change ‖pole (z/T n) * P - 1‖ < ε
  rw [show pole (z/T n) * P - 1 = (pole (z/T n)-1)*P + (P-1) by ring]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul]
  linarith [(le_min_iff.mp hP).2,mul_le_mul hp hb (norm_nonneg P) (by positivity)]

def jet (f : ℂ → ℂ) (i : ℕ) : ℝ := (iteratedDeriv i f 0).re / i.factorial

theorem jet_limit {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hu : TendstoUniformlyOn F f atTop (Metric.ball 0 1))
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (Metric.ball 0 1)) :
    converges (fun n => jet (F n)) (jet f) := by
  have h (i : ℕ) : TendstoLocallyUniformlyOn (fun n => iteratedDeriv i (F n))
      (iteratedDeriv i f) atTop (Metric.ball 0 1) ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (iteratedDeriv i (F n)) (Metric.ball 0 1) := by
    induction i with
    | zero => simpa using And.intro hu.tendstoLocallyUniformlyOn hd
    | succ i ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨ih.1.deriv ih.2 Metric.isOpen_ball,
        ih.2.mono fun _ h' => h'.deriv Metric.isOpen_ball⟩
  intro i
  exact (Complex.continuous_re.continuousAt.tendsto.comp
    ((h i).1.tendsto_at (Metric.mem_ball_self (by norm_num)))).div_const _

theorem jet_one : jet (fun _ => 1) = delta := by
  have h (i : ℕ) : iteratedDeriv (i+1) (fun _ : ℂ => (1:ℂ)) = fun _ => 0 := by
    induction i with
    | zero => ext; simp [iteratedDeriv_succ]
    | succ i ih => rw [iteratedDeriv_succ,ih]; ext; simp
  funext i
  cases i with
  | zero => simp [jet,delta]
  | succ i => simp [jet,delta,h]

theorem zeta_limit (ht : Tendsto T atTop atTop)
    (hq : ∀ᶠ n in atTop, q n ≠ 0 ∧ (q n:ℝ) ≤ Real.exp (T n)) :
    converges (fun n => jet (stripped (q n) (T n))) delta := by
  rw [← jet_one]
  exact jet_limit (stripped_uniform ht hq)
    (Eventually.of_forall fun _ => (stripped_diff _ _).differentiableOn)

end QuadraticTwists.DiffTrace
