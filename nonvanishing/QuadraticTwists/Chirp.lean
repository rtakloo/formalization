import QuadraticTwists.Saddle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Uniform Fourier decay after insertion of a reciprocal quadratic phase -/
noncomputable section
namespace QuadraticTwists.Chirp
open MeasureTheory Filter Topology Real Set


abbrev Family := ℕ → ℝ → ℝ → ℂ
def strip := Icc (1/2:ℝ) 2

structure Test (D : ℕ → ℕ → ℝ) (G : Family) : Prop where
  smooth : ∀ n, Continuous (Function.uncurry (G n))
  support : ∀ n w y, G n w y ≠ 0 → w ∈ strip
  derivative : ∀ n w y, HasDerivAt (fun x => G n x y) (G (n+1) w y) w
  decay : ∀ n m w y, ‖G n w y‖ * (1+|y|)^m ≤ D n m

variable {D : ℕ → ℕ → ℝ} {G : Family}

def power (p : ℕ) : ℝ := -(1/2:ℝ) - p
def shape (p : ℕ) (w : ℝ) := √π * w ^ power p

theorem shape_zero {w : ℝ} (hw : 0 < w) : shape 0 w = √(π/w) := by
  rw [shape,power,Nat.cast_zero,sub_zero,Real.rpow_neg hw.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,
    Real.sqrt_div Real.pi_pos.le]

theorem shape_le (p : ℕ) {w : ℝ} (hw : w ∈ strip) : |shape p w| ≤ shape p (1/2) := by
  have hp : 0 < w := lt_of_lt_of_le (by norm_num) hw.1
  rw [shape,shape,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hw.1
    (by unfold power; linarith [Nat.cast_nonneg (α:=ℝ) p])) (sqrt_nonneg _)

theorem shape_diff (p : ℕ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (shape p) (power p * shape (p+1) w) w := by
  have he : power (p+1) = power p - 1 := by unfold power; push_cast; ring
  unfold shape
  convert ((hasDerivAt_id' w).rpow_const (p:=power p) (Or.inl hw.ne')).const_mul (√π) using 1
  rw [he]
  ring

def wave (a w : ℝ) := Saddle.wave (a/w)

theorem wave_diff (a : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (wave a) (wave a w * ((-a/w^2:ℝ):ℂ) * Complex.I) w := by
  have h := (hasDerivAt_const w a).div (hasDerivAt_id' w) hw.ne'
  have he : HasDerivAt (fun z => a/z) (-a/w^2) w := by simpa using h
  simpa only [wave,Saddle.wave,mul_assoc] using (he.ofReal_comp.mul_const Complex.I).cexp

def amp (G : Family) (n p : ℕ) (a y w : ℝ) : ℂ :=
  (shape p w : ℂ) * G n w y * wave a w

def differentiated (G : Family) (n p : ℕ) (a y w : ℝ) : ℂ :=
  amp G (n+1) p a y w + (power p : ℂ) * amp G n (p+1) a y w -
    ((a:ℂ)*Complex.I) * amp G n (p+2) a y w

theorem Test.out (h : Test D G) (n p : ℕ) (a y : ℝ) {w : ℝ} (hw : w ∉ strip) :
    amp G n p a y w = 0 := by
  have h₀ : G n w y = 0 := by_contra fun hn => hw (h.support n w y hn)
  simp [amp,h₀]

theorem shape_two (p : ℕ) {w : ℝ} (hw : 0 < w) :
    shape (p+2) w = shape p w / w^2 := by
  have he : power (p+2) = power p - 2 := by unfold power; push_cast; ring
  rw [shape,he,Real.rpow_sub hw,Real.rpow_two,shape,mul_div_assoc]

theorem Test.diff (h : Test D G) (n p : ℕ) (a y w : ℝ) :
    HasDerivAt (amp G n p a y) (differentiated G n p a y w) w := by
  by_cases hw : w ∈ strip
  · have hp : 0 < w := lt_of_lt_of_le (by norm_num) hw.1
    unfold amp
    convert ((shape_diff p hp).ofReal_comp.mul (h.derivative n w y)).mul (wave_diff a hp) using 1
    simp only [differentiated,amp,shape_two p hp]
    push_cast
    ring
  · simp only [differentiated,h.out _ _ _ _ hw,mul_zero,zero_add,sub_zero]
    apply (hasDerivAt_const w (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [(show IsClosed strip from isClosed_Icc).isOpen_compl.mem_nhds hw] with x hx
    exact h.out _ _ _ _ hx

def pulse (G : Family) (n p : ℕ) (a y s w : ℝ) : ℂ :=
  amp G n p a y w * Saddle.wave (w*s)

def value (G : Family) (n p : ℕ) (a y s : ℝ) := ∫ w : ℝ, pulse G n p a y s w

theorem Test.integrable (h : Test D G) (n p : ℕ) (a y s : ℝ) :
    Integrable (pulse G n p a y s) := by
  have hc : Continuous (amp G n p a y) :=
    continuous_iff_continuousAt.mpr fun w => (h.diff n p a y w).continuousAt
  have hf : Continuous (pulse G n p a y s) :=
    hc.mul (by unfold Saddle.wave; fun_prop)
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (show IsCompact strip from isCompact_Icc)
  intro x hx
  by_contra hn
  exact hx (by simp [pulse,h.out n p a y hn])

theorem Test.ibp (h : Test D G) (n p : ℕ) (a y s : ℝ) :
    value G n p a y s * ((s:ℂ)*Complex.I) =
      -(value G (n+1) p a y s + (power p : ℂ)*value G n (p+1) a y s -
        ((a:ℂ)*Complex.I)*value G n (p+2) a y s) := by
  let f := amp G n p a y
  let f' := differentiated G n p a y
  let g := fun w : ℝ => Saddle.wave (w*s)
  let g' := fun w => g w * ((s:ℂ)*Complex.I)
  have hg (w : ℝ) : HasDerivAt g (g' w) w := by
    simpa [g,g',Saddle.wave] using
      (((hasDerivAt_id' w).mul_const s).ofReal_comp.mul_const Complex.I).cexp
  have hb : Tendsto (f * g) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (1/2:ℝ)] with w hw
    rw [Pi.mul_apply,show f w = 0 from h.out n p a y (fun hh => not_le.mpr hw hh.1),zero_mul]
  have ht : Tendsto (f * g) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (2:ℝ)] with w hw
    rw [Pi.mul_apply,show f w = 0 from h.out n p a y (fun hh => not_le.mpr hw hh.2),zero_mul]
  have he : f * g' = fun w => pulse G n p a y s w * ((s:ℂ)*Complex.I) := by
    funext w
    simp only [f,g,g',Pi.mul_apply,pulse,mul_assoc]
  have hf : f' * g = fun w =>
      pulse G (n+1) p a y s w + (power p : ℂ) * pulse G n (p+1) a y s w -
        ((a:ℂ)*Complex.I) * pulse G n (p+2) a y s w := by
    funext w
    simp only [f',differentiated,g,Pi.mul_apply,pulse,mul_assoc,sub_mul,add_mul]
  have hi : Integrable (f * g') := by
    rw [he]
    exact (h.integrable n p a y s).mul_const _
  have h₁ := h.integrable (n+1) p a y s
  have h₂ := (h.integrable n (p+1) a y s).const_mul (power p:ℂ)
  have h₃ := (h.integrable n (p+2) a y s).const_mul ((a:ℂ)*Complex.I)
  have h₄ : Integrable (fun w => pulse G (n+1) p a y s w + (power p : ℂ) * pulse G n (p+1) a y s w) := h₁.add h₂
  have hi' : Integrable (f' * g) := by rw [hf]; exact (h₁.add h₂).sub h₃
  have e := integral_mul_deriv_eq_deriv_mul (h.diff n p a y) hg hi hi' hb ht
  change (∫ w : ℝ, (f*g') w) = 0-0 - (∫ w : ℝ, (f'*g) w) at e
  rw [he,hf,sub_self,zero_sub,integral_mul_const,integral_sub h₄ h₃,
    integral_add h₁ h₂,integral_const_mul,integral_const_mul] at e
  exact e

theorem Test.recurrence (h : Test D G) (n p : ℕ) {β : ℝ} (hb : |β| ≤ 1) (y s : ℝ) :
    (1+|s|) * ‖value G n p (β*y^2) y s‖ ≤
      ‖value G n p (β*y^2) y s‖ + ‖value G (n+1) p (β*y^2) y s‖ +
      |power p| * ‖value G n (p+1) (β*y^2) y s‖ +
      (1+|y|)^2 * ‖value G n (p+2) (β*y^2) y s‖ := by
  let a := β*y^2
  have hk : |a| ≤ (1+|y|)^2 := by
    rw [show a = β*y^2 from rfl,abs_mul,abs_pow]
    exact mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2)
      (by positivity) (by norm_num) |>.trans_eq (one_mul _)
  have hi := congrArg norm (h.ibp n p a y s)
  rw [norm_mul,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hi
  have hh := hi.trans_le ((norm_sub_le _ _).trans
    (add_le_add_right (norm_add_le _ _) _))
  simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one] at hh
  have hl := mul_le_mul_of_nonneg_right hk (norm_nonneg (value G n (p+2) a y s))
  dsimp [a] at hh hl
  linarith only [hh,hl]

def cost (D : ℕ → ℕ → ℝ) (n p m : ℕ) :=
  shape p (1/2) * (1+|D n m|)

theorem cost_pos (D : ℕ → ℕ → ℝ) (n p m : ℕ) : 0 < cost D n p m := by
  unfold cost shape
  positivity

theorem Test.pulse_bound (h : Test D G) (n p m : ℕ) (a y s w : ℝ) :
    ‖pulse G n p a y s w‖ * (1+|y|)^m ≤ cost D n p m := by
  by_cases hw : w ∈ strip
  · simp only [pulse,amp,wave,norm_mul,Saddle.wave_norm,mul_one,
      Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (shape_le p hw) ((h.decay n m w y).trans (by linarith [le_abs_self (D n m)]))
      (by positivity) (by unfold shape; positivity)
  · rw [pulse,h.out _ _ _ _ hw,zero_mul,norm_zero,zero_mul]
    exact (cost_pos _ _ _ _).le

theorem Test.base (h : Test D G) (n p m : ℕ) (a y s : ℝ) :
    ‖value G n p a y s‖ * (1+|y|)^m ≤ 2 * cost D n p m := by
  have hv (w : ℝ) (hw : w ∉ strip) : pulse G n p a y s w = 0 := by
    rw [pulse,h.out _ _ _ _ hw,zero_mul]
  rw [value,← setIntegral_eq_integral_of_forall_compl_eq_zero hv]
  have hc := cost_pos D n p m
  have hh (w : ℝ) (_ : w ∈ strip) :
      ‖pulse G n p a y s w‖ ≤ cost D n p m/(1+|y|)^m :=
    (le_div_iff₀ (by positivity)).mpr (h.pulse_bound n p m a y s w)
  refine (mul_le_mul_of_nonneg_right
    (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hh) (by positivity)).trans ?_
  rw [Real.volume_real_Icc]
  rw [mul_right_comm,div_mul_cancel₀ _ (by positivity)]
  norm_num
  linarith

theorem iterated (D : ℕ → ℕ → ℝ) (j n p m : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ G, Test D G → ∀ β : ℝ, |β| ≤ 1 → ∀ y s : ℝ,
    ‖value G n p (β*y^2) y s‖ * (1+|y|)^m * (1+|s|)^j ≤ E := by
  induction j generalizing n p m with
  | zero =>
    refine ⟨2 * cost D n p m,mul_pos two_pos (cost_pos _ _ _ _),?_⟩
    intro G h β _ y s
    simpa using h.base n p m (β*y^2) y s
  | succ j ih =>
    obtain ⟨A,hA,ha⟩ := ih n p m
    obtain ⟨B,hB,hb⟩ := ih (n+1) p m
    obtain ⟨C,hC,hc⟩ := ih n (p+1) m
    obtain ⟨U,hU,hu⟩ := ih n (p+2) (m+2)
    refine ⟨A+B+|power p| * C+U,by positivity,?_⟩
    intro G h β hβ y s
    have hi := mul_le_mul_of_nonneg_right (h.recurrence n p hβ y s)
      (by positivity : 0 ≤ (1+|y|)^m*(1+|s|)^j)
    have hh := add_le_add (add_le_add (add_le_add (ha G h β hβ y s) (hb G h β hβ y s))
      (mul_le_mul_of_nonneg_left (hc G h β hβ y s) (abs_nonneg (power p)))) (hu G h β hβ y s)
    rw [pow_add _ m 2] at hh
    rw [pow_succ _ j]
    linarith only [hi,hh]

theorem Test.full_continuous (h : Test D G) (n p : ℕ) (β s : ℝ) :
    Continuous (fun z : ℝ × ℝ => pulse G n p (β*z.2^2) z.2 s z.1) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hw : z.1 ∈ strip
  · have hp : z.1 ≠ 0 := (lt_of_lt_of_le (by norm_num) hw.1).ne'
    have hc : ContinuousAt (fun p : ℝ × ℝ => G n p.1 p.2) z := (h.smooth n).continuousAt
    unfold pulse amp wave shape Saddle.wave
    fun_prop (disch := first | assumption | exact Or.inl hp)
  · apply (show ContinuousAt (fun _ : ℝ × ℝ => (0:ℂ)) z from continuousAt_const).congr
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((show IsClosed strip from isClosed_Icc).isOpen_compl.mem_nhds hw)] with p hp
    rw [pulse,h.out _ _ _ _ hp,zero_mul]

theorem Test.full_integrable (h : Test D G) (n p : ℕ) (β s : ℝ) :
    Integrable (fun z : ℝ × ℝ => pulse G n p (β*z.2^2) z.2 s z.1)
      ((volume : Measure ℝ).prod volume) := by
  let B := cost D n p 2
  have hi : Integrable (strip.indicator (fun _ : ℝ => B)) := by
    rw [integrable_indicator_iff (show MeasurableSet strip from measurableSet_Icc)]
    exact continuousOn_const.integrableOn_Icc
  apply (hi.mul_prod integrable_inv_one_add_sq).mono' (h.full_continuous n p β s).aestronglyMeasurable
  filter_upwards with z
  by_cases hw : z.1 ∈ strip
  · rw [indicator_of_mem hw,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans
      (h.pulse_bound n p 2 (β*z.2^2) z.2 s z.1)
    nlinarith [sq_abs z.2,abs_nonneg z.2]
  · rw [indicator_of_not_mem hw,zero_mul,pulse,h.out _ _ _ _ hw,zero_mul,norm_zero]

theorem Test.reorder (h : Test D G) (β s : ℝ) :
    (∫ w in Ioi (0:ℝ), ((√(π/w):ℝ):ℂ) *
      (∫ y, G 0 w y * Saddle.wave (β*y^2/w)) * Saddle.wave (w*s)) =
      ∫ y, value G 0 0 (β*y^2) y s := by
  let f := fun w y => pulse G 0 0 (β*y^2) y s w
  have h₁ : (∫ w, ∫ y, f w y) = ∫ y, value G 0 0 (β*y^2) y s :=
    integral_integral_swap (f:=f) (h.full_integrable 0 0 β s)
  have h₂ (w : ℝ) (hw : w ∉ Ioi (0:ℝ)) : (∫ y, f w y) = 0 := by
    have hh : w ∉ strip := fun hs => hw (lt_of_lt_of_le (by norm_num) hs.1)
    simp [f,pulse,h.out _ _ _ _ hh]
  rw [← h₁,← setIntegral_eq_integral_of_forall_compl_eq_zero h₂]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  rw [← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [f,pulse,amp,wave,shape_zero (show 0 < w from hw)]
  ring

theorem decay (D : ℕ → ℕ → ℝ) (j : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ G : ℕ → ℝ → ℝ → ℂ,
    (∀ n, Continuous (Function.uncurry (G n))) →
    (∀ n w y, G n w y ≠ 0 → (1/2:ℝ) ≤ w ∧ w ≤ 2) →
    (∀ n w y, HasDerivAt (fun x => G n x y) (G (n+1) w y) w) →
    (∀ n m w y, ‖G n w y‖ * (1+|y|)^m ≤ D n m) →
    ∀ β : ℝ, |β| ≤ 1 → ∀ s : ℝ,
    ‖∫ w in Ioi (0:ℝ), ((√(π/w):ℝ):ℂ) *
      (∫ y, G 0 w y * Saddle.wave (β*y^2/w)) * Saddle.wave (w*s)‖ ≤ E/(1+|s|)^j := by
  obtain ⟨B,hB,h⟩ := iterated D j 0 0 2
  refine ⟨B*π,by positivity,?_⟩
  intro G hc hs hd hG β hb s
  have ht : Test D G := ⟨hc,hs,hd,hG⟩
  rw [ht.reorder]
  let V := B/(1+|s|)^j
  have h₀ (y : ℝ) : ‖value G 0 0 (β*y^2) y s‖ ≤ V * (1+y^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans
      ((le_div_iff₀ (by positivity : 0 < (1+|s|)^j)).mpr (h G ht β hb y s))
    nlinarith [sq_abs y,abs_nonneg y]
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul V)
    (Eventually.of_forall h₀)).trans_eq ?_
  rw [integral_const_mul,integral_univ_inv_one_add_sq]
  unfold V
  ring

end QuadraticTwists.Chirp
