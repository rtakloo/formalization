import QuadraticTwists.RadialDecay

/-! # Direct proof of the directional integration-by-parts estimate
Slice in direction (1,1), then perform the integration on each line.
Each new numerator in the recursion carries one more power of the
size of the first phase derivative, the denominator two more powers. -/
noncomputable section
namespace QuadraticTwists.Frequency.Radial
open Real MeasureTheory Filter Topology Set

abbrev Seq := ℕ → ℝ → ℂ
def Diff (F : Seq) := ∀ n x, HasDerivAt (F n) (F (n+1) x) x
def next (F : Seq) : Seq := fun n => F (n+1)
def prod (F G : Seq) : Seq
  | 0 => fun x => F 0 x * G 0 x
  | n+1 => fun x => prod (next F) G n x + prod F (next G) n x

variable {F G : Seq} {S : Set ℝ} {w : ℝ → ℂ} {R : ℝ}
variable {D : ℕ → ℝ} {j : ℕ}

theorem Diff.next_of (hf : Diff F) : Diff (next F) := fun n => hf (n+1)

theorem Diff.prod_of (hf : Diff F) (hg : Diff G) : Diff (prod F G) := by
  intro n x
  induction n generalizing F G with
  | zero => exact (hf 0 x).mul (hg 0 x)
  | succ n ih => exact (ih hf.next_of hg).add (ih hf hg.next_of)

theorem prod_bound (n : ℕ) (x : ℝ) {X Y : ℝ}
    (_hx : 0 ≤ X) (_hy : 0 ≤ Y)
    (hf : ∀ i, ‖F i x‖ ≤ D i * X) (hg : ∀ i, ‖G i x‖ ≤ Y) :
    ‖prod F G n x‖ ≤ Amplitude.leibniz n D (fun _ => 1) * (X*Y) := by
  induction n generalizing F G D with
  | zero =>
    rw [prod,Amplitude.leibniz,norm_mul,mul_one,← mul_assoc]
    exact mul_le_mul (hf 0) (hg 0) (norm_nonneg _) ((norm_nonneg _).trans (hf 0))
  | succ n ih =>
    rw [prod,Amplitude.leibniz,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ih (F:=next F) (D:=Amplitude.tail D) (fun i => hf (i+1)) hg
    · exact ih (G:=next G) hf (fun i => hg (i+1))

def adv (j : ℕ) (F G : Seq) : Seq := fun n x =>
  prod (next F) G n x - ↑(2*j+1) * prod F (next G) n x

def cost (j : ℕ) (D : ℕ → ℝ) (n : ℕ) :=
  Amplitude.leibniz n (Amplitude.tail D) (fun _ => 1) +
    ((2*j+1:ℕ) : ℝ)*Amplitude.leibniz n D (fun _ => 1)

structure Phase (G : Seq) (w : ℝ → ℂ) (S : Set ℝ) (R : ℝ) : Prop where
  closed : IsClosed S
  box : S ⊆ Icc (-1) 1
  pos : 0 < R
  diff : Diff G
  wave : ∀ x, HasDerivAt w (w x * G 0 x) x
  unit : ∀ x, ‖w x‖ = 1
  lower : ∀ x ∈ S, R ≤ ‖G 0 x‖
  upper : ∀ x ∈ S, ∀ n, ‖G n x‖ ≤ ‖G 0 x‖

structure Test (F G : Seq) (S : Set ℝ) (D : ℕ → ℝ) (j : ℕ) : Prop where
  diff : Diff F
  van : ∀ x ∉ S, F 0 x = 0
  size : ∀ x ∈ S, ∀ n, ‖F n x‖ ≤ D n * ‖G 0 x‖ ^ j

theorem Phase.ne (h : Phase G w S R) {x : ℝ} (hx : x ∈ S) : G 0 x ≠ 0 :=
  norm_pos_iff.mp (h.pos.trans_le (h.lower x hx))

theorem Test.step (h : Phase G w S R) (f : Test F G S D j) :
    Test (adv j F G) G S (cost j D) (j+1) := by
  constructor
  · exact fun n x => ((f.diff.next_of.prod_of h.diff) n x).sub
      (((f.diff.prod_of h.diff.next_of) n x).const_mul _)
  · intro x hx
    have hz : F 0 =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h.closed.isOpen_compl.mem_nhds hx] with y hy
      exact f.van y hy
    have h₁ : F 1 x = 0 :=
      (f.diff 0 x).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq hz)
    simp [adv,prod,next,h₁,f.van x hx]
  · intro x hx n
    have h₁ := prod_bound (F:=next F) (G:=G) (D:=Amplitude.tail D) n x
      (pow_nonneg (norm_nonneg (G 0 x)) j) (norm_nonneg _) (fun i => f.size x hx (i+1)) (h.upper x hx)
    have h₂ := prod_bound (F:=F) (G:=next G) n x
      (pow_nonneg (norm_nonneg (G 0 x)) j) (norm_nonneg _) (f.size x hx) (fun i => h.upper x hx (i+1))
    unfold adv cost
    rw [pow_succ,add_mul,mul_assoc (↑(2*j+1:ℕ):ℝ)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_natCast]
    exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))

def quotient (F G : Seq) (m : ℕ) (x : ℝ) := F 0 x / (G 0 x)^m

theorem pow_diff {g : ℝ → ℂ} {x : ℝ} {z : ℂ} (hg : HasDerivAt g z x) (n : ℕ) :
    HasDerivAt (fun y => g y ^ (n+1)) (↑(n+1:ℕ)*g x^n*z) x := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    simp_rw [pow_succ _ (n+1)]
    convert ih.mul hg using 1
    push_cast
    rw [pow_succ]
    ring

theorem Test.div_diff (h : Phase G w S R) (f : Test F G S D j) (x : ℝ) :
    HasDerivAt (quotient F G (2*j+1)) (quotient (adv j F G) G (2*(j+1)) x) x := by
  by_cases hx : x ∈ S
  · have hn := h.ne hx
    simp only [quotient,adv,prod,next]
    convert (f.diff 0 x).div (pow_diff (h.diff 0 x) (2*j)) (pow_ne_zero _ hn) using 1
    rw [show 2*(j+1) = 2*j+1+1 by omega,pow_succ _ (2*j+1),pow_succ _ (2*j)]
    field_simp
    ring
  · rw [quotient,(f.step h).van x hx,zero_div]
    apply (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [h.closed.isOpen_compl.mem_nhds hx] with y hy
    simp [quotient,f.van y hy]

theorem Test.div_cont (h : Phase G w S R) (f : Test F G S D j) (m : ℕ) :
    Continuous (quotient F G m) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ S
  · exact (f.diff 0 x).continuousAt.div ((h.diff 0 x).continuousAt.pow m) (pow_ne_zero _ (h.ne hx))
  · have hz : quotient F G m =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      filter_upwards [h.closed.isOpen_compl.mem_nhds hx] with y hy
      simp [quotient,f.van y hy]
    exact continuousAt_const.congr hz.symm

theorem Test.out (h : Phase G w S R) (f : Test F G S D j) (m : ℕ) :
    ∀ x ∉ Icc (-1:ℝ) 1, quotient F G m x * w x = 0 := by
  intro x hx
  simp [quotient,f.van x (mt (@h.box x) hx)]

theorem Test.int (h : Phase G w S R) (f : Test F G S D j) (m : ℕ) :
    Integrable (fun x => quotient F G m x * w x) := by
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun x => (h.wave x).continuousAt
  exact ((f.div_cont h m).mul hw).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
      (fun x hx => by_contra fun ho => hx (f.out h m x ho)))

def piece (j : ℕ) (F G : Seq) (w : ℝ → ℂ) := ∫ x : ℝ, quotient F G (2*j) x * w x

theorem Test.ibp (h : Phase G w S R) (f : Test F G S D j) :
    piece j F G w = -piece (j+1) (adv j F G) G w := by
  have ht : Tendsto (quotient F G (2*j+1) * w) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (f.out h _ x (fun e => not_le.mpr hx e.2)).symm
  have hb : Tendsto (quotient F G (2*j+1) * w) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-1:ℝ)] with x hx
    exact (f.out h _ x (fun e => not_le.mpr hx e.1)).symm
  have he : (quotient F G (2*j+1) * (fun x => w x * G 0 x)) =
      fun x => quotient F G (2*j) x * w x := by
    funext x
    by_cases hx : x ∈ S
    · have hn := h.ne hx
      simp only [Pi.mul_apply,quotient,pow_succ]
      field_simp
      ring
    simp [quotient,f.van x hx]
  have hi : Integrable (quotient F G (2*j+1) * (fun x => w x * G 0 x)) := by
    rw [he]
    exact f.int h _
  have ht' := integral_mul_deriv_eq_deriv_mul (f.div_diff h) h.wave hi
    ((f.step h).int h _) hb ht
  change (∫ x : ℝ, (quotient F G (2*j+1) * (fun x => w x * G 0 x)) x) = _ at ht'
  rw [he,sub_self,zero_sub] at ht'
  exact ht'

theorem Test.base (h : Phase G w S R) (f : Test F G S D j) :
    ‖piece j F G w‖ ≤ 2*|D 0| / R^j := by
  rw [piece,← setIntegral_eq_integral_of_forall_compl_eq_zero (f.out h (2*j))]
  have h₀ := h.pos
  have hh (x : ℝ) (_ : x ∈ Icc (-1:ℝ) 1) :
      ‖quotient F G (2*j) x * w x‖ ≤ |D 0|/R^j := by
    by_cases hx : x ∈ S
    · have hn := h₀.trans_le (h.lower x hx)
      rw [quotient,norm_mul,h.unit,mul_one,norm_div,norm_pow,two_mul,pow_add]
      apply le_trans _ (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos h₀ j)
        (pow_le_pow_left₀ h₀.le (h.lower x hx) j))
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((f.size x hx 0).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        (by positivity)
    rw [quotient,f.van x hx,zero_div,zero_mul,norm_zero]
    positivity
  refine (norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top) hh).trans_eq ?_
  rw [Real.volume_real_Icc]
  norm_num
  ring

theorem line_nat (n j : ℕ) (D : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F G : Seq) (w : ℝ → ℂ) (S : Set ℝ) (R : ℝ),
      Phase G w S R → Test F G S D j → ‖piece j F G w‖ ≤ C/R^(n+j) := by
  induction n generalizing j D with
  | zero =>
    refine ⟨2*|D 0|+1,by positivity,?_⟩
    intro F G w S R h f
    rw [zero_add]
    exact (f.base h).trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg h.pos.le j))
  | succ n ih =>
    obtain ⟨C,hC,hc⟩ := ih (j+1) (cost j D)
    refine ⟨C,hC,?_⟩
    intro F G w S R h f
    rw [f.ibp h,norm_neg,show n.succ+j=n+(j+1) by omega]
    exact hc _ _ _ _ _ h (f.step h)

theorem line (s : ℝ) (hs : 0 < s) (D : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F G : Seq) (w : ℝ → ℂ) (S : Set ℝ) (R : ℝ),
      Phase G w S R → Test F G S D 0 →
      ‖∫ x : ℝ, F 0 x * w x‖ ≤ C * R^(-s) := by
  obtain ⟨C,hC,h⟩ := line_nat ⌈s⌉₊ 0 D
  refine ⟨C+2*|D 0|,by positivity,?_⟩
  intro F G w S R hw hf
  have he : (∫ x : ℝ, F 0 x * w x) = piece 0 F G w := by simp [piece,quotient]
  rw [he,Real.rpow_neg hw.pos.le,← div_eq_mul_inv]
  have hp := hw.pos
  rcases le_total 1 R with hr|hr
  · have h₀ := Real.rpow_le_rpow_of_exponent_le hr (Nat.le_ceil s)
    rw [Real.rpow_natCast] at h₀
    exact (h _ _ _ _ _ hw hf).trans (div_le_div₀
      (by positivity) (by linarith [abs_nonneg (D 0)]) (by positivity) (by simpa using h₀))
  · have h₀ := Real.rpow_le_one hp.le hr hs.le
    refine (hf.base hw).trans ?_
    rw [pow_zero]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) h₀

def region (b : ℝ) : Set ℝ := {x | band (x,x+b)}

theorem region_closed (b : ℝ) : IsClosed (region b) := by
  change IsClosed (({x : ℝ | 1/2 ≤ exp x}) ∩
    ({x : ℝ | exp x ≤ 2} ∩ ({x : ℝ | 1/2 ≤ exp (x+b)} ∩ {x : ℝ | exp (x+b) ≤ 2})))
  exact (isClosed_le continuous_const Real.continuous_exp).inter
    ((isClosed_le Real.continuous_exp continuous_const).inter
      ((isClosed_le continuous_const (Real.continuous_exp.comp ((continuous_id'.add (continuous_const (y:=b)))))).inter
        (isClosed_le (Real.continuous_exp.comp ((continuous_id'.add (continuous_const (y:=b))))) continuous_const)))

theorem extent {x : ℝ} (hl : 1/2 ≤ exp x) (hu : exp x ≤ 2) : x ∈ Icc (-1:ℝ) 1 := by
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have h₁ := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<1/2)).mpr hl
  have h₃ := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mpr hu
  rw [one_div,Real.log_inv] at h₁
  constructor <;> linarith

theorem axes {p : ℝ × ℝ} (hp : band p) :
    p.1 ∈ Icc (-1:ℝ) 1 ∧ p.2 ∈ Icc (-1:ℝ) 1 :=
  ⟨extent hp.1 hp.2.1,extent hp.2.2.1 hp.2.2.2⟩

theorem shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (x b : ℝ) (v : E)
    (h : HasDerivAt (fun s => f (slice (x,x+b) radialDirection s)) v 0) :
    HasDerivAt (fun y => f (y,y+b)) v x := by
  have H := h.scomp_of_eq x ((hasDerivAt_id' x).sub_const x) (by simp)
  have e : (fun s => f (slice (x,x+b) radialDirection s)) ∘ (fun y => y-x) =
      (fun y => f (y,y+b)) := by
    funext y
    simp [slice,radialDirection]
    congr 2
    ring
  rw [e,one_smul] at H
  exact H

theorem test_slice {W : ℝ × ℝ → ℂ} (h : RadialTest W D) (b : ℝ) (G : Seq) :
    ∃ F : Seq, Test F G (region b) D 0 ∧ ∀ x, F 0 x = W (x,x+b) := by
  obtain ⟨_,hw,F,h₀,hf,hF⟩ := h
  refine ⟨fun n x => F n (x,x+b),⟨fun n x => shift (F n) x b _ (hf n _),?_,?_⟩,?_⟩
  · intro x hx
    rw [h₀]
    exact by_contra fun hn => hx (hw _ hn)
  · intro x _ n
    simpa using hF n (x,x+b)
  · intro x
    exact congrFun h₀ _

theorem phase_slice {g : ℕ → ℝ × ℝ → ℝ} (hg : Jet radialDirection g) (hr : 0 < R)
    (hd : ∀ p, band p → R ≤ |g 1 p| ∧ ∀ n, |g (n+1) p| ≤ |g 1 p|) (b : ℝ) :
    Phase (fun n x => (g (n+1) (x,x+b):ℂ) * Complex.I)
      (fun x => Saddle.wave (g 0 (x,x+b))) (region b) R := by
  have h (n : ℕ) (x : ℝ) := shift (g n) x b _ (hg n _)
  refine ⟨region_closed b,fun _ hx => (axes hx).1,hr,?_,?_,fun _ => Saddle.wave_norm _,?_,?_⟩
  · exact fun n x => ((h (n+1) x).ofReal_comp).mul_const Complex.I
  · exact fun x => (((h 0 x).ofReal_comp).mul_const Complex.I).cexp
  · intro x hx
    simpa [Complex.norm_real,Real.norm_eq_abs] using (hd (x,x+b) hx).1
  · intro x hx n
    simpa [Complex.norm_real,Real.norm_eq_abs] using (hd (x,x+b) hx).2 n

theorem shear {f : ℝ × ℝ → ℂ} (hc : Continuous f) (hf : ∀ p, f p ≠ 0 → band p) :
    (∫ p : ℝ × ℝ, f p) = ∫ b : ℝ, ∫ x : ℝ, f (x,x+b) := by
  have hi : Integrable f := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(-1:ℝ)) (b:=1)))
      (fun p hp => axes (hf p hp)))
  let g := fun x b : ℝ => f (x,x+b)
  have hg : Integrable (Function.uncurry g) ((volume : Measure ℝ).prod volume) := by
    have hh : Continuous (Function.uncurry g) :=
      hc.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))
    refine hh.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(-2:ℝ)) (b:=2))) ?_)
    intro p hp
    have hx := axes (hf (p.1,p.1+p.2) hp)
    refine ⟨hx.1,?_⟩
    rcases hx with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    change -2 ≤ p.2 ∧ p.2 ≤ 2
    dsimp at *
    constructor <;> linarith
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi,← integral_integral_swap hg]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (integral_add_left_eq_self (fun y => f (x,y)) x).symm)

theorem direct : RadialIBP := by
  intro D s hs
  obtain ⟨C,hC,h⟩ := line s hs D
  refine ⟨4*C,by positivity,?_⟩
  intro W hw g hg hc R hr hd
  let f : ℝ × ℝ → ℂ := fun p => W p * Saddle.wave (g 0 p)
  have cf : Continuous f := hw.1.mul (by unfold Saddle.wave; fun_prop)
  have sf : ∀ p, f p ≠ 0 → band p := fun p hp => hw.2.1 p (left_ne_zero_of_mul hp)
  change ‖∫ p : ℝ × ℝ, f p‖ ≤ _
  rw [shear cf sf]
  have hv (b : ℝ) (hb : b ∉ Icc (-2:ℝ) 2) : (∫ x : ℝ, f (x,x+b)) = 0 := by
    have hz (x : ℝ) : f (x,x+b) = 0 := by
      by_contra hn
      obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := axes (sf (x,x+b) hn)
      dsimp at *
      exact hb ⟨by linarith,by linarith⟩
    simp [hz]
  have hi (b : ℝ) (_ : b ∈ Icc (-2:ℝ) 2) :
      ‖∫ x : ℝ, f (x,x+b)‖ ≤ C*R^(-s) := by
    let G : Seq := fun n x => (g (n+1) (x,x+b):ℂ) * Complex.I
    obtain ⟨F,hh,he⟩ := test_slice hw b G
    have h' := h F G _ _ R (phase_slice hg hr hd b) hh
    simp_rw [he] at h'
    exact h'
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hv]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hi).trans_eq ?_
  rw [Real.volume_real_Icc]
  norm_num
  ring

end QuadraticTwists.Frequency.Radial
