import QuadraticTwists.RadialDirect

/-! # Nonstationary directional estimate on the log plane
The test and phase need only the directional data of Frequency.lean.
If the whole integrand is integrable, use a measure preserving coordinate
change to slice parallel to the given direction. In the other case Lean's
integral is zero by definition. No transverse continuity is required. -/
noncomputable section
namespace QuadraticTwists.Frequency.Directions
open Real MeasureTheory Filter Topology Set Radial

variable {F G : Seq} {S : Set ℝ} {w : ℝ → ℂ} {R : ℝ}
variable {D : ℕ → ℝ} {j : ℕ}

/-- Phase derivative scale R on a line. Here the higher derivatives are
controlled by 24 times the magnitude of the first. -/
structure Data (G : Seq) (w : ℝ → ℂ) (S : Set ℝ) (R : ℝ) : Prop where
  closed : IsClosed S
  box : S ⊆ Icc (-1) 1
  pos : 0 < R
  diff : Diff G
  wave : ∀ x, HasDerivAt w (w x * G 0 x) x
  unit : ∀ x, ‖w x‖ = 1
  lower : ∀ x ∈ S, R ≤ ‖G 0 x‖
  upper : ∀ x ∈ S, ∀ n, ‖G n x‖ ≤ 24 * ‖G 0 x‖

theorem Data.ne (h : Data G w S R) {x : ℝ} (hx : x ∈ S) : G 0 x ≠ 0 :=
  norm_pos_iff.mp (h.pos.trans_le (h.lower x hx))

def cost24 (j : ℕ) (D : ℕ → ℝ) (n : ℕ) := 24 * Radial.cost j D n

theorem Data.step (h : Data G w S R) (f : Test F G S D j) :
    Test (adv j F G) G S (cost24 j D) (j+1) := by
  constructor
  · exact fun n x => ((f.diff.next_of.prod_of h.diff) n x).sub
      (((f.diff.prod_of h.diff.next_of) n x).const_mul _)
  · intro x hx
    have hz : F 0 =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h.closed.isOpen_compl.mem_nhds hx] with y hy
      exact f.van y hy
    have h₁ : F 1 x = 0 :=
      (f.diff 0 x).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq hz)
    simp [adv,Radial.prod,next,h₁,f.van x hx]
  · intro x hx n
    have h₁ := prod_bound (F:=next F) (G:=G) (D:=Amplitude.tail D) n x
      (pow_nonneg (norm_nonneg (G 0 x)) j) (by positivity : 0 ≤ 24*‖G 0 x‖)
      (fun i => f.size x hx (i+1)) (h.upper x hx)
    have h₂ := prod_bound (F:=F) (G:=next G) n x
      (pow_nonneg (norm_nonneg (G 0 x)) j) (by positivity : 0 ≤ 24*‖G 0 x‖)
      (f.size x hx) (fun i => h.upper x hx (i+1))
    unfold adv cost24 Radial.cost
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_natCast]
    exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (2*j+1)))).trans_eq
      (by rw [pow_succ]; ring)

theorem Data.diff_q (h : Data G w S R) (f : Test F G S D j) (x : ℝ) :
    HasDerivAt (quotient F G (2*j+1)) (quotient (adv j F G) G (2*(j+1)) x) x := by
  by_cases hx : x ∈ S
  · have hn := h.ne hx
    simp only [quotient,adv,Radial.prod,next]
    convert (f.diff 0 x).div (pow_diff (h.diff 0 x) (2*j)) (pow_ne_zero _ hn) using 1
    rw [show 2*(j+1) = 2*j+1+1 by omega,pow_succ _ (2*j+1),pow_succ _ (2*j)]
    field_simp
    ring
  · rw [quotient,(h.step f).van x hx,zero_div]
    apply (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [h.closed.isOpen_compl.mem_nhds hx] with y hy
    simp [quotient,f.van y hy]

theorem Data.int (h : Data G w S R) (f : Test F G S D j) (m : ℕ) :
    Integrable (fun x => quotient F G m x * w x) := by
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun x => (h.wave x).continuousAt
  have hc : Continuous (quotient F G m) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ S
    · exact (f.diff 0 x).continuousAt.div ((h.diff 0 x).continuousAt.pow m) (pow_ne_zero _ (h.ne hx))
    · have hz : quotient F G m =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
        filter_upwards [h.closed.isOpen_compl.mem_nhds hx] with y hy
        simp [quotient,f.van y hy]
      exact continuousAt_const.congr hz.symm
  apply (hc.mul hw).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  intro x hx
  by_contra hn
  exact hx (by simp [quotient,f.van x (mt (@h.box x) hn)])

theorem Data.ibp (h : Data G w S R) (f : Test F G S D j) :
    piece j F G w = -piece (j+1) (adv j F G) G w := by
  have ho (x : ℝ) (hx : x ∉ Icc (-1:ℝ) 1) : (quotient F G (2*j+1) * w) x = 0 := by
    simp [quotient,f.van x (mt (@h.box x) hx)]
  have ht : Tendsto (quotient F G (2*j+1) * w) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (ho x (fun e => not_le.mpr hx e.2)).symm
  have hb : Tendsto (quotient F G (2*j+1) * w) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-1:ℝ)] with x hx
    exact (ho x (fun e => not_le.mpr hx e.1)).symm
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
    exact h.int f _
  have ht' := integral_mul_deriv_eq_deriv_mul (h.diff_q f) h.wave hi
    (h.int (h.step f) _) hb ht
  change (∫ x : ℝ, (quotient F G (2*j+1) * (fun x => w x * G 0 x)) x) = _ at ht'
  rw [he,sub_self,zero_sub] at ht'
  exact ht'

theorem Data.base (h : Data G w S R) (f : Test F G S D j) :
    ‖piece j F G w‖ ≤ 2*|D 0| / R^j := by
  have ho (x : ℝ) (hx : x ∉ Icc (-1:ℝ) 1) : quotient F G (2*j) x * w x = 0 := by
    simp [quotient,f.van x (mt (@h.box x) hx)]
  rw [piece,← setIntegral_eq_integral_of_forall_compl_eq_zero ho]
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
      Data G w S R → Test F G S D j → ‖piece j F G w‖ ≤ C/R^(n+j) := by
  induction n generalizing j D with
  | zero =>
    refine ⟨2*|D 0|+1,by positivity,?_⟩
    intro F G w S R h f
    rw [zero_add]
    exact (h.base f).trans (div_le_div_of_nonneg_right (by linarith) (pow_nonneg h.pos.le j))
  | succ n ih =>
    obtain ⟨C,hC,hc⟩ := ih (j+1) (cost24 j D)
    refine ⟨C,hC,?_⟩
    intro F G w S R h f
    rw [h.ibp f,norm_neg,show n.succ+j=n+(j+1) by omega]
    exact hc _ _ _ _ _ h (h.step f)

theorem line (s : ℝ) (hs : 0 < s) (D : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F G : Seq) (w : ℝ → ℂ) (S : Set ℝ) (R : ℝ),
      Data G w S R → Test F G S D 0 →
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
    refine (hw.base hf).trans ?_
    rw [pow_zero]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) h₀


open scoped Classical
variable {d : ℝ × ℝ}

def frame (d p : ℝ × ℝ) : ℝ × ℝ :=
  if d = (1,0) then p else if d = (0,1) then p.swap else (p.1,p.2-p.1)

theorem frame_diff (hd : vector d) (x y b : ℝ) :
    frame d (y,b) = slice (frame d (x,b)) d (y-x) := by
  rcases hd with rfl|rfl|rfl <;> norm_num [frame,slice]

theorem frame_cont (hd : vector d) : Continuous (frame d) := by
  rcases hd with rfl|rfl|rfl <;> unfold frame <;> norm_num [Prod.swap] <;> constructor <;> fun_prop

theorem frame_preserves (hd : vector d) :
    MeasurePreserving (frame d) ((volume : Measure ℝ).prod volume) (volume.prod volume) := by
  rcases hd with rfl|rfl|rfl
  · convert MeasurePreserving.id ((volume : Measure ℝ).prod volume) using 1
    funext x
    norm_num [frame]
  · convert (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))) using 1
    funext x
    norm_num [frame]
  · convert measurePreserving_prod_sub (volume : Measure ℝ) volume using 1
    funext x
    norm_num [frame]

def sect (d : ℝ × ℝ) (b : ℝ) : Set ℝ := {x | band (frame d (x,b))}

theorem sect_closed (hd : vector d) (b : ℝ) : IsClosed (sect d b) := by
  have hc : Continuous (fun x => frame d (x,b)) :=
    (frame_cont hd).comp (continuous_id'.prodMk continuous_const)
  let f := fun x => exp (frame d (x,b)).1
  let g := fun x => exp (frame d (x,b)).2
  have hf : Continuous f := Real.continuous_exp.comp hc.fst
  have hg : Continuous g := Real.continuous_exp.comp hc.snd
  change IsClosed (({x : ℝ | 1/2 ≤ f x}) ∩
    ({x : ℝ | f x ≤ 2} ∩ ({x : ℝ | 1/2 ≤ g x} ∩ {x : ℝ | g x ≤ 2})))
  exact (isClosed_le continuous_const hf).inter
    ((isClosed_le hf continuous_const).inter
      ((isClosed_le continuous_const hg).inter (isClosed_le hg continuous_const)))

theorem sect_range (hd : vector d) {x b : ℝ} (hp : x ∈ sect d b) :
    x ∈ Icc (-1:ℝ) 1 ∧ b ∈ Icc (-2:ℝ) 2 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := axes hp
  rcases hd with rfl|rfl|rfl <;> norm_num [frame] at h₁ h₂ h₃ h₄ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : vector d) (f : ℝ × ℝ → E) (x b : ℝ) (v : E)
    (h : HasDerivAt (fun s => f (slice (frame d (x,b)) d s)) v 0) :
    HasDerivAt (fun y => f (frame d (y,b))) v x := by
  have H := h.scomp_of_eq x ((hasDerivAt_id' x).sub_const x) (by simp)
  have e : (fun s => f (slice (frame d (x,b)) d s)) ∘ (fun y => y-x) =
      (fun y => f (frame d (y,b))) := by
    funext y
    exact congrArg f (frame_diff hd x y b).symm
  rw [e,one_smul] at H
  exact H

theorem amp_slice {W : ℝ × ℝ → ℂ} (h : amplitude W D) (hd : vector d) (b : ℝ) (G : Seq) :
    ∃ F : Seq, Test F G (sect d b) D 0 ∧ ∀ x, F 0 x = W (frame d (x,b)) := by
  obtain ⟨F,h₀,hf,hF⟩ := h.2 d hd
  refine ⟨fun n x => F n (frame d (x,b)),⟨fun n x => derivative hd (F n) x b _ (hf n _),?_,?_⟩,?_⟩
  · intro x hx
    rw [h₀]
    exact by_contra fun hn => hx (h.1 _ hn)
  · intro x _ n
    simpa using hF n (frame d (x,b))
  · intro x
    exact congrFun h₀ _

theorem phase_data {g : ℕ → ℝ × ℝ → ℝ} (hd : vector d) (hg : Jet d g) (hr : 1 ≤ R)
    (hb : ∀ p, band p → R/4 ≤ |g 1 p| ∧ ∀ n, |g (n+1) p| ≤ 6*R) (b : ℝ) :
    Data (fun n x => (g (n+1) (frame d (x,b)):ℂ) * Complex.I)
      (fun x => Saddle.wave (g 0 (frame d (x,b)))) (sect d b) (R/4) := by
  have h (n : ℕ) (x : ℝ) := derivative hd (g n) x b _ (hg n _)
  refine ⟨sect_closed hd b,fun _ hx => (sect_range hd hx).1,by linarith,?_,?_,fun _ => Saddle.wave_norm _,?_,?_⟩
  · exact fun n x => ((h (n+1) x).ofReal_comp).mul_const Complex.I
  · exact fun x => (((h 0 x).ofReal_comp).mul_const Complex.I).cexp
  · intro x hx
    simpa [Complex.norm_real,Real.norm_eq_abs] using (hb (frame d (x,b)) hx).1
  · intro x hx n
    obtain ⟨hl,hu⟩ := hb (frame d (x,b)) hx
    simp [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hl,hu n]

theorem change {f : ℝ × ℝ → ℂ} (hd : vector d) (hf : Integrable f) :
    (∫ p : ℝ × ℝ, f p) = ∫ b : ℝ, ∫ x : ℝ, f (frame d (x,b)) := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hf ⊢
  have hp := frame_preserves hd
  have hi := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable f (Measure.map (frame d) ((volume : Measure ℝ).prod volume))
      by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at he
  rw [he]
  change (∫ p, (f ∘ frame d) p ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod _ hi]
  exact integral_integral_swap (f:=fun x b => f (frame d (x,b))) hi

theorem direct : Nonstationary := by
  intro D s hs
  obtain ⟨L,hL,h⟩ := line s hs D
  refine ⟨4*L*4^s,by positivity,?_⟩
  intro W hw d hd g hg R hr hb
  let f : ℝ × ℝ → ℂ := fun p => W p * Saddle.wave (g 0 p)
  have hp : 0 < R := by linarith
  change ‖∫ p : ℝ × ℝ, f p‖ ≤ _
  by_cases hf : Integrable f
  · rw [change hd hf]
    have hv (b : ℝ) (ho : b ∉ Icc (-2:ℝ) 2) : (∫ x : ℝ, f (frame d (x,b))) = 0 := by
      have hz (x : ℝ) : f (frame d (x,b)) = 0 := by
        by_contra hn
        have hx : x ∈ sect d b := hw.1 _ (left_ne_zero_of_mul hn)
        exact ho (sect_range hd hx).2
      simp [hz]
    have hi (b : ℝ) (_ : b ∈ Icc (-2:ℝ) 2) :
        ‖∫ x : ℝ, f (frame d (x,b))‖ ≤ L*(R/4)^(-s) := by
      let G : Seq := fun n x => (g (n+1) (frame d (x,b)):ℂ) * Complex.I
      obtain ⟨F,hh,he⟩ := amp_slice hw hd b G
      have h' := h F G _ _ _ (phase_data hd hg hr hb b) hh
      simp_rw [he] at h'
      exact h'
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hv]
    refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hi).trans_eq ?_
    rw [Real.volume_real_Icc,Real.div_rpow hp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),
      div_inv_eq_mul]
    norm_num
    ring
  · rw [integral_undef hf,norm_zero]
    positivity

end QuadraticTwists.Frequency.Directions
