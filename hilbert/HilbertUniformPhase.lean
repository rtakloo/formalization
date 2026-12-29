import HilbertSlideIntegral

/-! §27 (27.9). All positive orders of the scaled double difference.
The constant depends only on the order and neither side length. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Phase
open Real Set MeasureTheory
variable {x h j k U V : ℝ}

def coeffA (k V x h j t : ℝ) :=
  k*V*(-h/(4*√(x+j+t*h)) - -h/(4*√(x+t*h)))

theorem coeffA_cont (k V : ℝ)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, 0 < x+t*h+u*j) :
    ContinuousOn (coeffA k V x h j) (Icc 0 1) := by
  intro t ht
  have a : 0 < x+j+t*h := by linarith [hx t ht 1 ⟨zero_le_one,le_rfl⟩]
  have b : 0 < x+t*h := by linarith [hx t ht 0 ⟨le_rfl,zero_le_one⟩]
  apply ContinuousAt.continuousWithinAt
  unfold coeffA
  exact continuousAt_const.mul ((continuousAt_const.div
    (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).sqrt)
    (by dsimp; positivity)).sub (continuousAt_const.div
    (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).sqrt)
    (by dsimp; positivity)))

theorem coeffA_bound (k : ℝ) (hu : 0 < U) (hv : 0 < V)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, x+t*h+u*j ∈ Icc (U/4) (4*U))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |coeffA k V x h j t| ≤ scale k h j U V * (√V)^3 := by
  obtain ⟨u,hu',e⟩ := mean_unit (fun u a => horizontal (h := h)
    (show 0 < x+t*h+u*j by linarith [(hx t ht u a).1]) zero_lt_one)
  simp only [one_mul,zero_mul,add_zero,sqrt_one,one_pow,mul_one,add_right_comm x t] at e
  rw [add_right_comm x (t*h) j] at e
  have bx := hx t ht u (Ioo_subset_Icc_self hu')
  have px : 0 < x+t*h+u*j := by linarith [bx.1]
  have bb := (cube_bounds hu bx).1
  rw [coeffA,e,← mul_div_assoc,← mul_assoc,abs_div,
    abs_of_pos (by positivity : 0 < 8*(√(x+t*h+u*j))^3),scale ,← div_div _ ((√U)^3) ((√V)^3),div_mul_cancel₀ _ (by positivity : (√V)^3 ≠ 0)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)

theorem slide_identity (k : ℝ) (hv : 0 < V)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, 0 < x+t*h+u*j)
    (s : ℝ) (hs : good V h s) :
    deriv (fun v => k * diff phase h j x (V*v)) s = avgK (coeffA k V x h j) V h 0 s := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hd := diff_deriv (x := x) (y := V*s) (h := h) (j := j)
    (by simpa using hx 0 h₀ 0 h₀) (by simpa using hx 1 h₁ 0 h₀)
    (by simpa using hx 0 h₀ 1 h₁) (by simpa using hx 1 h₁ 1 h₁)
    (by linarith [hs.1]) (by linarith [hs.2])
  let f := fun t => k*V*(dy (x+j+t*h) (V*s-t*h) - dy (x+t*h) (V*s-t*h))
  let g := kernel (coeffA k V x h j) V h 0 s
  have hf (t) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have a : 0 < x+j+t*h := by linarith [hx t ht 1 h₁]
    have b : 0 < x+t*h := by linarith [hx t ht 0 h₀]
    have c : 0 < V*s-t*h := by linarith [good_lower hs ht]
    apply (((slide a c).sub (slide b c)).const_mul (k*V)).congr_deriv
    simp only [g,kernel,coeffA,weight,pow_zero,mul_one,Nat.mul_zero,Nat.add_zero]
    field_simp
    ring
  have hi : IntervalIntegrable g volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact kernel_cont (coeffA_cont k V hx) hv hs 0)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  rw [avgK,show (∫ t in Ioc (0:ℝ) 1, kernel (coeffA k V x h j) V h 0 s t) = _ from he]
  have hd' : HasDerivAt (fun v => k * diff phase h j x (V*v)) (k*(diff dy h j x (V*s)*V)) s := by
    simpa using (hd.comp s ((hasDerivAt_id' s).const_mul V)).const_mul k
  rw [hd'.deriv]
  simp only [diff,f,one_mul,zero_mul,add_zero,sub_zero,add_right_comm x j]
  ring

theorem uniform_phase (k : ℝ) (hu : 0 < U) (hv : 0 < V)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, x+t*h+u*j ∈ Icc (U/4) (4*U))
    (s : ℝ) (hy : ∀ t ∈ Icc (0:ℝ) 1, V*s-t*h ∈ Icc (V/4) (4*V)) (n : ℕ) :
    ‖iteratedDeriv (n+1) (fun v => k * diff phase h j x (V*v)) s‖ ≤
      64 * scale k h j U V * |weight n| * 8^n := by
  have hp (t) (a : t ∈ Icc (0:ℝ) 1) (u) (b : u ∈ Icc (0:ℝ) 1) :
      0 < x+t*h+u*j := by linarith [(hx t a u b).1]
  have hs : good V h s := ⟨by linarith [(hy 0 ⟨le_rfl,zero_le_one⟩).1],
    by linarith [(hy 1 ⟨zero_le_one,le_rfl⟩).1]⟩
  have hb := coeffA_bound k hu hv hx
  rw [avg_iterate (coeffA_cont k V hp) hv hb (slide_identity k hv hp) n hs,avgK]
  have hbound := norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := Ioc (0:ℝ) 1) (f := kernel (coeffA k V x h j) V h n s)
    (by simp) (fun t ht => kernel_bound _ n hv (good_lower hs (Ioc_subset_Icc_self ht))
      (hb t (Ioc_subset_Icc_self ht)))
  simpa [volume_real_Ioc] using hbound

end QuadraticTwists.Hilbert.Phase
