import QuadraticTwists.Frequency

/-! # Plane integration by parts in the logarithmic coordinates
For each coordinate use the real-line identity on almost every
parallel slice. Integrability on the plane suffices for the slicing.
-/
noncomputable section
namespace QuadraticTwists.Frequency
open MeasureTheory Real

theorem line_zero {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ x, HasDerivAt f (g x) x) :
    (∫ x, g x) = 0 := by
  have hx : ∀ x : ℝ, HasDerivAt (1 : ℝ → ℂ) ((0 : ℝ → ℂ) x) x :=
    fun x => hasDerivAt_const x (1:ℂ)
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable hx hd
    (by simpa using hg) (by rw [zero_mul]; exact integrable_zero _ _ _) (by simpa using hf)
  simpa only [Pi.one_apply,Pi.zero_apply,one_mul,zero_mul,integral_zero,neg_zero] using he

theorem axis_zero {f g : ℝ × ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (d : ℝ × ℝ) (hd : d=(1,0) ∨ d=(0,1))
    (hdiff : ∀ p, HasDerivAt (fun s => f (slice p d s)) (g p) 0) :
    (∫ p, g p) = 0 := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hf hg ⊢
  rcases hd with rfl | rfl
  · rw [integral_prod_symm _ hg]
    apply integral_eq_zero_of_ae
    filter_upwards [hf.prod_left_ae, hg.prod_left_ae] with y hfy hgy
    apply line_zero hfy hgy
    intro x
    have h := (hdiff (x,y)).scomp_of_eq x ((hasDerivAt_id' x).sub_const x) (by simp)
    have e : (fun s => f (slice (x,y) (1,0) s)) ∘ (fun z => z-x) =
        (fun z => f (z,y)) := by funext z; simp [slice]
    rw [e,one_smul] at h
    exact h
  · rw [integral_prod _ hg]
    apply integral_eq_zero_of_ae
    filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with x hfx hgx
    apply line_zero hfx hgx
    intro y
    have h := (hdiff (x,y)).scomp_of_eq y ((hasDerivAt_id' y).sub_const y) (by simp)
    have e : (fun s => f (slice (x,y) (0,1) s)) ∘ (fun z => z-y) =
        (fun z => f (x,z)) := by funext z; simp [slice]
    rw [e,one_smul] at h
    exact h

theorem parts {W W' : ℝ × ℝ → ℂ} (hw : Continuous W) (hc : HasCompactSupport W)
    (hw' : Continuous W') (hc' : HasCompactSupport W') (d : ℝ × ℝ)
    (hd : d=(1,0) ∨ d=(0,1))
    (hdiff : ∀ p, HasDerivAt (fun s => W (slice p d s)) (W' p) 0)
    (C A B t ν : ℝ) :
    oscillate W' (phase C A B t ν) =
      - Complex.I * oscillate (fun p => W p * (terms C A B t d p 1:ℂ)) (phase C A B t ν) := by
  let w := fun p => Saddle.wave (phase C A B t ν p)
  let r := fun p => (terms C A B t d p 1:ℂ)
  have h₀ : Continuous w := by unfold w Saddle.wave phase center; fun_prop
  have h₁ : Continuous r := by unfold r terms center; fun_prop
  have h₂ : Integrable (fun p => W p * w p) :=
    (hw.mul h₀).integrable_of_hasCompactSupport (hc.mul_right (f':=w))
  have h₃ : Integrable (fun p => W' p * w p) :=
    (hw'.mul h₀).integrable_of_hasCompactSupport (hc'.mul_right (f':=w))
  have h₄ : Integrable (fun p => W p * r p * w p) :=
    ((hw.mul h₁).mul h₀).integrable_of_hasCompactSupport
      ((hc.mul_right (f':=r)).mul_right (f':=w))
  have h₅ (p : ℝ × ℝ) : HasDerivAt (fun s => W (slice p d s) * w (slice p d s))
      (W' p * w p + Complex.I * (W p * r p * w p)) 0 := by
    have hh := (hdiff p).mul (((dphase C A B t ν p d).ofReal_comp).mul_const Complex.I).cexp
    convert hh using 1
    dsimp only [w,r,Saddle.wave]
    rw [show slice p d 0 = p by simp [slice]]
    ring
  have he := axis_zero h₂ (h₃.add (h₄.const_mul Complex.I)) d hd h₅
  simp only [Pi.add_apply] at he
  rw [integral_add h₃ (h₄.const_mul Complex.I),integral_const_mul] at he
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left he

end QuadraticTwists.Frequency
