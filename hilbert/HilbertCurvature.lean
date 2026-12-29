import HilbertBandwidth

/-! §27. Differentiate before the two mean-value steps. The intermediate
points for the first derivative need not depend smoothly on s. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Phase
open Real Set

def ddy (x y : ℝ) := dy x y * (-(1/(2*y)+1/(x+y)))

theorem dy_y {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (dy x) (ddy x y) y := by
  have h := (hasDerivAt_id' y).sqrt hy.ne'
  apply ((hasDerivAt_const y (-√x)).div
    ((h.const_mul 2).mul ((hasDerivAt_id' y).const_add x)) (by positivity)).congr_deriv
  unfold ddy dy
  field_simp
  rw [← sq_sqrt hy.le] -- restore the square root after rewriting the base
  simp only [sqrt_sq (sqrt_nonneg y)]
  ring

theorem slide2 {x y h t : ℝ} (hx : 0 < x+t*h) (hy : 0 < y-t*h) :
    HasDerivAt (fun u => ddy (x+u*h) (y-u*h))
      (3*h/(8*√(x+t*h)*(√(y-t*h))^5)) t := by
  have hs : 0 < x+y := by linarith
  have a := ((hasDerivAt_const t y).sub ((hasDerivAt_id' t).mul_const h)).const_mul 2
  have b := (((hasDerivAt_const t (1:ℝ)).div a (by dsimp; positivity)).add_const (1/(x+y))).neg
  unfold ddy
  simp_rw [show ∀ u : ℝ, x+u*h+(y-u*h)=x+y from fun u => by ring]
  apply ((slide hx hy).mul b).congr_deriv
  unfold dy
  field_simp
  rw [show x+y=x+t*h+(y-t*h) by ring]
  generalize ex : x+t*h = X at hx ⊢
  generalize ey : y-t*h = Y at hy ⊢
  have eq : y = X+Y-x := by linarith
  rw [eq]
  rw [← sq_sqrt hx.le, ← sq_sqrt hy.le]
  simp only [sqrt_sq (sqrt_nonneg X),sqrt_sq (sqrt_nonneg Y)]
  ring

theorem horizontal2 {x y h j t : ℝ} (hx : 0 < x+t*j) (hy : 0 < y) :
    HasDerivAt (fun u => 3*h/(8*√(x+u*j)*(√y)^5))
      (-(3*h*j)/(16*(√(x+t*j))^3*(√y)^5)) t := by
  have ha := (((hasDerivAt_id' t).mul_const j).const_add x).sqrt hx.ne'
  apply ((hasDerivAt_const t (3*h)).div ((ha.const_mul 8).mul_const ((√y)^5))
    (by dsimp; positivity)).congr_deriv
  dsimp
  field_simp
  ring

theorem diff_mean2 {x y h j : ℝ}
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, 0 < x+t*h+u*j)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, 0 < y-t*h) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1,
    diff ddy h j x y = -(3*h*j)/(16*(√(x+t*h+u*j))^3*(√(y-t*h))^5) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  let f := fun t => ddy (x+j+t*h) (y-t*h) - ddy (x+t*h) (y-t*h)
  let g := fun t => 3*h/(8*√(x+j+t*h)*(√(y-t*h))^5) - 3*h/(8*√(x+t*h)*(√(y-t*h))^5)
  have hfg (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have ha : 0 < x+j+t*h := by linarith [hx t ht 1 h₁]
    have hb : 0 < x+t*h := by simpa using hx t ht 0 h₀
    exact (slide2 ha (hy t ht)).sub (slide2 hb (hy t ht))
  obtain ⟨t,ht,he⟩ := mean_unit hfg
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨u,hu,hu'⟩ := mean_unit (fun u hu => horizontal2 (h := h) (hx t ht' u hu) (hy t ht'))
  refine ⟨t,ht,u,hu,?_⟩
  rw [← hu']
  simpa only [diff,f,g,one_mul,zero_mul,add_zero,sub_zero,add_right_comm x j] using he

theorem diff_deriv2 {x y h j : ℝ} (hx : 0 < x) (hh : 0 < x+h)
    (hj : 0 < x+j) (hhj : 0 < x+h+j) (hy : 0 < y) (hyh : 0 < y-h) :
    HasDerivAt (diff dy h j x) (diff ddy h j x y) y := by
  have a : HasDerivAt (fun v => v-h) 1 y := (hasDerivAt_id' y).sub_const h
  simpa only [Function.comp_def, mul_one, diff] using
    (((dy_y hhj hyh).comp y a).sub ((dy_y hh hyh).comp y a)).sub
      ((dy_y hj hy).sub (dy_y hx hy))

end QuadraticTwists.Hilbert.Phase
