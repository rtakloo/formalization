import HilbertPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! §27. The derivatives of the actual shifted phase. We parametrize
each shift by [0,1] so its sign is unrestricted. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Phase
open Real Set

def dy (x y : ℝ) := -√x / (2*√y*(x+y))
def diff (f : ℝ → ℝ → ℝ) (h j x y : ℝ) :=
  (f (x+h+j) (y-h) - f (x+h) (y-h)) - (f (x+j) y - f x y)

theorem phase_y {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (phase x) (dy x y) y := by
  have h := (((hasDerivAt_const y x).div (hasDerivAt_id' y) hy.ne').sqrt
    (show x/y ≠ 0 by positivity)).arctan
  apply h.congr_deriv
  unfold dy
  rw [sq_sqrt (div_pos hx hy).le,sqrt_div hx.le]
  field_simp
  ring_nf
  simp only [sq_sqrt hx.le, sq_sqrt hy.le]
  ring

theorem slide {x y h t : ℝ} (hx : 0 < x+t*h) (hy : 0 < y-t*h) :
    HasDerivAt (fun u => dy (x+u*h) (y-u*h))
      (-h/(4*√(x+t*h)*(√(y-t*h))^3)) t := by
  have hu := (hasDerivAt_id' t).mul_const h
  have ha := (hu.const_add x).sqrt hx.ne'
  have hb := ((hasDerivAt_const t y).sub hu).sqrt hy.ne'
  have hs : 0 < x+y := by linarith
  have e : (fun u => dy (x+u*h) (y-u*h)) =
      (fun u => -√(x+u*h)/(2*√(y-u*h)*(x+y))) := by
    funext u
    unfold dy
    rw [show x+u*h+(y-u*h)=x+y by ring]
  rw [e]
  apply (ha.neg.div ((hb.const_mul 2).mul_const (x+y)) (by dsimp; positivity)).congr_deriv
  dsimp
  field_simp
  linear_combination (-16*h*(x+y)*(√(y-t*h))^3*√(x+t*h)) * (sq_sqrt hx.le) + (-16*h*(x+y)*(√(y-t*h))^3*√(x+t*h)) * (sq_sqrt hy.le)

theorem horizontal {x y h j t : ℝ} (hx : 0 < x+t*j) (hy : 0 < y) :
    HasDerivAt (fun u => -h/(4*√(x+u*j)*(√y)^3))
      (h*j/(8*(√(x+t*j))^3*(√y)^3)) t := by
  have ha := (((hasDerivAt_id' t).mul_const j).const_add x).sqrt hx.ne'
  apply ((hasDerivAt_const t (-h)).div ((ha.const_mul 4).mul_const ((√y)^3))
    (by dsimp; positivity)).congr_deriv
  dsimp
  field_simp
  ring

theorem mean_unit {f g : ℝ → ℝ} (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo (0:ℝ) 1, f 1 - f 0 = g t := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact ⟨t,ht,by simpa using he.symm⟩

/-- Two mean-value steps give a single intermediate point, including
negative or zero shifts. -/
theorem diff_mean {x y h j : ℝ}
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, 0 < x+t*h+u*j)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, 0 < y-t*h) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1,
    diff dy h j x y = h*j/(8*(√(x+t*h+u*j))^3*(√(y-t*h))^3) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  let f := fun t => dy (x+j+t*h) (y-t*h) - dy (x+t*h) (y-t*h)
  let g := fun t => -h/(4*√(x+j+t*h)*(√(y-t*h))^3) - -h/(4*√(x+t*h)*(√(y-t*h))^3)
  have hfg (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have ha : 0 < x+j+t*h := by linarith [hx t ht 1 h₁]
    have hb : 0 < x+t*h := by simpa using hx t ht 0 h₀
    exact (slide ha (hy t ht)).sub (slide hb (hy t ht))
  obtain ⟨t,ht,he⟩ := mean_unit hfg
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨u,hu,hu'⟩ := mean_unit (fun u hu => horizontal (h := h) (hx t ht' u hu) (hy t ht'))
  refine ⟨t,ht,u,hu,?_⟩
  rw [← hu']
  simpa only [diff,f,g,one_mul,zero_mul,add_zero,sub_zero,add_right_comm x j] using he

theorem diff_deriv {x y h j : ℝ} (hx : 0 < x) (hh : 0 < x+h)
    (hj : 0 < x+j) (hhj : 0 < x+h+j) (hy : 0 < y) (hyh : 0 < y-h) :
    HasDerivAt (diff phase h j x) (diff dy h j x y) y := by
  have a : HasDerivAt (fun v => v-h) 1 y := (hasDerivAt_id' y).sub_const h
  simpa only [Function.comp_def, mul_one, diff] using
    (((phase_y hhj hyh).comp y a).sub ((phase_y hh hyh).comp y a)).sub
      ((phase_y hj hy).sub (phase_y hx hy))

theorem scaled_deriv {x s h j V : ℝ} (k : ℝ)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, 0 < x+t*h+u*j)
    (hy : ∀ t ∈ Icc (0:ℝ) 1, 0 < V*s-t*h) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun v => k * diff phase h j x (V*v))
      (k*V*h*j/(8*(√(x+t*h+u*j))^3*(√(V*s-t*h))^3)) s := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨t,ht,u,hu,e⟩ := diff_mean hx hy
  have hd := diff_deriv (x := x) (y := V*s) (h := h) (j := j)
    (by simpa using hx 0 h₀ 0 h₀) (by simpa using hx 1 h₁ 0 h₀)
    (by simpa using hx 0 h₀ 1 h₁) (by simpa using hx 1 h₁ 1 h₁)
    (by simpa using hy 0 h₀) (by simpa using hy 1 h₁)
  refine ⟨t,ht,u,hu,?_⟩
  apply ((hd.comp s ((hasDerivAt_id' s).const_mul V)).const_mul k).congr_deriv
  rw [e]
  ring

end QuadraticTwists.Hilbert.Phase
