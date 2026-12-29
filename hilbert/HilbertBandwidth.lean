import HilbertShift

/-! §27 (27.9). Explicit comparison on an enlarged positive box.
U and V are independent. The coefficient k includes any signed
constant multiplying the arctangent. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Phase
open Real Set

def scale (k h j U V : ℝ) := |k*V*h*j| / ((√U)^3*(√V)^3)

theorem cube_bounds {x U : ℝ} (hu : 0 < U) (hx : x ∈ Icc (U/4) (4*U)) :
    (√U)^3 / 8 ≤ (√x)^3 ∧ (√x)^3 ≤ 8*(√U)^3 := by
  have hx' : 0 < x := by linarith [hx.1]
  have a : √U / 2 ≤ √x := by
    nlinarith [sq_sqrt hx'.le,sq_sqrt hu.le,hx.1,sqrt_nonneg x,sqrt_nonneg U]
  have b : √x ≤ 2*√U := by
    nlinarith [sq_sqrt hx'.le,sq_sqrt hu.le,hx.2,sqrt_nonneg x,sqrt_nonneg U]
  constructor
  · convert pow_le_pow_left₀ (by positivity) a 3 using 1
    ring
  · exact (pow_le_pow_left₀ (sqrt_nonneg _) b 3).trans_eq (by ring)

theorem derivative_bounds {x s h j U V : ℝ} (k : ℝ) (hu : 0 < U) (hv : 0 < V)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, x+t*h+u*j ∈ Icc (U/4) (4*U))
    (hy : ∀ t ∈ Icc (0:ℝ) 1, V*s-t*h ∈ Icc (V/4) (4*V)) :
    let d := deriv (fun v => k * diff phase h j x (V*v)) s
    scale k h j U V / 512 ≤ |d| ∧ |d| ≤ 8 * scale k h j U V := by
  obtain ⟨t,ht,u,hu',hd⟩ := scaled_deriv (x := x) (h := h) (j := j) (V := V) (s := s) k
    (fun t a u b => by linarith [(hx t a u b).1]) (fun t a => by linarith [(hy t a).1])
  have bx := hx t (Ioo_subset_Icc_self ht) u (Ioo_subset_Icc_self hu')
  have by' := hy t (Ioo_subset_Icc_self ht)
  have px : 0 < x+t*h+u*j := by linarith [bx.1]
  have py : 0 < V*s-t*h := by linarith [by'.1]
  have ax := cube_bounds hu bx
  have ay := cube_bounds hv by'
  dsimp only
  rw [hd.deriv,abs_div,abs_of_pos (by positivity : 0 < 8*(√(x+t*h+u*j))^3*(√(V*s-t*h))^3)]
  unfold scale
  constructor
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 512), div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul ax.2 ay.2 (by positivity) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg (k*V*h*j))]
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul ax.1 ay.1 (by positivity) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg (k*V*h*j))]

/-- The support in (27.8) puts x and all three translates in the
same interval. Affine interpolation controls the entire shift rectangle. -/
theorem rectangle {x h j U t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (a : x ∈ Icc U (2*U)) (b : x+h ∈ Icc U (2*U))
    (c : x+j ∈ Icc U (2*U)) (e : x+h+j ∈ Icc U (2*U)) :
    x+t*h+u*j ∈ Icc U (2*U) := by
  have step {w r v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc U (2*U))
      (hr : w+r ∈ Icc U (2*U)) : w+v*r ∈ Icc U (2*U) := by
    constructor
    · nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hr.1),
        mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hw.1)]
    · nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hr.2),
        mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hw.2)]
  apply step hu (step ht a b)
  rw [add_right_comm]
  exact step ht c (by rwa [add_right_comm])

theorem active_box {x s h j U V k : ℝ} (hu : 0 < U) (hv : 0 < V)
    (a : x ∈ Icc U (2*U)) (b : x+h ∈ Icc U (2*U))
    (c : x+j ∈ Icc U (2*U)) (e : x+h+j ∈ Icc U (2*U))
    (hs : s ∈ Icc (1/2:ℝ) 3) (hh : |h| ≤ V/4) :
    let d := deriv (fun v => k * diff phase h j x (V*v)) s
    scale k h j U V / 512 ≤ |d| ∧ |d| ≤ 8 * scale k h j U V := by
  apply derivative_bounds k hu hv
  · intro t ht u ht'
    have hx := rectangle ht ht' a b c e
    constructor <;> linarith [hx.1,hx.2]
  intro t ht
  have hh' : |t*h| ≤ V/4 := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hh
  constructor <;> nlinarith [(abs_le.mp hh').1,(abs_le.mp hh').2,hs.1,hs.2]

end QuadraticTwists.Hilbert.Phase
