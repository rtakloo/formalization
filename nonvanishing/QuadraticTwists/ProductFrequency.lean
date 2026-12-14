import QuadraticTwists.ProductPeriod
import QuadraticTwists.SaddleSum

/-! # The unequal-period saddle sum in §20.1

Grouping by the second gcd alone suffices. We count signed factorizations
of the full product rather than dividing both frequencies separately.
-/
noncomputable section
namespace QuadraticTwists.Poisson.ProductPeriod
open Real Finset SaddleSum Arithmetic.TraceError
open scoped Classical
variable {Z g r q : ℕ} {t : Triple} {S : Finset Triple} {U : ℝ}

def slice (Z g r : ℕ) (t : Triple) :=
  if occurs 1 (g*(r+1)) t then √(g:ℝ) * endpoint (Z/g) r else 0

def charge (q Z : ℕ) (t : Triple) :=
  ∑ p ∈ q.divisorsAntidiagonal, ∑ r ∈ range (Z/p.1-1), slice Z p.1 r t

theorem slice_nonneg (hr : r ∈ range (Z/g-1)) : 0 ≤ slice Z g r t := by
  unfold slice
  split
  · exact mul_nonneg (sqrt_nonneg _) (endpoint_nonneg hr)
  · exact le_rfl

theorem charge_nonneg : 0 ≤ charge q Z t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ hr => slice_nonneg hr

theorem slice_value (hd : g ∣ Z) (hg : 0 < g) (hr : r ∈ range (Z/g-1))
    (hx : x t = g*(r+1)) : (g:ℝ)/factor Z t = slice Z g r t := by
  have hl := mem_range.mp hr
  have ho : occurs 1 (g*(r+1)) t := ⟨one_dvd _,one_dvd _,by simpa using hx⟩
  have hy : y Z t = g*((Z/g-1)-r) := by
    rw [y,hx,show Z/g-1-r = Z/g-(r+1) by omega,Nat.mul_sub,Nat.mul_div_cancel' hd]
  have he : ((g:ℝ)^2)^(1/4:ℝ) = √(g:ℝ) := by
    rw [← rpow_natCast_mul (by positivity),sqrt_eq_rpow]; norm_num
  have hu : (r:ℝ) ≤ ((Z/g-1:ℕ):ℝ) := by exact_mod_cast hl.le
  rw [slice,if_pos ho,factor,hy,hx,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub hl.le,show (g:ℝ)*(r+1)*((g:ℝ)*(((Z/g-1:ℕ):ℝ)-r)) =
      (g:ℝ)^2*(((r:ℝ)+1)*(((Z/g-1:ℕ):ℝ)-r)) by ring,
    Real.mul_rpow (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hu)),he,
    endpoint,div_mul_eq_div_div,mul_one_div]
  rw [div_sqrt]

theorem charge_covers (ht : Candidate Z t) (hq : 0 < q) (hg : 0 < g)
    (hgq : g ∣ q) (hd : q ∣ Z) (hb : (g:ℤ) ∣ t.2.2) : (g:ℝ)/factor Z t ≤ charge q Z t := by
  have h : g ∣ x t := dvd_mul_of_dvd_right (by simpa using Int.natAbs_dvd_natAbs.mpr hb) _
  obtain ⟨n,hx⟩ := h
  have hl := x_pos ht
  rw [hx] at hl
  have hn := Nat.pos_of_mul_pos_left hl
  have hd' := hgq.trans hd
  have hlt : n < Z/g := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [← hx,Nat.mul_div_cancel' hd']
    exact ht.2.2.1
  have hr : n-1 ∈ range (Z/g-1) := mem_range.mpr (by omega)
  have hm : (g,q/g) ∈ q.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hgq,hq.ne'⟩
  rw [slice_value hd' hg hr (by rwa [Nat.sub_add_cancel hn])]
  exact (single_le_sum (f := fun r => slice Z g r t) (fun _ hj => slice_nonneg hj) hr).trans
    (single_le_sum (f := fun p : ℕ × ℕ => ∑ r ∈ range (Z/p.1-1), slice Z p.1 r t)
      (fun _ _ => sum_nonneg fun _ hj => slice_nonneg hj) hm)

theorem slice_sum (hS : ∀ t ∈ S, Candidate Z t) (hg : 0 < g) (hd : g ∣ Z)
    (hb : ∀ m : ℕ, 0 < m → m ≤ Z → tau m ≤ U) (hr : r ∈ range (Z/g-1)) :
    ∑ t ∈ S, slice Z g r t ≤ 2*U^2 * (√(g:ℝ)*endpoint (Z/g) r) := by
  have hlt : g*(r+1) < Z :=
    (Nat.mul_lt_mul_of_pos_left (show r+1 < Z/g by have := mem_range.mp hr; omega)
      hg).trans_eq (Nat.mul_div_cancel' hd)
  have h₁ := hb _ (Nat.mul_pos hg (Nat.succ_pos r)) hlt.le
  have h₂ := hb _ (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _)
  have hu : 0 ≤ U := (show 0 ≤ tau (g*(r+1)) by unfold tau; positivity).trans h₁
  have hm := multiplicity (n := g*(r+1)) hS Nat.one_pos
  simp only [one_pow,one_mul] at hm
  unfold slice
  rw [← sum_filter,sum_const,nsmul_eq_mul,sq]
  refine mul_le_mul_of_nonneg_right (hm.trans ?_) (mul_nonneg (sqrt_nonneg _) (endpoint_nonneg hr))
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by unfold tau; positivity) hu) (by norm_num)

theorem charge_sum (hS : ∀ t ∈ S, Candidate Z t) (hz : 0 < Z) (hd : q ∣ Z)
    (hb : ∀ m : ℕ, 0 < m → m ≤ Z → tau m ≤ U) :
    ∑ t ∈ S, charge q Z t ≤ tau q * (4*U^2*√(Z:ℝ)) := by
  unfold charge
  rw [sum_comm]
  have h (p : ℕ × ℕ) (hp : p ∈ q.divisorsAntidiagonal) :
      ∑ t ∈ S, ∑ r ∈ range (Z/p.1-1), slice Z p.1 r t ≤ 4*U^2*√(Z:ℝ) := by
    obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hg : 0 < p.1 := Nat.pos_of_ne_zero (fun h => hn (by rw [← he,h,zero_mul]))
    have hd' : p.1 ∣ Z := dvd_trans ⟨p.2,he.symm⟩ hd
    have ht : 0 < Z/p.1 := Nat.div_pos (Nat.le_of_dvd hz hd') hg
    have hh := Saddle.endpoint_sum (Z/p.1-1)
    rw [show (((Z/p.1-1:ℕ):ℝ)+1) = ((Z/p.1:ℕ):ℝ) by exact_mod_cast Nat.sub_add_cancel ht] at hh
    rw [sum_comm]
    refine (sum_le_sum fun r hr => slice_sum hS hg hd' hb hr).trans ?_
    rw [← mul_sum,← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _))
      (by positivity : 0 ≤ 2*U^2)).trans_eq ?_
    rw [show √(p.1:ℝ)*(2*√((Z/p.1:ℕ):ℝ)) = 2*√(Z:ℝ) by
      rw [mul_left_comm,← Real.sqrt_mul (by positivity),← Nat.cast_mul,Nat.mul_div_cancel' hd']]
    ring
  simpa only [sum_const,nsmul_eq_mul,tau] using sum_le_sum h

end QuadraticTwists.Poisson.ProductPeriod
