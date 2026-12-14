import QuadraticTwists.Span

/-! # Codimension by a restricted Gram matrix and a finite Bessel bound (§19) -/
noncomputable section
namespace QuadraticTwists.Span
open Finset Module
open scoped InnerProductSpace Classical

/-- Replace the largest entry by a sum of squares over the entire matrix. -/
theorem trace_energy {R h : ℕ} (M : Fin R → Fin R → ℝ)
    (b : Fin h → Vec R) (hb : Orthonormal ℝ b)
    (hz : ∀ k, quad M (b k) = 0) :
    (h : ℝ) ≤ ∑ i, ∑ j, ((if i = j then 1 else 0) - M i j)^2 := by
  have hq := sum_le_sum (s := univ) fun k _ => quad_bound M (b k) (hb.1 k)
  simp only [hz,mul_zero,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hq
  rw [sum_comm (f := fun k i => ⟪b k,remRow M i⟫_ℝ^2)] at hq
  refine hq.trans (sum_le_sum fun i _ => ?_)
  simpa only [norm_expansion,remRow] using bessel b hb (remRow M i)

/-- Outside the selected set all Gram weights are zero. -/
theorem Row.codimension (r : Row) (w : Fin r.n → ℝ)
    (hw : ∀ t, t ∉ r.good → w t = 0) :
    (r.R:ℝ) - r.dimension ≤
      ∑ i, ∑ j, ((if i = j then 1 else 0) - gram w r.v i j)^2 := by
  obtain ⟨m,b,hb,hm,hz⟩ := r.orthogonal_basis
  have he : (r.dimension:ℝ) + m = r.R := by exact_mod_cast hm
  rw [← he,add_sub_cancel_left]
  apply trace_energy _ b hb
  intro k
  rw [quad_gram]
  refine sum_eq_zero fun t _ => ?_
  by_cases ht : t ∈ r.good
  · rw [hz t ht k]; ring
  · rw [hw t ht,zero_mul]

/-- A dual Bessel estimate for an approximately orthonormal finite system.
The only condition on the approximation is card S times the entry error. -/
theorem restricted_energy {n : ℕ} (w : Fin n → ℝ) (hw : ∀ t, 0 ≤ w t)
    (A : Finset (Fin n)) (S : Finset ℕ) (v : Fin n → ℕ → ℝ)
    {e : ℝ} (he : 0 ≤ e) (hs : (S.card:ℝ)*e ≤ 1)
    (hg : ∀ i ∈ S, ∀ j ∈ S, |(∑ t, w t * (v t i * v t j)) -
      (if j = i then 1 else 0)| ≤ e) :
    ∑ i ∈ S, (∑ t ∈ A, w t * v t i)^2 ≤ 2 * ∑ t ∈ A, w t := by
  let a := fun i => ∑ t ∈ A, w t * v t i
  let f := fun t => ∑ i ∈ S, a i * v t i
  let B := ∑ i ∈ S, a i ^ 2
  have hb : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : ∑ t ∈ A, w t * f t = B := by
    unfold f
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sq,show a i * a i = a i * ∑ t ∈ A, w t * v t i from rfl,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h₂ : ∑ t, w t * (f t)^2 ≤ 2*B := by
    let g := fun i j => ∑ t, w t * (v t i * v t j)
    have hx : ∑ t, w t * (f t)^2 =
        ∑ i ∈ S, ∑ j ∈ S, a i*a j*g i j := by
      simp only [f,g,sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hx]
    have ht (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
        a i*a j*g i j ≤ (if j = i then a i ^ 2 else 0) + |a i| * |a j| * e := by
      have h := mul_le_mul_of_nonneg_left (hg i hi j hj) (abs_nonneg (a i*a j))
      rw [← abs_mul,abs_mul (a i) (a j)] at h
      have h' := (le_abs_self _).trans h
      change a i*a j*(g i j - (if j = i then 1 else 0)) ≤ _ at h'
      by_cases hji : j = i
      · subst j; simp only [ite_true,eq_self] at *; linarith
      · simp only [if_neg hji] at *; linarith
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => ht i hi j hj).trans ?_
    have hd (i) (hi : i ∈ S) : (∑ j ∈ S, if j = i then a i ^ 2 else 0) = a i ^ 2 :=
      by simp [hi]
    simp only [sum_add_distrib]
    rw [sum_congr rfl hd]
    have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |a i|)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at hcs
    have hv := (mul_le_mul_of_nonneg_right hcs he).trans
      (show (S.card:ℝ)*B*e ≤ B by nlinarith [mul_le_mul_of_nonneg_right hs hb])
    rw [sq,sum_mul] at hv
    simp only [← sum_mul,← mul_sum] at hv ⊢
    unfold B at *
    linarith
  have hcs := sum_mul_sq_le_sq_mul_sq A (fun t => Real.sqrt (w t))
    (fun t => Real.sqrt (w t) * f t)
  simp only [← mul_assoc,Real.mul_self_sqrt (hw _),mul_pow,Real.sq_sqrt (hw _)] at hcs
  rw [h₁] at hcs
  have hu := sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun t _ _ => mul_nonneg (hw t) (sq_nonneg (f t)))
  have he' := hcs.trans (mul_le_mul_of_nonneg_left (hu.trans h₂) (sum_nonneg fun t _ => hw t))
  change B ≤ _
  by_cases hz : B = 0
  · rw [hz]; exact mul_nonneg (by norm_num) (sum_nonneg fun t _ => hw t)
  exact le_of_mul_le_mul_right (by nlinarith only [he'] : B * B ≤ (2 * ∑ t ∈ A, w t) * B) (lt_of_le_of_ne hb (Ne.symm hz))

def products {R : ℕ} (p : Fin R → ℕ) :=
  (univ : Finset (Fin R × Fin R)).image fun ij => p ij.1 * p ij.2

theorem product_energy {R : ℕ} (p : Fin R → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (hin : Function.Injective p) (a : ℕ → ℝ) :
    ∑ i, ∑ j, a (p i * p j)^2 ≤ 2 * ∑ n ∈ products p, a n ^ 2 := by
  let g := fun ij : Fin R × Fin R => p ij.1 * p ij.2
  have hm (x) (_ : x ∈ univ) : g x ∈ products p := mem_image_of_mem _ (mem_univ x)
  rw [← Fintype.sum_prod_type' (fun i j => a (p i*p j)^2),
    ← sum_fiberwise_of_maps_to (g := g) hm, mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hn
  let T := univ.filter fun x => g x = p i*p j
  have ht : T ⊆ {(i,j),(j,i)} := by
    rintro ⟨k,l⟩ hx
    have h : p k*p l = p i*p j := (mem_filter.mp hx).2
    have he (u) (hu : p k ∣ p u) : k = u :=
      hin (((Nat.dvd_prime (hp u)).mp hu).resolve_left (hp k).ne_one)
    rcases (hp k).dvd_mul.mp (show p k ∣ p i*p j by rw [← h]; exact dvd_mul_right _ _) with hi|hj
    · obtain rfl := he i hi
      have := hin (Nat.eq_of_mul_eq_mul_left (hp k).pos h)
      simp [this]
    · obtain rfl := he j hj
      rw [mul_comm (p i)] at h
      have := hin (Nat.eq_of_mul_eq_mul_left (hp k).pos h)
      simp [this]
  have hb : T.card ≤ 2 := (card_le_card ht).trans
    ((card_insert_le _ _).trans (by simp))
  change (∑ x ∈ T, a (g x)^2) ≤ _
  rw [sum_congr rfl (show ∀ x ∈ T, a (g x)^2 = a (p i*p j)^2 from
    fun x hx => by rw [show g x = p i*p j from (mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (sq_nonneg _)

theorem Row.mass_codimension (r : Row) (p : Fin r.R → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hin : Function.Injective p)
    (v : Fin r.n → ℕ → ℝ)
    (hm : 0 < ∑ t ∈ r.good, r.w t)
    (hh : ∀ t i j, r.v t i * r.v t j = v t (p i*p j) + if i = j then 1 else 0)
    {e : ℝ} (he : 0 ≤ e) (hs : ((products p).card:ℝ)*e ≤ 1)
    (hg : ∀ i ∈ products p, ∀ j ∈ products p, |(∑ t, r.w t * (v t i * v t j)) -
      (if j = i then 1 else 0)| ≤ e) :
    (r.R:ℝ) - r.dimension ≤ 4 / ∑ t ∈ r.good, r.w t := by
  let m := ∑ t ∈ r.good, r.w t
  let w := fun t => if t ∈ r.good then r.w t / m else 0
  let a := fun n => ∑ t ∈ r.good, r.w t * v t n
  have h0 : m ≠ 0 := ne_of_gt hm
  have h (i j) : ((if i = j then 1 else 0) - gram w r.v i j)^2 = a (p i*p j)^2 / m^2 := by
    have hx : gram w r.v i j = (a (p i*p j) + m * (if i = j then 1 else 0))/m := by
      simp only [gram,w,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
      unfold a
      rw [show m * _ = (∑ t ∈ r.good, r.w t) * (if i = j then (1:ℝ) else 0) from rfl,
        sum_mul,← sum_add_distrib,sum_div]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_assoc,hh]; ring
    rw [hx]; field_simp
  refine (r.codimension w (fun t ht => if_neg ht)).trans ?_
  simp_rw [h,← sum_div]
  have hb := (product_energy p hp hin a).trans (mul_le_mul_of_nonneg_left
    (restricted_energy r.w r.hw r.good _ v he hs hg) (by norm_num))
  refine (div_le_div_of_nonneg_right hb (sq_nonneg m)).trans ?_
  change 2*(2*m)/m^2 ≤ 4/m
  exact le_of_eq (by field_simp; ring)

end QuadraticTwists.Span
