import QuadraticTwists.Finite

/-! # The finite counting arguments of Theorems 20.4 and 20.5

The proofs are homogeneous, so the thresholds, conductors and maximum
Petersson weight need not be fixed. Using powers throughout handles
zero measures and vanishing cubic moments without cancellation.
-/
noncomputable section
open Finset
namespace QuadraticTwists.Law
variable {n : ℕ} (μ : Law n) (s : Finset (Fin n))

def part (f : Fin n → ℝ) : ℝ := ∑ i ∈ s, μ.w i * f i

theorem part_nn {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ μ.part s f :=
  sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (h i)

theorem part_mono {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) :
    μ.part s f ≤ μ.avg f :=
  sum_le_sum_of_subset_of_nonneg (subset_univ s)
    fun i _ _ => mul_nonneg (μ.nonneg i) (h i)

theorem cs {r f g : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (e : ∀ i, r i ^ 2 = f i * g i) :
    μ.part s r ^ 2 ≤ μ.part s f * μ.part s g := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => mul_nonneg (μ.nonneg i) (hf i)
  · exact fun i _ => mul_nonneg (μ.nonneg i) (hg i)
  · intro i _
    rw [mul_pow, e i]
    ring

/-- Division-free elimination of two coupled Cauchy inequalities. -/
private theorem couple {u v a b : ℝ}
    (hb : 0 ≤ b) (hu : 0 ≤ u) (h : u^2 ≤ a*v) (k : v^2 ≤ b*u) :
    u^3 ≤ a^2*b := by
  rcases hu.eq_or_lt with hz|hp
  · subst u
    simpa using (mul_nonneg (sq_nonneg a) hb)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (u^2)^2 := by ring
    _ ≤ (a*v)^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = a^2 * v^2 := mul_pow _ _ _
    _ ≤ a^2 * (b*u) := mul_le_mul_of_nonneg_left k (sq_nonneg _)
    _ = _ := by ring

private theorem split_cubic {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    μ.part s (fun i => x i ^ 2 * y i) ^ 3 ≤
    μ.part s (fun i => x i ^ 3) ^ 2 * μ.part s (fun i => y i ^ 3) := by
  have hu := μ.part_nn s (f := fun i => x i^2 * y i)
    (fun i => mul_nonneg (sq_nonneg _) (hy i))
  have hv : ∀ i, 0 ≤ y i^2 * x i := fun i => mul_nonneg (sq_nonneg _) (hx i)
  have hx' : ∀ i, 0 ≤ x i ^ 3 := fun i => pow_nonneg (hx i) _
  have hy' : ∀ i, 0 ≤ y i ^ 3 := fun i => pow_nonneg (hy i) _
  apply couple (v := μ.part s (fun i => y i ^ 2 * x i)) (μ.part_nn s hy') hu
  · exact μ.cs s hx' hv fun i => by ring
  · exact μ.cs s hy' (fun i => mul_nonneg (sq_nonneg _) (hy i)) fun i => by ring


theorem holder3 {x y z : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) :
    μ.part s (fun i => x i * y i * z i) ^ 3 ≤
    μ.part s (fun i => x i ^ 3) * μ.part s (fun i => y i ^ 3) *
      μ.part s (fun i => z i ^ 3) := by
  let a := μ.part s (fun i => x i^3)
  let b := μ.part s (fun i => y i^3)
  let c := μ.part s (fun i => z i^3)
  have ha : 0 ≤ a := μ.part_nn s fun i => pow_nonneg (hx i) 3
  have hb : 0 ≤ b := μ.part_nn s fun i => pow_nonneg (hy i) 3
  have hc : 0 ≤ c := μ.part_nn s fun i => pow_nonneg (hz i) 3
  let u := μ.part s (fun i => x i^2 * z i)
  let v := μ.part s (fun i => y i^2 * z i)
  let w := μ.part s (fun i => x i * y i * z i)
  have hw : 0 ≤ w := μ.part_nn s fun i => mul_nonneg (mul_nonneg (hx i) (hy i)) (hz i)
  have hv : 0 ≤ v := μ.part_nn s fun i => mul_nonneg (sq_nonneg _) (hz i)
  have h : w^2 ≤ u*v := by
    exact μ.cs s (fun i => mul_nonneg (sq_nonneg _) (hz i))
      (fun i => mul_nonneg (sq_nonneg _) (hz i)) fun i => by ring
  change w^3 ≤ a*b*c
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  calc
    _ = (w^2)^3 := by ring
    _ ≤ (u*v)^3 := pow_le_pow_left₀ (sq_nonneg _) h 3
    _ = u^3*v^3 := mul_pow _ _ _
    _ ≤ (a^2*c)*(b^2*c) :=
      mul_le_mul (μ.split_cubic s hx hz) (μ.split_cubic s hy hz)
        (pow_nonneg hv _) (by positivity)
    _ = _ := by ring

theorem sixth_eighth (r : Fin n → ℝ) :
    μ.part s (fun i => (r i^2)^3) ^ 4 ≤ μ.mass s * μ.avg (fun i => r i^8)^3 := by
  let H := μ.avg (fun i => r i^8)
  have h8 : ∀ i, 0 ≤ r i ^ 8 := fun i => by positivity
  have h4 : ∀ i, 0 ≤ r i ^ 4 := fun i => by positivity
  let u := μ.part s (fun i => r i ^ 4)
  have hu := μ.part_nn s h4
  have hh := (μ.cs s (r := fun i => (r i^2)^3) h4 h8 (fun i => by ring)).trans
    (mul_le_mul_of_nonneg_left (μ.part_mono s h8) hu)
  have hu' : u^2 ≤ μ.mass s * H := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (μ.part_mono s h8) (μ.mass_nonneg s))
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · exact fun i _ => μ.nonneg i
    · exact fun i _ => mul_nonneg (μ.nonneg i) (h8 i)
    · intro i _
      ring
  calc
    _ = (μ.part s (fun i => (r i^2)^3)^2)^2 := by ring
    _ ≤ (u*H)^2 := pow_le_pow_left₀ (sq_nonneg _) hh 2
    _ = u^2 * H^2 := mul_pow _ _ _
    _ ≤ (μ.mass s * H) * H^2 := mul_le_mul_of_nonneg_right hu' (sq_nonneg _)
    _ = μ.mass s * H^3 := by ring

theorem mass_card {ω : ℝ} (hw : ∀ i, μ.w i ≤ ω) : μ.mass s ≤ s.card * ω := by
  calc
    _ ≤ ∑ _i ∈ s, ω := sum_le_sum fun i _ => hw i
    _ = _ := by simp

def hits (x y : Fin n → ℝ) (u v : ℝ) :=
  univ.filter fun i => u ≤ x i ∧ v ≤ y i


/-- Outside the target event one of the two thresholds fails. -/
theorem detected {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    μ.avg (fun i => x i * y i * z i) -
      u * μ.avg (fun i => y i * z i) - v * μ.avg (fun i => x i * z i)
        ≤ μ.part (hits x y u v) (fun i => x i * y i * z i) := by
  unfold avg part hits
  rw [sum_filter, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  dsimp only
  have a := mul_nonneg hu (mul_nonneg (μ.nonneg i) (mul_nonneg (hy i) (hz i)))
  have b := mul_nonneg hv (mul_nonneg (μ.nonneg i) (mul_nonneg (hx i) (hz i)))
  split_ifs with h
  · linarith only [a,b]
  · by_cases he : u ≤ x i
    · have f := le_of_not_ge (show ¬v ≤ y i from fun k => h ⟨he,k⟩)
      have g := mul_le_mul_of_nonneg_left f
        (mul_nonneg (μ.nonneg i) (mul_nonneg (hx i) (hz i)))
      linarith only [g,a]
    · have g := mul_le_mul_of_nonneg_left (le_of_not_ge he)
        (mul_nonneg (μ.nonneg i) (mul_nonneg (hy i) (hz i)))
      linarith only [g,b]

private theorem cubic_step {x y z : Fin n → ℝ} {u v b : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (h : b ≤ μ.avg (fun i => x i * y i * z i) -
      u * μ.avg (fun i => y i * z i) - v * μ.avg (fun i => x i * z i)) :
    b^3 ≤ μ.avg (fun i => x i ^ 3) * μ.avg (fun i => y i ^ 3) *
      μ.part (hits x y u v) (fun i => z i ^ 3) := by
  let E := hits x y u v
  have hx3 : ∀ i, 0 ≤ x i^3 := fun i => pow_nonneg (hx i) _
  have hy3 : ∀ i, 0 ≤ y i^3 := fun i => pow_nonneg (hy i) _
  have hz3 : ∀ i, 0 ≤ z i^3 := fun i => pow_nonneg (hz i) _
  have hdet := h.trans (μ.detected hx hy z hz hu hv)
  apply le_trans ((pow_le_pow_left₀ hb hdet 3).trans (μ.holder3 E hx hy hz))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (μ.part_mono E hx3) (μ.part_mono E hy3) (μ.part_nn E hy3)
      ((μ.part_nn E hx3).trans (μ.part_mono E hx3))) (μ.part_nn E hz3)

/-- §20.6, first count. For a positive mixed surplus b this gives a
cardinality bound after division by the two cubic moments and ω. -/
theorem count_large {x y : Fin n → ℝ} {u v b ω : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b) (hw : ∀ i, μ.w i ≤ ω)
    (h : b ≤ μ.avg (fun i => x i * y i) - u * μ.avg y - v * μ.avg x) :
    b^3 ≤ μ.avg (fun i => x i^3) * μ.avg (fun i => y i^3) *
      ((hits x y u v).card * ω) := by
  have h' := μ.cubic_step hx hy (z := fun _ => 1) (fun _ => zero_le_one)
    hu hv hb (by simpa using h)
  have hm : μ.part (hits x y u v) (fun _ => (1:ℝ)^3) = μ.mass (hits x y u v) := by
    simp [part, mass]
  rw [hm] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (μ.mass_card _ hw)
    (mul_nonneg (μ.part_nn univ fun i => pow_nonneg (hx i) 3)
      (μ.part_nn univ fun i => pow_nonneg (hy i) 3)))

/-- §20.6, resonance. The exponents correspond to Hölder (3,3,4,12).
No denominator is cancelled, so this is valid even at a zero moment. -/
theorem count_resonance {x y : Fin n → ℝ} (r : Fin n → ℝ) {u v b ω : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b) (hw : ∀ i, μ.w i ≤ ω)
    (h : b ≤ μ.avg (fun i => x i * y i * (r i)^2) -
      u * μ.avg (fun i => y i * (r i)^2) - v * μ.avg (fun i => x i * (r i)^2)) :
    b^12 ≤ (μ.avg (fun i => x i^3) * μ.avg (fun i => y i^3))^4 *
      ((hits x y u v).card * ω * μ.avg (fun i => r i^8)^3) := by
  let E := hits x y u v
  have h' := μ.cubic_step hx hy (z := fun i => r i^2) (fun i => sq_nonneg _) hu hv hb h
  have hh := pow_le_pow_left₀ (pow_nonneg hb _) h' 4
  rw [← pow_mul, mul_pow] at hh
  apply hh.trans
  have h8 : 0 ≤ μ.avg (fun i => r i^8) := μ.part_nn univ (fun i => by positivity)
  exact mul_le_mul_of_nonneg_left
    ((μ.sixth_eighth E r).trans (mul_le_mul_of_nonneg_right (μ.mass_card _ hw)
       (pow_nonneg h8 _))) (by positivity)

end QuadraticTwists.Law

namespace QuadraticTwists.Law
variable {n : ℕ} (μ : Law n)

/-- Quantitative threshold test. The parameter η controls relative error in
the mixed moment and absolute error in each first moment. -/
theorem surplus {x y : Fin n → ℝ} {L u v κ η : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hη : 0 ≤ η) (hκ : 3*η ≤ κ)
    (hL : 0 ≤ L) (uv : u + v ≤ (2-κ)*L)
    (hx : μ.avg x ≤ 2+η) (hy : μ.avg y ≤ 2+η)
    (hxy : (4-η)*L ≤ μ.avg (fun i => x i*y i)) :
    κ*L ≤ μ.avg (fun i => x i*y i) - u*μ.avg y - v*μ.avg x := by
  have h₁ := mul_le_mul_of_nonneg_left hy hu
  have h₂ := mul_le_mul_of_nonneg_left hx hv
  have h₃ := mul_le_mul_of_nonneg_right uv (show 0 ≤ 2+η by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hκ hL
  have h₅ := mul_nonneg (show 0 ≤ κ by linarith) (mul_nonneg hη hL)
  linarith only [h₁,h₂,h₃,h₄,h₅,hxy]

open Real
/-- Theorem 20.4, finite reduction. All losses are charged to U = K^(ε/6).
The weight and moment bounds must be proved on the arithmetic family. -/
theorem product_count {K ε q₁ q₂ u v : ℝ} (hK : 0 < K)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hw : ∀ i, μ.w i ≤ K^(ε/6) / K)
    (h₁ : μ.avg (fun i => x i^3) ≤ q₁ * K^(ε/6))
    (h₂ : μ.avg (fun i => y i^3) ≤ q₂ * K^(ε/6))
    (hxy : 1 / K^(ε/6) ≤ μ.avg (fun i => x i*y i) - u*μ.avg y - v*μ.avg x) :
    K^(1-ε) / (q₁*q₂) ≤ ((hits x y u v).card : ℝ) := by
  let U := K^(ε/6)
  have hU : 0 < U := Real.rpow_pos_of_pos hK _
  let C : ℝ := (hits x y u v).card
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have e : K^ε = U^6 := by
    unfold U
    rw [← Real.rpow_mul_natCast hK.le]
    push_cast
    ring_nf
  have low := μ.count_large hx hy hu hv (by positivity) hw hxy
  have hprod := mul_le_mul h₁ h₂ (show 0 ≤ μ.avg (fun i => y i^3) from
    μ.part_nn univ (fun i => pow_nonneg (hy i) _)) (by positivity)
  have up : (1/U)^3 ≤ (q₁ * U) * (q₂ * U) * (C * (U / K)) :=
    low.trans (mul_le_mul_of_nonneg_right hprod (by positivity))
  rw [Real.rpow_sub hK, Real.rpow_one, e]
  change K / U^6 / (q₁*q₂) ≤ C
  field_simp at up ⊢
  rw [div_le_div_iff₀ (by positivity) hK] at up
  rw [div_le_iff₀ (by positivity)]
  linarith only [up]

/-- Theorem 20.5, finite reduction. The parameter H can be exponential.
The input includes a lower bound for a difference of three full moments,
never a moment on the desired subset. -/
theorem exponential_count {K ε H : ℝ} (hK : 0 < K) (hH : 0 ≤ H)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (r : Fin n → ℝ) (hw : ∀ i, μ.w i ≤ K^(ε/24) / K)
    (h₁ : μ.avg (fun i => x i^3) ≤ K^(ε/24))
    (h₂ : μ.avg (fun i => y i^3) ≤ K^(ε/24))
    (h₈ : μ.avg (fun i => r i^8) ≤ K^(ε/24))
    (hxy : 1 / K^(ε/24) ≤ μ.avg (fun i => x i*y i*r i^2)
      - H * μ.avg (fun i => y i*r i^2) - H * μ.avg (fun i => x i*r i^2)) :
    K^(1-ε) ≤ ((hits x y H H).card : ℝ) := by
  let U := K^(ε/24)
  have hU : 0 < U := Real.rpow_pos_of_pos hK _
  let C : ℝ := (hits x y H H).card
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have e : K^ε = U^24 := by
    unfold U
    rw [← Real.rpow_mul_natCast hK.le]
    push_cast
    ring_nf
  have a : 0 ≤ μ.avg (fun i => x i^3) := μ.part_nn univ fun i => pow_nonneg (hx i) _
  have b : 0 ≤ μ.avg (fun i => y i^3) := μ.part_nn univ fun i => pow_nonneg (hy i) _
  have d : 0 ≤ μ.avg (fun i => r i^8) := μ.part_nn univ fun i => by positivity
  have hprod := pow_le_pow_left₀ (mul_nonneg a b) (mul_le_mul h₁ h₂ b hU.le) 4
  have up : (1/U)^12 ≤ (U*U)^4 * (C * (U/K) * U^3) := by
    apply (μ.count_resonance r hx hy hH hH (by positivity) hw hxy).trans
    exact mul_le_mul hprod
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d h₈ 3) (by positivity))
      (by positivity) (by positivity)
  rw [Real.rpow_sub hK, Real.rpow_one, e]
  change K / U^24 ≤ C
  field_simp at up ⊢
  rw [div_le_div_iff₀ (by positivity) hK] at up
  rw [div_le_iff₀ (by positivity)]
  linarith only [up]

end QuadraticTwists.Law
