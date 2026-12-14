import QuadraticTwists.Interior

/-! # Removing the transition and exterior modes from the finite trace
The cutoff is strict. In particular the entire line ab = Q²v
is charged to the uniform exterior bound.
-/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Finset DoublePoisson Arithmetic
open Arithmetic.Sieve (K weight_gt)
open Poisson (Period Primitive)
open scoped Classical

variable {Q : ℕ} {D E : Primitive}

def ExteriorBound : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
    ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E) (u v : ℕ),
    0 < u → 0 < v → ∀ (j : ℕ) (b z : ℤ × ℤ),
    0 < angular v (Dyadic.scale b.1) (Dyadic.scale b.2) (↑(j+1:ℕ)) →
    angular v (Dyadic.scale b.1) (Dyadic.scale b.2) (↑(j+1:ℕ)) ≤ 4*π * K J^(3/2:ℝ) →
    √(Dyadic.scale b.1 * Dyadic.scale b.2) ≤ K J^3 →
    ((Q^2*v:ℕ):ℤ) ≤ z.1*z.2 →
    ‖packet Dyadic.partition J L i e u v (j+1) b z‖ ≤ C*K J^(-A)

/-- Positivity of the product bounds each signed integer separately. -/
theorem kept_count {J : Instance} {v j : ℕ} {b : ℤ × ℤ}
    (hq : 0 < Q) (h : (Q:ℝ)^2*v ≤ K J) :
    ((kept J Q v j b).card:ℝ) ≤ (515*K J)^2 := by
  have hk := weight_gt J
  have sub : kept J Q v j b ⊆ square (256*K J) := by
    intro z hz
    obtain ⟨hp,hu⟩ := FiniteTrace.product_range hq hz
    have ha : 0 < |z.1| := abs_pos.mpr (left_ne_zero_of_mul hp.ne')
    have hb : 0 < |z.2| := abs_pos.mpr (right_ne_zero_of_mul hp.ne')
    have ht : z.1*z.2 ≤ ⌈256*K J⌉ := by
      have he : (256:ℤ)*(Q:ℤ)^2*v ≤ ⌈256*K J⌉ := by
        have hl : (256:ℝ)*(Q:ℝ)^2*v ≤ 256*K J := by linarith
        exact_mod_cast hl.trans (Int.le_ceil _)
      exact hu.le.trans he
    rw [← abs_of_pos hp,abs_mul] at ht
    rw [square,mem_product,mem_Icc,mem_Icc,← abs_le,← abs_le]
    exact ⟨(le_mul_of_one_le_right ha.le (Int.add_one_le_of_lt hb)).trans ht,
      (le_mul_of_one_le_left hb.le (Int.add_one_le_of_lt ha)).trans ht⟩
  have hk' := zero_lt_one.trans hk
  refine (Nat.cast_le.mpr (card_le_card sub)).trans
    ((square_bound (by positivity)).trans ?_)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- A polynomial bound valid before applying any cancellation or
selecting stationary frequencies. -/
theorem retained_count {J : Instance} {v : ℕ} {ξ : ℝ}
    (h : Window.Data (K J) Q v ξ) :
    (∑ j ∈ Window.moduli (K J) Q v ξ, ∑ b ∈ Window.boxes J Q v ξ j,
       ((kept J Q v j b).card:ℝ)) ≤ (Window.κ+1)*boxConstant^2*515^2*(K J)^6 := by
  have hq : 0 < Q := by exact_mod_cast h.period
  calc
    _ ≤ ∑ _j ∈ Window.moduli (K J) Q v ξ, (boxConstant*K J)^2*(515*K J)^2 := by
      apply sum_le_sum
      intro j _
      apply (sum_le_sum (fun b _ => kept_count (j:=j) (b:=b) hq h.size)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_count J Q v ξ j) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (modulus_count h)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)

end QuadraticTwists.Frequency

namespace QuadraticTwists.Frequency
open Real Finset DoublePoisson Arithmetic
open Arithmetic.Sieve (K weight_gt)
open Poisson (Period Primitive)
open scoped Classical

variable {Q : ℕ} {D E : Primitive}

/-- A single bound at each exterior mode suffices, regardless of
the packet values at the candidates. -/
theorem finite_to_interior (J L : Instance) (i : Period Q D) (e : Period Q E)
    (u v : ℕ) (ξ : ℝ) {F : ℝ} (hf : 0 ≤ F)
    (hd : Window.Data (K J) Q v ξ)
    (h : ∀ j ∈ Window.moduli (K J) Q v ξ, ∀ b ∈ Window.boxes J Q v ξ j,
      ∀ z ∈ kept J Q v j b, ((Q^2*v:ℕ):ℤ) ≤ z.1*z.2 →
        ‖packet Dyadic.partition J L i e u v (j+1) b z‖ ≤ F) :
    ‖finite J L i e u v ξ - interior J L i e u v ξ‖ ≤
      (Window.κ+1)*boxConstant^2*515^2*(K J)^6 * F := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (retained_count hd) hf)
  rw [finite,interior,← sum_sub_distrib,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  rw [← sum_sub_distrib,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro b hb
  rw [sum_filter,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro z hz
  split
  · simpa using hf
  · rename_i hn
    rw [sub_zero]
    by_cases hp : packet Dyadic.partition J L i e u v (j+1) b z = 0
    · simpa [hp] using hf
    exact h j hj b hb z hz ((FiniteTrace.dichotomy i e hz hp).resolve_left hn).1

/-- The constants are chosen before both instances and the common period.
The bound includes the degenerate product ab = Q²v. -/
theorem exterior_tail (H : ExteriorBound) {η ξ A : ℝ} (ha : 0 < A) (hξ : 0 < ξ)
    (hs : ξ ≤ 1/20) (hg : 2*ξ < η) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
        (u v : ℕ), 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
        ‖finite J L i e u v ξ - interior J L i e u v ξ‖ ≤ C*K J^(-A) := by
  obtain ⟨C,K₀,hC,h⟩ := H (A+6) (by positivity)
  have hw := Window.κ_pos
  have hb := constant_pos
  refine ⟨(Window.κ+1)*boxConstant^2*515^2*C,K₀,by positivity,?_⟩
  intro J L hk he Q D E i e u v hu hv hQ
  have hp := weight_gt J
  have hk' := zero_lt_one.trans hp
  have hd : Window.Data (K J) Q v ξ := by
    refine ⟨hp.le,by exact_mod_cast qpos i,by exact_mod_cast hv,hQ.trans ?_,hs⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le
      (show 1-η ≤ 1 by linarith)
  have hF : 0 ≤ C*K J^(-(A+6)) := by positivity
  refine (finite_to_interior J L i e u v ξ hF hd ?_).trans_eq ?_
  · intro j _ b hbox z _ hz
    obtain ⟨hm,hn,hc,_,_⟩ := Window.geometry hd hbox hQ
    have hupper := (Window.scaling hd hbox hQ (by linarith)).1
    have hmn : √(Dyadic.scale b.1 * Dyadic.scale b.2) ≤ K J^3 :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by
        rw [sq]
        exact mul_le_mul (hm.le.trans hd.upper) (hn.le.trans hd.upper)
          (Dyadic.scale_pos _).le (by positivity)⟩
    exact h J L hk he i e u v hu hv j b z (lt_trans (by positivity) hc) hupper hmn hz
  · rw [show -(A+6) = -A + -(6:ℝ) by ring, Real.rpow_add hk',Real.rpow_neg hk'.le 6,
        show K J^(6:ℝ) = K J^6 by exact_mod_cast Real.rpow_natCast (K J) 6]
    field_simp
    ring

end QuadraticTwists.Frequency
