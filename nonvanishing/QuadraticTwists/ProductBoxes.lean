import QuadraticTwists.ProductTail
import QuadraticTwists.ProductScales

/-! # A finite two-conductor truncation grid -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Sieve Real Finset DoublePoisson Window Dyadic
open scoped Classical

def drop (J L : Instance) (v : ℕ) (ξ M N : ℝ) (k : ℕ) :=
  size J * K J^ξ ≤ M ∨ size L * K J^ξ ≤ N ∨
    κ * √(v*M*N) ≤ (↑(k+1:ℕ):ℝ)*K J

def grid (J L : Instance) (v : ℕ) (ξ : ℝ) (k : ℕ) :=
  ((indices (K J)) ×ˢ indices (K J)).filter fun b =>
    ¬drop J L v ξ (scale b.1) (scale b.2) k

def levels (J L : Instance) (v : ℕ) (ξ : ℝ) :=
  moduli (K J) (√((J.D.q:ℝ)*L.D.q)) v ξ

structure Range (J L : Instance) (v : ℕ) (ξ : ℝ) : Prop where
  eq : K L = K J
  hv : 0 < v
  prod : (J.D.q:ℝ)*L.D.q*v ≤ K J
  small : ξ ≤ 1/20

variable {J L : Instance} {v k : ℕ} {ξ : ℝ} {b : ℤ × ℤ} (h : Range J L v ξ)

include h
theorem sizes : size J ≤ K J^2 ∧ size L ≤ K J^2 ∧ (v:ℝ) ≤ K J := by
  have hq : (1:ℝ) ≤ J.D.q := by exact_mod_cast J.D.positive
  have hr : (1:ℝ) ≤ L.D.q := by exact_mod_cast L.D.positive
  have hv : (1:ℝ) ≤ v := by exact_mod_cast h.hv
  have hk := zero_lt_one.trans (weight_gt J)
  have hh := (le_mul_of_one_le_right (by positivity : 0 ≤ (J.D.q:ℝ)*L.D.q) hv).trans h.prod
  unfold size
  rw [h.eq,sq]
  exact ⟨mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (by positivity) hr).trans hh) hk.le,
    mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (by positivity) hq).trans hh) hk.le,
    (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hq hr)).trans h.prod⟩

theorem criterion :
    b ∈ grid J L v ξ k ↔ ¬drop J L v ξ (scale b.1) (scale b.2) k := by
  rw [grid,mem_filter]
  refine ⟨And.right,fun hb => ⟨?_,hb⟩⟩
  simp only [drop,not_or,not_le] at hb
  obtain ⟨hm,hn,hc⟩ := hb
  have hk := weight_gt J
  have hx := zero_lt_one.trans hk
  have hw : 0 < (v:ℝ) := Nat.cast_pos.mpr h.hv
  have hp : 1 ≤ (↑(k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  have hu := rpow_le_rpow_of_exponent_le hk.le (show ξ ≤ 1 by linarith [h.small])
  rw [rpow_one] at hu
  have top {a : ℝ} (ha : a ≤ K J^2) : a*K J^ξ ≤ K J^3 :=
    (mul_le_mul ha hu (by positivity) (by positivity)).trans_eq (by ring)
  have hM := hm.le.trans (top (sizes h).1)
  have hN := hn.le.trans (top (sizes h).2.1)
  have low {M N : ℝ} (h₁ : 0 < M) (h₂ : 0 < N)
      (h₃ : N ≤ K J^3) (h₄ : (↑(k+1:ℕ):ℝ)*K J < κ * √(v*M*N)) :
      M⁻¹ ≤ (1+κ^2)*K J^3 := by
    have hs := pow_le_pow_left₀ hx.le ((le_mul_of_one_le_left hx.le hp).trans h₄.le) 2
    rw [mul_pow,sq_sqrt (by positivity : 0 ≤ v*M*N)] at hs
    have he := hs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right (sizes h).2.2 h₁.le) h₃ h₂.le (by positivity)) (sq_nonneg _))
    rw [inv_le_iff_one_le_mul₀ h₁]
    apply le_of_mul_le_mul_left _ hx
    nlinarith [show 0 ≤ M*K J^4 by positivity]
  rw [mem_product]
  refine ⟨index_mem hk.le (low (scale_pos _) (scale_pos _) hN hc) hM,
    index_mem hk.le (low (scale_pos _) (scale_pos _) hM ?_) hN⟩
  rw [mul_right_comm (v:ℝ)]; exact hc

theorem guard : guarded J L v (ξ/2) (omitW (grid J L v ξ)) := by
  intro k p
  refine ⟨remainder_bound Dyadic.partition _ _,?_⟩
  intro hx hy hn
  have hh : ∃ b, b ∉ grid J L v ξ k ∧ Dyadic.box b p ≠ 0 := by
    by_contra! hh
    have he := (hasSum_sum_of_ne_finset_zero hh).unique (Dyadic.unity p hx hy)
    exact hn (by simp [omitW,remainder,Dyadic.partition,← Complex.ofReal_sum,he])
  obtain ⟨b,hb,hb'⟩ := hh
  have hs := Dyadic.box_support b (show p ∈ Function.support (Dyadic.box b) from hb')
  rcases of_not_not (mt (criterion h).mpr hb) with hm|hn'|hc
  · exact Or.inl (DyadicTail.big_scale J (size_pos J) _ hm hs.1.1)
  · exact Or.inr (Or.inl (DyadicTail.big_scale J (size_pos L) _ hn' hs.2.1))
  have ht := DyadicTail.box_discard J v (lt_max_of_lt_left (size_pos J) : 0 < max (size J) (size L))
    (ξ := ξ) k hx hy hs.1.1 (hs.1.2.trans_eq (mul_comm _ _))
    hs.2.1 (hs.2.2.trans_eq (mul_comm _ _)) (Or.inr (Or.inr hc))
  rcases ht with ha|ha|ha
  · exact Or.inl (ha.trans (add_le_add_left
      (div_le_div_of_nonneg_left hx.le (size_pos J) (le_max_left _ _)) 1))
  · exact Or.inr (Or.inl (ha.trans (add_le_add_left
      (div_le_div_of_nonneg_left hy.le (size_pos L) (le_max_right _ _)) 1)))
  · exact Or.inr (Or.inr ha)

theorem modulus_lt (hb : b ∈ grid J L v ξ k) :
    (↑(k+1:ℕ):ℝ) < bound (K J) (√((J.D.q:ℝ)*L.D.q)) v ξ := by
  have ht := (criterion h).mp hb
  simp only [drop,not_or,not_le] at ht
  obtain ⟨hm,hn,hc⟩ := ht
  unfold size at hm hn
  rw [h.eq] at hn
  have hk := zero_lt_one.trans (weight_gt J)
  have hw : 0 < (v:ℝ) := Nat.cast_pos.mpr h.hv
  have hp := scale_pos b.2
  apply lt_of_mul_lt_mul_right _ hk.le
  refine hc.trans_le ?_
  have hi : (v:ℝ)*scale b.1*scale b.2 ≤ ((J.D.q:ℝ)*L.D.q*v)*(K J*K J^ξ)^2 := by
    rw [mul_assoc (v:ℝ)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hm.le hn.le hp.le (by positivity)) hw.le).trans_eq
      (by ring)
  apply (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hi) κ_pos.le).trans_eq
  rw [sqrt_mul (by positivity),sqrt_sq (by positivity),bound,sq_sqrt (by positivity)]
  ring

theorem empty_outside (hk : k ∉ levels J L v ξ) : grid J L v ξ k = ∅ := by
  ext b
  apply iff_of_false _ (by simp)
  intro hb
  have ht := (modulus_lt h hb).le.trans (Nat.le_ceil _)
  exact hk (mem_range.mpr (by exact_mod_cast ht :
    k+1 ≤ ⌈bound (K J) (√((J.D.q:ℝ)*L.D.q)) v ξ⌉₊))

theorem scales {η : ℝ} (hg : 2*ξ < η)
    (hc : (J.D.q:ℝ)*L.D.q*v ≤ K J^(1-η)) (hb : b ∈ grid J L v ξ k) :
    Frequency.TwoScales (K J) J.D.q L.D.q v (scale b.1) (scale b.2) (k+1:ℕ) η ξ := by
  have ht := (criterion h).mp hb
  simp only [drop,not_or,not_le,size,h.eq] at ht
  exact ⟨(weight_gt _).le,by exact_mod_cast J.D.positive,by exact_mod_cast L.D.positive,
    by exact_mod_cast h.hv,scale_pos _,scale_pos _,by exact_mod_cast Nat.succ_pos k,
    hg,hc,ht.1.le,ht.2.1.le,ht.2.2.le⟩

end QuadraticTwists.Arithmetic.ProductTail
