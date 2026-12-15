import QuadraticTwists.ResonatorBudget

/-! # The arithmetic moment estimates with strict resonator length margin -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Finset Sieve Resonance TraceError Filter Topology

theorem lost_power {A B C u : ℝ} (hu : 0 < u) (h : A+B < 0) :
    ∀ᶠ k : ℝ in atTop, k^A * (C*k^B) ≤ u := by
  have he := (tendsto_rpow_neg_atTop (neg_pos.mpr h)).const_mul C
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds hu),eventually_gt_atTop (0:ℝ)] with k hk hp
  rw [mul_left_comm,← Real.rpow_add hp]
  simpa only [neg_neg] using hk

set_option maxHeartbeats 500000 in
theorem uniform_moments (H : FirstMoment.External) (A : DoublePoisson.Formula)
    (hh : SecondStart.Hecke) (F : Active.Fourier)
    {a t L : ℝ} (ha : 0 < a) (ha' : a < 1/4) (ht : 0 < t)
    (ht' : 2*a + 4*t < 1/2) (hL : 0 < L) :
    ∃ M : ℝ, ∀ R : Pair, M ≤ K (left R) → (R.D₁.q:ℝ) * R.D₂.q ≤ K (left R)^t →
      L ≤ Lproduct R → ∀ B : Table, B.fit R → (∀ p, |B.P.g p| ≤ 1) →
      (∀ p : ↥B.S, 2 ≤ (p.val:ℝ)^t) → B.cost ≤ t * log (K (left R)) → B.Moments R a := by
  obtain ⟨C,U,hC,hU⟩ := FirstMoment.uniform (show 0 < (1:ℝ)/4 by norm_num) zero_lt_one H
  obtain ⟨D,V,hD,hV⟩ := ProductTail.mixed_trace A H hh F (show 0 < (1:ℝ)/4 by norm_num) ht
  obtain ⟨G,W,hG,hW⟩ := Petersson.estimates (2-8*a) 1 (by linarith)
    zero_lt_one H.petersson
  obtain ⟨Z,hZ⟩ := eventually_atTop.1
    ((lost_power (C := C+D) (A := a+2*t) (B := -1/2+a+2*t)
      (lt_min zero_lt_one hL) (by linarith)).and
    (lost_power (C := G) (A := 4*a+6*t) (B := -1-4) zero_lt_one (by linarith)))
  refine ⟨max (max U V) (max W Z),fun R hk hq hl B hf hg hb hc => ?_⟩
  let k := K (left R)
  have hk1 : 1 < k := weight_gt _
  have hk0 := zero_lt_one.trans hk1
  have hG' := zero_lt_one.trans_le hG
  have h₁ : 1 ≤ (R.D₁.q:ℝ) := by exact_mod_cast R.D₁.positive
  have h₂ : 1 ≤ (R.D₂.q:ℝ) := by exact_mod_cast R.D₂.positive
  obtain ⟨hUV,hWZ⟩ := max_le_iff.mp hk
  obtain ⟨hu,hv⟩ := max_le_iff.mp hUV
  obtain ⟨hw,hz⟩ := max_le_iff.mp hWZ
  obtain ⟨he,hd⟩ := hZ k hz
  apply B.moments R hh (E := (C+D)*k^(-1/2+a+2*t)) (D := G*k^(-1-4)) ha ha' ht (by positivity) (by positivity) hf hg hb hc
    (he.trans (min_le_min le_rfl hl)) hd
  · intro m hm hs
    have hx : (R.D₁.q:ℝ)*R.D₂.q*m ≤ k^(2*(a+t)) := by
      apply (mul_le_mul hq hs (Nat.cast_nonneg _) (by positivity)).trans
      change k^t * (k^a)^2 ≤ _
      rw [← Real.rpow_mul_natCast hk0.le,← Real.rpow_add hk0]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le hk1.le (by linarith)
    have hy := hx.trans (Real.rpow_le_rpow_of_exponent_le hk1.le
      (show 2*(a+t) ≤ 1-1/4 by linarith))
    have hxy : C*k^(-(1:ℝ)) ≤ (C+D)*k^(-1/2+a+2*t) :=
      mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hk1.le (by linarith))
        (by positivity) (by positivity)
    refine ⟨(hU (left R) hu m ⟨R.admissible₁,hm,le_trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans h₁) h₂)
        (Nat.cast_nonneg m)) hy⟩).trans hxy,
      (hU (Joint.second R) hu m ⟨R.admissible₂,hm,le_trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans h₂) h₁)
        (Nat.cast_nonneg m)) hy⟩).trans hxy,?_⟩
    have hsq : √((R.D₁.q:ℝ)*R.D₂.q*m) ≤ k^(a+t) := by
      apply Real.sqrt_le_iff.mpr
      rw [← Real.rpow_mul_natCast hk0.le,mul_comm (a+t)]
      push_cast
      exact ⟨by positivity,hx⟩
    apply (hV R hv m hm hy).trans
    apply (mul_le_mul_of_nonneg_left hsq (show 0 ≤ D*k^(-1/2+t) by positivity)).trans
    rw [mul_assoc,← Real.rpow_add hk0,show -1/2+t+(a+t) = -1/2+a+2*t by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro m hm hs
    apply (hW (left R) hw).2 1 m (by simp) hm
    rw [Nat.cast_one,one_mul]
    apply hs.trans
    rw [← Real.rpow_mul_natCast hk0.le]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hk1.le (by linarith)

end QuadraticTwists.Arithmetic.Large
