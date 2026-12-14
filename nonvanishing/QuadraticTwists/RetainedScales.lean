import QuadraticTwists.SaddleGeometry

/-! # Simultaneous bounds on every retained candidate box -/
noncomputable section
namespace QuadraticTwists.SaddleGeometry
open Real Finset Arithmetic Arithmetic.Sieve DoublePoisson SaddleSum

theorem scales {J : Instance} {Q v : ℕ} {t : Triple} {b : Grid} {η ξ : ℝ}
    (ht : Candidate (Q^2*v) t) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) (hξ : 0 < ξ)
    (hs : (Q:ℝ)^2*v ≤ K J^(1-η)) (hb : b ∈ CandidateSum.boxes J Q v ξ t) :
    C v t b ≤ 4*π*K J^(3/2:ℝ) ∧ √(M b*N b) ≤ K J^3 ∧ |B' Q t b| ≤ 8*C v t b := by
  obtain ⟨hw,_,hz⟩ := mem_filter.mp hb
  have hk := weight_gt J
  have hp := zero_lt_one.trans hk
  have hd : Window.Data (K J) Q v ξ := by
    refine ⟨hk.le,by exact_mod_cast SaddleCut.q_pos ht,
      by exact_mod_cast SaddleCut.v_pos ht,hs.trans ?_,hx⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk.le
      (show 1-η ≤ 1 by linarith)
  have hc := (Window.scaling hd hw hs (by linarith)).1
  rw [Nat.sub_add_cancel ht.1] at hc
  refine ⟨hc,?_,?_⟩
  · have hs' := (Window.criterion hd).mp hw
    simp only [DyadicTail.Removed,not_or,not_le] at hs'
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [sq]
    exact mul_le_mul (hs'.1.le.trans hd.upper) (hs'.2.1.le.trans hd.upper)
      (pn b).le (by positivity)
  · rw [Frequency.kept,Nat.sub_add_cancel ht.1] at hz
    have h := (Frequency.survivor hz).1
    rw [Frequency.R,Frequency.radius,freq_eq,freq_eq] at h
    exact ((le_max_right _ _).trans_lt h).le

end QuadraticTwists.SaddleGeometry
