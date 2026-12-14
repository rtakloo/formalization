import QuadraticTwists.MarkedDetector

/-! # A larger trace radius without changing the sharp mollifier -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Finset Real Squarefree TraceError HarmonicBox Filter Topology

theorem shifted_large (B : Box) (hx : 1 ≤ B.X) {L : ℝ} (hl : B.X ≤ L) {s n : ℕ}
    (hs : 0 < s) (hn : 0 < n) (hN : (n:ℝ) ≤ L^2)
    (f : ℕ → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hf : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ s*L^3 → |f r| ≤ e) :
    |shiftedLinear B s n f / (2*B.normalizer)| ≤ L^5 * e := by
  have hp := h_one B hx
  rw [abs_div,abs_of_pos (by linarith : 0 < 2*B.normalizer)]
  refine (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*B.normalizer)).trans ?_
  unfold shiftedLinear
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show L^5*e = L^3*(L^2*e) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((sharp_cost B hx).trans (pow_le_pow_left₀ (by linarith) hl 3)) (by positivity))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro m _
  rw [abs_mul]
  by_cases hz : sharp B.p B.X m = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (FirstMoment.character _ _)).trans ?_
  let D := ((ix B m).gcd n).divisors
  have hD : D ⊆ Icc 1 n := by
    intro b hb
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb,
      Nat.le_of_dvd hn (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1).2⟩
  have hcard : (D.card:ℝ) ≤ L^2 := by
    have hb := card_le_card hD
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
    exact (Nat.cast_le.mpr hb).trans hN
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _b ∈ D, e) ?_ ?_)
  · refine sum_le_sum fun b hb => hf _ ?_ ?_
    · obtain ⟨hu,hv⟩ := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hb).1
      have h := Nat.pos_of_mem_divisors hb
      exact Nat.mul_pos hs (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (ix_pos B m) hu) h)
        (Nat.div_pos (Nat.le_of_dvd hn hv) h))
    · push_cast
      have hm := (Nat.cast_le (α:=ℝ)).mpr (Nat.div_le_self (ix B m) b)
      have hu := (Nat.cast_le (α:=ℝ)).mpr (Nat.div_le_self n b)
      rw [show L^3=L*L^2 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hm.trans ((sharp_support B m hz).trans hl))
        (hu.trans hN) (by positivity) (by linarith)) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard he


theorem moving_large (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {s : ℕ} (hs : LocalIndex P s)
    {δ a t M A : ℝ} (hm : 0 < M) (ha : 0 < a) (ht₀ : 0 < t) (hta : t ≤ a) (hd : δ + 3*a < 1) (hA : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      sign J.F J.D = 1 → (J.D.q:ℝ) ≤ M * K J ^ δ →
      ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (K J ^ a)^2 → s.Coprime n →
      let B := box J P t
      |mean J.F (fun i => eigen J.F i s * (B.value i * eigen J.F i n)) -
        shiftedLinear B s n (testedMain J.D P) / (2*B.normalizer)| ≤ C*K J^(-A) := by
  have heta : 0 < (1-δ-3*a)/2 := by linarith
  obtain ⟨C,K₁,hC,ht⟩ := uniform_tested heta (show 0 < A+5*a by positivity) H hh
  let Q : ℕ := s * ∏ p ∈ P, p
  have hQ : 1 ≤ Q := Nat.mul_pos hs.1 (prod_pos (fun p h => (hp p h).pos))
  obtain ⟨K₂,h₂⟩ := eventually_atTop.mp (Cost.fit (δ := δ) (θ := 3*a/2)
    (z := 1-(1-δ-3*a)/2) hm (show 1 ≤ (Q:ℝ) by exact_mod_cast hQ)
    (show (0:ℝ) < 1 by norm_num) (by linarith))
  refine ⟨4^P.card*C,max K₁ K₂,by positivity,?_⟩
  intro J hk had hq n hn hN hc B
  have hk' := zero_lt_one.trans (weight_gt J)
  have hf := h₂ (K J) ((le_max_right _ _).trans hk) J.D.q (by exact_mod_cast J.D.positive) hq
  unfold Cost.radius at hf
  rw [Real.rpow_one,← Real.rpow_two,← Real.rpow_mul hk'.le,div_mul_cancel₀ _ (by norm_num),
    mul_comm (Q:ℝ),mul_comm (3:ℝ) a,Real.rpow_mul hk'.le,show (K J ^ a) ^ (3:ℝ) = (K J ^ a)^3 by norm_cast] at hf
  rw [mul_comm a (3:ℝ)] at hf
  have hsave : (K J^a)^5 * ((4:ℝ)^P.card * (C*K J^(-(A+5*a)))) =
      4^P.card*C*K J^(-A) := by
    rw [← Real.rpow_mul_natCast hk'.le]
    push_cast
    rw [← mul_assoc ((4:ℝ)^P.card),mul_left_comm,← Real.rpow_add hk']
    ring_nf
  change |mean B.J.F (fun i => eigen B.J.F i s * (B.value i * eigen B.J.F i n)) -
    shiftedLinear B s n (testedMain B.J.D B.P) / (2*B.normalizer)| ≤ _
  rw [moving_identity B hh hs hn hc,add_div,add_sub_cancel_left,← hsave]
  apply shifted_large B (valid J P ht₀) (show B.X ≤ K J ^ a from
    Real.rpow_le_rpow_of_exponent_le (weight_gt J).le hta) hs.1 hn hN _ (by positivity)
  intro r hr hR
  apply ht J ((le_max_left _ _).trans hk) had P hp r hr
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hf
  dsimp only [Q]
  rw [Nat.cast_mul,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _)).trans_eq
    (by ring)

end QuadraticTwists.Arithmetic.Sieve
