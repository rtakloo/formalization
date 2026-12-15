import QuadraticTwists.ResonatorTrace

/-! # Power savings in the three twisted moments and the eighth moment -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Finset Sieve Resonance TraceError Filter Topology

structure Table where
  S : Finset ℕ
  hp : ∀ p ∈ S, Nat.Prime p
  P : Local ↥S
  w : ↥S → ℝ
  squares : ∀ p, (w p)^2 = (P.g p)^2
  logs : ∀ p, P.ℓ p = log p.val

namespace Table
variable (B : Table)

def cost := ∑ p, (B.P.g p)^2
def fit (R : Pair) := (∀ p, B.w p * alpha R.D₁ p.val = B.P.u p) ∧
  (∀ p, B.w p * alpha R.D₂ p.val = B.P.u p)
def r (R : Pair) (a : ℝ) := resonator R.F (K (left R)^a) B.w

theorem budget {k a t : ℝ} (hk : 1 < k) (_ha : 0 < a) (ha' : a < 1/4)
    (ht : 0 < t) (hc : B.cost ≤ t * log k) :
    loss (k^a) B.w t 2 ≤ k^(a+2*t) ∧ loss (k^a) B.w t 8 ≤ k^(4*a+6*t) := by
  have hk0 := zero_lt_one.trans hk
  have h := cut_bound B.hp (show 0 ≤ k^a by positivity) B.w
  simp_rw [B.squares] at h
  have hlo : (∑ x, |cut (k^a) B.w x|)^2 ≤ k^(a+t) := by
    rw [Real.rpow_add hk0,Real.rpow_def_of_pos hk0 t,mul_comm _ t]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) (by positivity))
  have he (d : ℕ) (hd : d ≤ 8) : ((k^a)^d)^t ≤ k^(2*t) := by
    rw [← Real.rpow_mul_natCast hk0.le,← Real.rpow_mul hk0.le]
    apply Real.rpow_le_rpow_of_exponent_le hk.le
    apply mul_le_mul_of_nonneg_right _ ht.le
    have hd' : (d:ℝ) ≤ 8 := by exact_mod_cast hd
    nlinarith
  constructor
  · unfold loss
    rw [show a+2*t = (a+t)+t by ring,Real.rpow_add hk0]
    apply mul_le_mul hlo _ (by positivity) (by positivity)
    rw [← Real.rpow_mul_natCast hk0.le,← Real.rpow_mul hk0.le]
    apply Real.rpow_le_rpow_of_exponent_le hk.le
    push_cast
    nlinarith
  · unfold loss
    rw [show (8:ℕ) = 2*4 by norm_num,pow_mul]
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hlo 4)
      (he 8 le_rfl) (by positivity) (by positivity)).trans
    rw [← Real.rpow_mul_natCast hk0.le,← Real.rpow_add hk0]
    push_cast
    ring_nf; exact le_rfl

structure Moments (R : Pair) (a : ℝ) : Prop where
  fx : mean R.F (fun i => central (left R) i * B.r R a i ^ 2) ≤
    2*B.P.trunc 1 (a*log (K (left R))) + 1
  fy : mean R.F (fun i => central (Joint.second R) i * B.r R a i ^ 2) ≤
    2*B.P.trunc 1 (a*log (K (left R))) + 1
  xy : 4*Lproduct R*B.P.trunc 2 (a*log (K (left R))) - Lproduct R ≤
    mean R.F (fun i => central (left R) i * central (Joint.second R) i * B.r R a i ^ 2)
  power : mean R.F (fun i => B.r R a i ^ 8) ≤ 1 + exp (322 * B.cost)

theorem moments (R : Pair) (hh : SecondStart.Hecke) {a t E D : ℝ}
    (ha : 0 < a) (ha' : a < 1/4) (ht : 0 < t)
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hf : B.fit R) (hg : ∀ p, |B.P.g p| ≤ 1)
    (hb : ∀ p : ↥B.S, 2 ≤ (p.val:ℝ)^t) (hc : B.cost ≤ t * log (K (left R)))
    (he : (K (left R))^(a+2*t) * E ≤ min 1 (Lproduct R))
    (hd : (K (left R))^(4*a+6*t) * D ≤ 1)
    (hm : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ ((K (left R))^a)^2 →
      |firstError (left R) m| ≤ E ∧ |firstError (Joint.second R) m| ≤ E ∧ |mixedError R m| ≤ E)
    (h8 : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ ((K (left R))^a)^8 → |off (left R) 1 m| ≤ D) :
    B.Moments R a := by
  have hk := weight_gt (left R)
  have hk0 := zero_lt_one.trans hk
  have hN : 0 < K (left R)^a := by positivity
  obtain ⟨h₂,h₈⟩ := B.budget hk ha ha' ht hc
  have h2 := le_min_iff.mp ((mul_le_mul_of_nonneg_right h₂ hE).trans he)
  have hX := (first_trace B.hp hh B.P hN B.w (left R) hf.1 B.squares B.logs hE ht.le hb
    fun m h l => (hm m h l).1).trans h2.1
  have hY := (first_trace B.hp hh B.P hN B.w (Joint.second R) hf.2 B.squares B.logs hE ht.le hb
    fun m h l => (hm m h l).2.1).trans h2.1
  have hZ := (mixed_trace B.hp hh B.P hN B.w R hf.1 hf.2 B.squares B.logs hE ht.le hb
    fun m h l => (hm m h l).2.2).trans h2.2
  rw [Real.log_rpow hk0] at hX hY hZ
  have hw (p) : |B.w p| ≤ 1 := ((sq_eq_sq_iff_abs_eq_abs _ _).mp (B.squares p)).le.trans (hg p)
  have hU := eighth_trace B.hp hh _ B.w (left R) hw hD ht.le hb h8
  simp_rw [B.squares] at hU
  refine ⟨?_,?_,?_,hU.trans (add_le_add ((mul_le_mul_of_nonneg_right h₈ hD).trans hd) le_rfl)⟩
  · exact sub_le_iff_le_add'.mp (abs_le.mp hX).2
  · exact sub_le_iff_le_add'.mp (abs_le.mp hY).2
  · simpa only [sub_eq_add_neg,add_comm] using
      (le_sub_iff_add_le.mp (abs_le.mp hZ).1)

end Table
end QuadraticTwists.Arithmetic.Large
