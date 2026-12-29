import HilbertCongruence
import HilbertBessel
import HilbertWWReduction

/-! §25. Absolute local factors of the open WW cell. At a good place
the weight includes q^(-r/2). At infinity the factor 2π/√t cancels
the finite norm factor after taking the product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset Boxes

theorem finite_factor {R : Type*} [CommRing R] [Fintype R]
    (u c : R) (s : Finset (R × R)) (r j q : ℕ) (hq : 1 < q)
    (card : Fintype.card R = q^j) (eq : ∀ p ∈ s, p.1*p.2 = c)
    (ord : R → ℕ) (val : ∀ x, x ∣ c → ord x ≤ min r j)
    (gen : ∀ x, Associated x (u ^ ord x)) (term : R × R → ℂ)
    (ht : ∀ x ∈ s, ‖term x‖ ≤ 1) :
    (q:ℝ)^(-(r:ℝ)/2) * ‖∑ x ∈ s, term x‖ ≤
      ((r:ℝ)+1)*(q:ℝ)^((j:ℝ)-r/2) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hb : ‖∑ x ∈ s, term x‖ ≤ (s.card:ℝ) := by
    simpa using (norm_sum_le s term).trans (sum_le_sum ht)
  have hd : (s.card:ℝ) ≤ ((r:ℝ)+1)*(q:ℝ)^j := by
    exact_mod_cast dvr_pairs u c s r j q card eq ord val gen
  refine (mul_le_mul_of_nonneg_left (hb.trans hd) (by positivity :
    0 ≤ (q:ℝ)^(-(r:ℝ)/2))).trans_eq ?_
  rw [sub_eq_add_neg,rpow_add hp,rpow_natCast,neg_div]
  ring

def archCost : ℝ := 2*π*(2*(2*π*exp 2))^3

theorem arch_factor {n : ℕ} (hn : 3 ≤ n) {t H : ℝ}
    (ht : 0 < t) (hh : 0 < H) (hs : H ≤ 2*((n:ℝ)+1)^2*t)
    (J : ℂ) (h0 : ‖J‖ ≤ 1) (h1 : ‖J‖ ≤ (2*π/√t)^n / n.factorial) :
    √t * (2*π/√t * ‖J‖) ≤ archCost * min 1 (H^(-3/2:ℝ)) := by
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : √t ≠ 0)]
  unfold archCost
  rw [mul_assoc (2*π)]
  exact mul_le_mul_of_nonneg_left (bessel_shell hn ht hh hs (norm_nonneg J) h0 h1)
    (by positivity)

theorem cell_majorant {V : Type*} [Fintype V] {C N : ℝ} (hc : 0 ≤ C) (hn : 0 < N)
    (z : V → ℤ) (t : V → ℝ) (n : V → ℕ) (J : V → ℂ) (f : ℂ)
    (ht : ∀ v, 0 < t v) (hk : ∀ v, 3 ≤ n v)
    (hs : ∀ v, side (z v) ≤ 2*((n v:ℝ)+1)^2*t v)
    (h0 : ∀ v, ‖J v‖ ≤ 1) (h1 : ∀ v, ‖J v‖ ≤ (2*π/√(t v))^(n v) / (n v).factorial)
    (localBound : ‖f‖ ≤ C*N^(1/8:ℝ)*(∏ v, √(t v)) * ∏ v, 2*π/√(t v) * ‖J v‖) :
    ‖f‖ ≤ (C * archCost^Fintype.card V)*N^(1/8:ℝ) *
      ∏ v, min 1 (side (z v)^(-3/2:ℝ)) := by
  rw [mul_assoc (C*N^(1/8:ℝ)),← prod_mul_distrib] at localBound
  have h := prod_le_prod (s := univ) (fun v _ => by have := ht v; positivity)
    (fun v _ => arch_factor (hk v) (ht v) (side_pos _) (hs v) (J v) (h0 v) (h1 v))
  conv_rhs at h => rw [prod_mul_distrib,prod_const,card_univ]
  exact localBound.trans ((mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ C*N^(1/8:ℝ))).trans_eq (by ring))

end QuadraticTwists.Hilbert.Hecke
