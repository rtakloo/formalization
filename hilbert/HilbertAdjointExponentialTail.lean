import HilbertMollifierReciprocal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §29, lines 6940–6962. The exponential tail needs only a crude
count of divisors, obtained from the linear ideal count. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm

theorem adjoint_ideal_cube (C : ℝ) (hc : 0 ≤ C)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ C * Y) :
    Summable (fun a : I => 1 / (N a : ℝ)^3) := by
  have hs := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C
  apply summable_of_sum_le (fun a => by positivity) (c := ∑' n : ℕ, C * (1 / (n : ℝ)^2))
  intro s
  rw [← sum_fiberwise_of_maps_to (g := fun a : I => N a) (t := s.image (fun a => N a))
    (fun _ h => mem_image_of_mem _ h) (fun a : I => 1 / (N a : ℝ)^3)]
  refine le_trans ?_ (hs.sum_le_tsum (s.image (fun a => N a)) (fun _ _ => by positivity))
  refine sum_le_sum fun n _ => ?_
  let t := s.filter (fun a => N a = n)
  have eq : (∑ a ∈ t, 1 / (N a : ℝ)^3) = (t.card:ℝ) * (1 / (n : ℝ)^3) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
  rw [eq]
  by_cases hn : n = 0
  · simp [hn]
  have hp : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have sub : t ⊆ awayIdeals ∅ n := by
    intro a ha
    have e := (mem_filter.mp ha).2
    refine (awayIdeals_mem _).mpr ⟨?_,by rw [e],by simp⟩
    exact mt Ideal.absNorm_eq_zero_iff.mpr (e ▸ hn)
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sub)).trans
    (count _ hp)) (by positivity : 0 ≤ 1 / (n : ℝ)^3)).trans_eq ?_
  have h : 0 < (n : ℝ) := by linarith
  field_simp
  ring

theorem adjoint_exp_decay :
    ∀ᶠ K : ℝ in atTop, ∀ n : ℝ, K^(1/8:ℝ) < n →
      n^4 * exp (-n / K^(1/16:ℝ)) ≤ exp (-(1/2)*K^(1/16:ℝ)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 (1/2)
    (by norm_num)).eventually_lt_const zero_lt_one
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually (eventually_ge_atTop M)]
    with K hk hm
  intro n hn
  let Y := K^(1/16:ℝ)
  have hy : 0 < Y := by unfold Y; positivity
  have hn' : Y^2 < n := by
    unfold Y
    rwa [← rpow_mul_natCast hk.le,show (1/16:ℝ)*(↑(2:ℕ):ℝ) = 1/8 by norm_num]
  let x := n/Y
  have hxy : Y ≤ x := (le_div_iff₀ hy).mpr (by rw [← sq]; exact hn'.le)
  have hx := hy.trans_le hxy
  have h1 := hM x (hm.trans hxy)
  change x ^ (8:ℝ) * exp (-(1/2)*x) < 1 at h1
  rw [show (8:ℝ) = (↑(8:ℕ):ℝ) by norm_num,rpow_natCast] at h1
  have hn2 : n ≤ x^2 := by
    rw [sq]
    exact (div_mul_cancel₀ n hy.ne').symm.le.trans (mul_le_mul_of_nonneg_left hxy hx.le)
  have h4 := pow_le_pow_left₀ (by linarith [sq_nonneg Y]) hn2 4
  rw [← pow_mul] at h4
  rw [show -n / K^(1/16:ℝ) = -(1/2)*x + -(1/2)*x by unfold x Y; ring,
    exp_add,← mul_assoc]
  exact (mul_le_mul ((mul_le_mul_of_nonneg_right h4 (exp_pos _).le).trans h1.le)
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (by norm_num : -(1/2:ℝ) ≤ 0)))
    (exp_pos _).le zero_le_one).trans_eq (one_mul _)

def adjointTail (S : Set I) (K : ℝ) (l : I → ℂ) (a : I) : ℂ :=
  if K^(1/8:ℝ) < (N a:ℝ) ∧ ∀ p ∈ S, ¬ p ∣ a then
    l (a^2) / (N a : ℂ) * (exp (-(N a:ℝ) / K^(1/16:ℝ)) : ℂ) else 0

/-- A discriminant-dependent constant works simultaneously for all
coefficient systems satisfying the divisor bound away from S. -/
theorem adjoint_exponential_tail (C : ℝ) (hc : 0 ≤ C)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ C * Y) :
    ∃ D : ℝ, ∀ᶠ K : ℝ in atTop, ∀ (S : Set I) (l : I → ℂ),
    (∀ a : I, a ≠ 0 → (∀ p ∈ S, ¬ p ∣ a) →
      ∃ t : Finset I, (∀ d, d ∈ t ↔ d ∣ a^2) ∧ ‖l (a^2)‖ ≤ t.card) →
    Summable (adjointTail S K l) ∧
      (∑' a, ‖adjointTail S K l a‖) ≤ D * exp (-(1/2)*K^(1/16:ℝ)) := by
  let g := fun a : I => 1 / (N a : ℝ)^3
  have hg : Summable g := adjoint_ideal_cube C hc count
  refine ⟨C * ∑' a, g a,?_⟩
  filter_upwards [adjoint_exp_decay,eventually_gt_atTop (0:ℝ)] with K hdec hk
  intro S l hl
  let E := exp (-(1/2)*K^(1/16:ℝ))
  have he : 0 < E := exp_pos _
  have dom (a : I) : ‖adjointTail S K l a‖ ≤ C * E * g a := by
    unfold adjointTail g
    split_ifs with h
    · have hp := (rpow_pos_of_pos hk (1/8)).trans h.1
      have h0 : N a ≠ 0 := by exact_mod_cast hp.ne'
      have ha := mt Ideal.absNorm_eq_zero_iff.mpr h0
      obtain ⟨t,ht,hb⟩ := hl a ha h.2
      have hn : 1 ≤ (N a:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have sub : t ⊆ awayIdeals ∅ ((N a:ℝ)^2) := by
        intro d hd
        have v := map_dvd N ((ht d).mp hd)
        rw [map_pow] at v
        have p := pow_pos (Nat.pos_of_ne_zero h0) 2
        refine (awayIdeals_mem _).mpr ⟨?_,?_,by simp⟩
        · exact mt Ideal.absNorm_eq_zero_iff.mpr (ne_zero_of_dvd_ne_zero p.ne' v)
        · exact_mod_cast Nat.le_of_dvd p v
      have bound := hb.trans ((Nat.cast_le.mpr (card_le_card sub)).trans
        (count _ (one_le_pow₀ hn)))
      rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_of_nonneg (exp_pos _).le]
      refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right bound hp.le)
        (exp_pos _).le).trans ?_
      have h' := mul_le_mul_of_nonneg_left (hdec _ h.1) hc
      change _ ≤ C * E at h'
      rw [mul_one_div,le_div_iff₀ (by positivity)]
      exact le_trans (le_of_eq (by field_simp; ring)) h'
    · rw [norm_zero]
      positivity
  have hsum := hg.mul_left (C*E)
  have htail := Summable.of_norm_bounded _ hsum dom
  refine ⟨htail,(htail.norm.tsum_le_tsum dom hsum).trans_eq ?_⟩
  rw [tsum_mul_left]
  unfold E
  ring

end QuadraticTwists.Hilbert.Hecke
