import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Manuscript v1.tex §22, lines 5078–5088 (finite unions of compatible
families) and §30, lines 7036–7059 (Corollary `allpatterns`).

Inputs are in the form produced by HilbertAdjointQuarterTransfer: for
each part `j` a count limit `r n * N j n → b j > 0`, valid in either
sign, and the harmonic-to-ordinary lower bound `q < r n * T j n` for
every `q < b j / 4` along the weights where the part has positive
global sign (`active n j`). The equality of the limiting masses of a
pattern and its flip at one prime of `N₀` (the local test twisted by
`ξ ∘ det`) is a hypothesis. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Filter Topology
open scoped Classical

/-- Lines 5078–5088: in every active part, eventually and simultaneously,
the event exceeds the proportion `p < 1/4`; summing gives the union. -/
theorem union_quarter {J : Type} [Fintype J] (active : ℕ → J → Prop)
    (N T : J → ℕ → ℝ) (hN : ∀ j n, 0 ≤ N j n)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (b : J → ℝ) (hb : ∀ j, 0 < b j)
    (count : ∀ j, Tendsto (fun n => r n * N j n) atTop (𝓝 (b j)))
    (quarter : ∀ j, ∀ q < b j / 4, ∀ᶠ n in atTop, active n j → q < r n * T j n)
    (p : ℝ) (hp : p < 1/4) :
    ∀ᶠ n in atTop, (∃ j, active n j) →
      p * ∑ j ∈ univ.filter (active n), N j n < ∑ j ∈ univ.filter (active n), T j n := by
  set p' := max p 0 with hp'
  have p0 : 0 ≤ p' := le_max_right _ _
  have p4 : p' < 1/4 := max_lt hp (by norm_num)
  have ev : ∀ᶠ n in atTop, ∀ j, active n j → p * N j n < T j n := by
    rw [Filter.eventually_all]
    intro j
    have hδ : 0 < (1/4 - p') * b j / 2 := by
      have := mul_pos (sub_pos.mpr p4) (hb j)
      linarith
    filter_upwards [Metric.tendsto_nhds.mp (count j) _ hδ,
      quarter j (b j / 4 - (1/4 - p') * b j / 2) (by linarith)] with n h1 h2 ha
    rw [Real.dist_eq] at h1
    have u := (abs_lt.mp h1).2
    have l := h2 ha
    have rN : 0 ≤ r n * N j n := mul_nonneg (hr n).le (hN j n)
    have a1 : p * (r n * N j n) ≤ p' * (r n * N j n) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) rN
    have a2 : p' * (r n * N j n) ≤ p' * (b j + (1/4 - p') * b j / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) p0
    have a3 : p' * (b j + (1/4 - p') * b j / 2) ≤ b j / 4 - (1/4 - p') * b j / 2 := by
      have := mul_nonneg (mul_nonneg (sub_pos.mpr p4).le (hb j).le) (by linarith : 0 ≤ 1 - p')
      nlinarith
    have fin : r n * (p * N j n) < r n * T j n := by
      calc r n * (p * N j n) = p * (r n * N j n) := by ring
        _ < r n * T j n := by linarith
    exact lt_of_mul_lt_mul_left fin (hr n).le
  filter_upwards [ev] with n hn hne
  rw [mul_sum]
  obtain ⟨j,hj⟩ := hne
  exact sum_lt_sum_of_nonempty ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    fun i hi => hn i (mem_filter.mp hi).2

/-- If the active parts carry half of the limiting mass at every weight, the events in the
active parts are at least one eighth of the whole union. -/
theorem half_mass_eighth {J : Type} [Fintype J] [Nonempty J] (active : ℕ → J → Prop)
    (N T : J → ℕ → ℝ) (hT : ∀ j n, 0 ≤ T j n) (hTN : ∀ j n, T j n ≤ N j n)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (b : J → ℝ) (hb : ∀ j, 0 < b j)
    (count : ∀ j, Tendsto (fun n => r n * N j n) atTop (𝓝 (b j)))
    (quarter : ∀ j, ∀ q < b j / 4, ∀ᶠ n in atTop, active n j → q < r n * T j n)
    (half : ∀ n, ∑ j ∈ univ.filter (active n), b j = (∑ j, b j) / 2) :
    1/8 ≤ liminf (fun n => (∑ j, T j n) / (∑ j, N j n)) atTop := by
  set B := ∑ j, b j with hBdef
  have hB : 0 < B := sum_pos (fun j _ => hb j) univ_nonempty
  have hc : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have h0 (n : ℕ) : 0 ≤ (∑ j, T j n) / (∑ j, N j n) :=
    div_nonneg (sum_nonneg fun j _ => hT j n)
      (sum_nonneg fun j _ => (hT j n).trans (hTN j n))
  have h1 (n : ℕ) : (∑ j, T j n) / (∑ j, N j n) ≤ 1 :=
    div_le_one_of_le₀ (sum_le_sum fun j _ => hTN j n)
      (sum_nonneg fun j _ => (hT j n).trans (hTN j n))
  apply (le_liminf_iff (isBoundedUnder_of_eventually_le
    (Eventually.of_forall h1)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall h0))).mpr
  intro p hp
  by_cases hp0 : p < 0
  · exact Eventually.of_forall fun n => hp0.trans_le (h0 n)
  push_neg at hp0
  set d := (1/8 - p) * B / 2 with hd
  have dpos : 0 < d := by
    have := mul_pos (sub_pos.mpr hp) hB
    rw [hd]; linarith
  set δ := d / (Fintype.card J : ℝ) with hδ
  have δpos : 0 < δ := div_pos dpos hc
  have cδ : (Fintype.card J : ℝ) * δ = d := by rw [hδ]; field_simp
  have ev : ∀ᶠ n in atTop, ∀ j, |r n * N j n - b j| < δ ∧
      (active n j → b j / 4 - δ < r n * T j n) := by
    rw [Filter.eventually_all]
    intro j
    filter_upwards [Metric.tendsto_nhds.mp (count j) δ δpos,
      quarter j (b j / 4 - δ) (by linarith)] with n a c
    exact ⟨by rwa [Real.dist_eq] at a,c⟩
  filter_upwards [ev] with n hn
  have e1 : r n * ∑ j, N j n ≤ B + d := by
    rw [mul_sum]
    refine (sum_le_sum fun j _ => (by linarith [(abs_lt.mp (hn j).1).2] :
      r n * N j n ≤ b j + δ)).trans_eq ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,cδ]
  have e1' : B - d ≤ r n * ∑ j, N j n := by
    rw [mul_sum]
    refine Eq.trans_le ?_ (sum_le_sum fun j _ => (by linarith [(abs_lt.mp (hn j).1).1] :
      b j - δ ≤ r n * N j n))
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,cδ]
  have e2 : B / 8 - d ≤ r n * ∑ j, T j n := by
    rw [mul_sum]
    have s1 : ∑ j ∈ univ.filter (active n), r n * T j n ≤ ∑ j, r n * T j n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun j _ _ => mul_nonneg (hr n).le (hT j n)
    have s2 : ∑ j ∈ univ.filter (active n), (b j / 4 - δ) ≤
        ∑ j ∈ univ.filter (active n), r n * T j n :=
      sum_le_sum fun j hj => ((hn j).2 (mem_filter.mp hj).2).le
    have s3 : ∑ j ∈ univ.filter (active n), (b j / 4 - δ) =
        B / 2 / 4 - ((univ.filter (active n)).card : ℝ) * δ := by
      rw [sum_sub_distrib,← sum_div,half n,sum_const,nsmul_eq_mul]
    have s4 : ((univ.filter (active n)).card : ℝ) * δ ≤ d := by
      rw [← cδ]
      refine mul_le_mul_of_nonneg_right ?_ δpos.le
      exact_mod_cast (card_filter_le _ _).trans_eq card_univ
    linarith
  have mid : p * (B + d) < B / 8 - d := by
    have := mul_pos (mul_pos (sub_pos.mpr hp) hB) (by linarith : 0 < 1 - p)
    rw [hd]
    nlinarith
  have dB : d < B := by
    have := mul_nonneg hp0 hB.le
    rw [hd]; nlinarith
  have Npos : 0 < ∑ j, N j n :=
    (mul_pos_iff_of_pos_left (hr n)).mp (by linarith)
  rw [lt_div_iff₀ Npos]
  have fin : r n * (p * ∑ j, N j n) < r n * ∑ j, T j n := by
    calc r n * (p * ∑ j, N j n) = p * (r n * ∑ j, N j n) := by ring
      _ ≤ p * (B + d) := mul_le_mul_of_nonneg_left e1 hp0
      _ < B / 8 - d := mid
      _ ≤ _ := e2
  exact lt_of_mul_lt_mul_left fin (hr n).le

/-- Flipping the Atkin–Lehner sign at one prime of `N₀` reverses the product in the
root number formula. -/
theorem pattern_flip_sign {S : Type} [Fintype S] (p₀ : S) (η : S → ℤˣ) :
    ∏ p, Function.update η p₀ (-η p₀) p = -∏ p, η p := by
  rw [prod_update_of_mem (mem_univ p₀),sdiff_singleton_eq_erase,
    ← mul_prod_erase univ η (mem_univ p₀),neg_mul]

/-- The patterns of positive sign carry half of any flip-invariant mass. -/
theorem pattern_half_mass {S : Type} [Fintype S] (p₀ : S) (σ : ℤˣ)
    (b : (S → ℤˣ) → ℝ) (flip : ∀ η, b (Function.update η p₀ (-η p₀)) = b η) :
    ∑ η ∈ univ.filter (fun η : S → ℤˣ => σ * ∏ p, η p = 1), b η = (∑ η, b η) / 2 := by
  have split := sum_filter_add_sum_filter_not univ
    (fun η : S → ℤˣ => σ * ∏ p, η p = 1) b
  have inv (η : S → ℤˣ) : Function.update (Function.update η p₀ (-η p₀)) p₀
      (-(Function.update η p₀ (-η p₀)) p₀) = η := by
    simp
  have eq : ∑ η ∈ univ.filter (fun η : S → ℤˣ => ¬ σ * ∏ p, η p = 1), b η =
      ∑ η ∈ univ.filter (fun η : S → ℤˣ => σ * ∏ p, η p = 1), b η := by
    refine sum_nbij' (fun η => Function.update η p₀ (-η p₀))
      (fun η => Function.update η p₀ (-η p₀)) ?_ ?_ (fun η _ => inv η) (fun η _ => inv η)
      (fun η _ => (flip η).symm)
    · intro η hη
      have h := (mem_filter.mp hη).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [pattern_flip_sign,mul_neg,(Int.units_eq_one_or _).resolve_left h,neg_neg]
    · intro η hη
      have h := (mem_filter.mp hη).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [pattern_flip_sign,mul_neg,h]
      decide
  linarith

/-- Corollary `allpatterns`, last assertion: if `N₀ > 1` the lower limit in the whole
newspace, through all even weights, is at least `1/8`. Here `s n` is `i^K χ_D(-N₀)`. -/
theorem allpatterns_eighth {S : Type} [Fintype S] (p₀ : S) (s : ℕ → ℤˣ)
    (N T : (S → ℤˣ) → ℕ → ℝ) (hT : ∀ η n, 0 ≤ T η n) (hTN : ∀ η n, T η n ≤ N η n)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (b : (S → ℤˣ) → ℝ) (hb : ∀ η, 0 < b η)
    (count : ∀ η, Tendsto (fun n => r n * N η n) atTop (𝓝 (b η)))
    (flip : ∀ η, b (Function.update η p₀ (-η p₀)) = b η)
    (quarter : ∀ η, ∀ q < b η / 4, ∀ᶠ n in atTop,
      s n * ∏ p, η p = 1 → q < r n * T η n) :
    1/8 ≤ liminf (fun n => (∑ η, T η n) / (∑ η, N η n)) atTop := by
  refine half_mass_eighth (fun n η => s n * ∏ p, η p = 1) N T hT hTN r hr b hb count quarter
    (fun n => ?_)
  convert pattern_half_mass p₀ (s n) b flip

end QuadraticTwists.Hilbert.Hecke
