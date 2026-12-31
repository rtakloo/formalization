import Manin.HeckeTauberian

/-! A28. Convert Kato's positive-index Dirichlet series and real cutoffs
to the padded sequence and floor convention in the arithmetic argument. -/

namespace Manin

open Filter Topology Set

/-- Kato, *A remark on the Wiener-Ikehara Tauberian theorem*,
https://arxiv.org/pdf/1406.0427, Theorem 3.1 with d = m = ℓ = 1.
The function H extends the pole-cleared series across 1. -/
def UnitaryKato : Prop :=
  ∀ (a : {n : ℕ // 0 < n} → ℝ) (A : ℝ) (U : Set ℂ) (L H : ℂ → ℂ),
    (∀ n, 0 ≤ a n) → 0 < A → IsOpen U → {s : ℂ | 1 ≤ s.re} ⊆ U →
    (∀ s : ℂ, 1 < s.re →
      Summable (fun n => ‖(a n : ℂ) / (n.val : ℂ) ^ s‖) ∧
      HasSum (fun n => (a n : ℂ) / (n.val : ℂ) ^ s) (L s)) →
    DifferentiableOn ℂ L (U \ {1}) → DifferentiableOn ℂ H U →
    (∀ s ∈ U \ {1}, H s = (s - 1) * L s) → H 1 = (A : ℂ) →
    Tendsto (fun X : ℝ => (∑' n : {n : ℕ // 0 < n}, if (n.val : ℝ) ≤ X then a n else 0) / (A * X))
      atTop (𝓝 1)

private theorem positive_series {E : Type} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ → E} {b : E} (hf : HasSum f b) (hz : f 0 = 0) :
    HasSum (fun n : {n : ℕ // 0 < n} => f n.val) b := by
  have hs : Function.support f ⊆ {n : ℕ | 0 < n} := by
    intro n hn
    exact Nat.pos_of_ne_zero fun h => hn (by rw [h, hz])
  exact (hasSum_subtype_iff_of_support_subset hs).mpr hf

private theorem kato_cutoff (a : ℕ → ℝ) (hz : a 0 = 0) (X : ℝ) :
    (∑' n : {n : ℕ // 0 < n}, if (n.val : ℝ) ≤ X then a n.val else 0) =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n := by
  let f (n : ℕ) := if (n : ℝ) ≤ X then a n else 0
  have hs : Function.support f ⊆ {n : ℕ | 0 < n} := by
    intro n hn
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hn (by simp [f, hz])
  refine (tsum_subtype_eq_of_support_subset hs).trans ?_
  have hm (n : ℕ) (hn : f n ≠ 0) : n ∈ Finset.Icc 1 ⌊X⌋₊ := by
    have hp : 0 < n := hs hn
    refine Finset.mem_Icc.mpr ⟨hp, (Nat.le_floor_iff' hp.ne').mpr ?_⟩
    exact of_not_not fun h => hn (if_neg h)
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊) (fun n hn => by
    exact Classical.byContradiction fun h => hn (hm n h))]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  exact if_pos ((Nat.le_floor_iff' (Nat.ne_of_gt hl)).mp hu)

theorem unitary_kato_apply (h : UnitaryKato) : SimplePoleTauberian := by
  intro a A U G hz ha hA ho hu hg hs
  let L (s : ℂ) := G s + (A : ℂ) / (s - 1)
  let H (s : ℂ) := (s - 1) * G s + (A : ℂ)
  have hL : DifferentiableOn ℂ L (U \ {1}) :=
    (hg.mono diff_subset).add ((differentiableOn_const _).div
      (differentiableOn_id.sub (differentiableOn_const _))
      (fun _ hx => sub_ne_zero.mpr hx.2))
  have hH : DifferentiableOn ℂ H U :=
    (((differentiableOn_id.sub (differentiableOn_const _)).mul hg).add
      (differentiableOn_const _))
  have he (s : ℂ) (hs' : s ∈ U \ {1}) : H s = (s - 1) * L s := by
    have hn : s - 1 ≠ 0 := sub_ne_zero.mpr hs'.2
    unfold H L
    rw [mul_add, mul_div_cancel₀ _ hn]
  have ht := h (fun n => a n.val) A U L H (fun _ => ha _) hA ho hu
    (fun s hss => by
      obtain ⟨hn, hsum⟩ := hs s hss
      have h₁ := (positive_series hn.hasSum (by simp [hz])).summable
      have h₂ := positive_series hsum (by simp [hz])
      simpa only [Complex.cpow_neg, div_eq_mul_inv] using And.intro h₁ h₂)
    hL hH he (by simp [H])
  simp_rw [kato_cutoff a hz] at ht
  have hm := ht.mul_const A
  rw [one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  field_simp
  rw [mul_assoc]

end Manin
