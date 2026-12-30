import Manin.WindowStable
import Manin.IdealLimit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! §3, Lemma 3.3. Multiply one-dimensional bounds for the variation
on translates of fixed boxes. Each coordinate can use its own index set.
The empty product has a single index and constant one. -/

namespace Manin

open Filter Set Topology
open scoped BoundedContinuousFunction

variable {P : Type*} {N : P → ℝ} {χ : P → ℂ} {W : ℝ → Finset P} {c : ℝ}

def IntervalBound (L : P → ℝ) (w : P → ℂ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∃ S : Finset P,
    (∀ i, L i - t ∈ Ioc (-R) R → i ∈ S) ∧ ∑ i ∈ S, ‖w i‖ ≤ C

theorem intervalBound_ideal [DecidableEq P] (hN : ∀ i, 1 ≤ N i)
    (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hcnt : Tendsto (fun X : ℝ => ((W X).card : ℝ) / X) atTop (𝓝 c))
    (hn : ∀ i, ‖χ i‖ ≤ 1) :
    IntervalBound (fun i => Real.log (N i)) (fun i => χ i / (N i : ℂ)) := by
  intro R
  obtain ⟨C,hC,h⟩ := ideal_variation_bound hN hW hcnt hn (-R) R
  exact ⟨C,hC,fun t => ⟨idealWindow W (-R) R t,
    fun i hi => (mem_idealWindow hN hW (-R) R t i).mpr hi,h t⟩⟩

theorem intervalBound_missing : IntervalBound (fun _ : Unit => (0 : ℝ)) (fun _ => 1) := by
  intro R
  exact ⟨1,zero_le_one,fun t => ⟨Finset.univ,fun _ _ => Finset.mem_univ _, by simp⟩⟩

variable {I : Type*} [Fintype I] {α : I → Type*} {L : ∀ j, α j → ℝ} {w : ∀ j, α j → ℂ}

theorem finite_tensor_sublevels (hf : ∀ j b, {i | L j i ≤ b}.Finite)
    (b : I → ℝ) : {x : ∀ j, α j | (fun j => L j (x j)) ≤ b}.Finite := by
  classical
  let S := Fintype.piFinset (fun j => (hf j (b j)).toFinset)
  apply S.finite_toSet.subset
  intro x hx
  exact Fintype.mem_piFinset.mpr fun j => ((hf j (b j)).mem_toFinset).mpr (hx j)

theorem tensor_variation (h : ∀ j, IntervalBound (L j) (w j)) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : I → ℝ, ∃ S : Finset (∀ j, α j),
      (∀ x, (∀ j, L j (x j) - t j ∈ Ioc (-R) R) → x ∈ S) ∧
      ∑ x ∈ S, ‖∏ j, w j (x j)‖ ≤ C := by
  classical
  choose C hC hS using fun j => h j R
  refine ⟨∏ j, C j, Finset.prod_nonneg (fun j _ => hC j), fun t => ?_⟩
  choose S hS' hb using fun j => hS j (t j)
  refine ⟨Fintype.piFinset S,fun x hx => Fintype.mem_piFinset.mpr
    (fun j => hS' j _ (hx j)),?_⟩
  simp_rw [norm_prod]
  rw [← Finset.prod_univ_sum S (fun j i => ‖w j i‖)]
  exact Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun i _ => norm_nonneg _)
    (fun j _ => hb j)

theorem tensor_ideal_bound (h : ∀ j, IntervalBound (L j) (w j))
    {ψ : (I → ℝ) → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ M : ℝ, ∀ t : I → ℝ, ‖∑' x : ∀ j, α j,
      (∏ j, w j (x j)) * ψ ((fun j => L j (x j)) - t)‖ ≤ M := by
  have hK : IsCompact (tsupport ψ) := hk
  obtain ⟨r,hr⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨C,_,hC⟩ := tensor_variation h (r+1)
  refine ⟨C * |B|,fun t => ?_⟩
  obtain ⟨S,hS,hb⟩ := hC t
  have hs (x : ∀ j, α j) (hx : x ∉ S) : ψ ((fun j => L j (x j)) - t) = 0 := by
    by_contra hn
    refine hx (hS x (fun j => ?_))
    have hj : ‖L j (x j) - t j‖ ≤ r :=
      (norm_le_pi_norm ((fun i => L i (x i)) - t) j).trans (hr _ (subset_closure hn))
    rw [Real.norm_eq_abs] at hj
    exact Ioo_subset_Ioc_self (abs_lt.mp (hj.trans_lt (lt_add_one _)))
  rw [tsum_eq_sum (s := S) (fun x hx => by rw [hs x hx,mul_zero])]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hb (abs_nonneg B)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hz : ψ ((fun j => L j (x j)) - t) = 0
  · rw [hz,norm_zero]
    exact abs_nonneg _
  exact (hB _ (subset_closure hz)).trans (le_abs_self B)

theorem exists_tensor_ideal_test (h : ∀ j, IntervalBound (L j) (w j))
    (hf : ∀ j b, {i | L j i ≤ b}.Finite)
    {ψ : (I → ℝ) → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ D : (I → ℝ) →ᵇ ℂ, ∀ t, D t = ∑' x : ∀ j, α j,
      (∏ j, w j (x j)) * ψ ((fun j => L j (x j)) - t) := by
  obtain ⟨M,hM⟩ := tensor_ideal_bound h hc hk
  have hD := continuous_ideal_sum (ℓ := fun (x : ∀ k, α k) j => L j (x j))
    (finite_tensor_sublevels hf) hc hk (fun x => ∏ j, w j (x j))
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hD M hM,fun t => rfl⟩

end Manin
