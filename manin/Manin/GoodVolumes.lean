import Manin.CylinderAction
import Manin.TensorTest
import Manin.EulerWindow

/-! §3, Lemma 3.3. Combine regularization with the full tensor limit
and geometric expansion before introducing exceptional places. -/

namespace Manin

open Filter MeasureTheory Topology Set
open scoped BoundedContinuousFunction

theorem exists_reflected_test {W : Type*} [NormedAddCommGroup W]
    {ψ : W → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ F : W →ᵇ ℂ, ∀ t, F t = ψ (-t) := by
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport ψ) from hk).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => ψ (-t))
    (hc.comp continuous_neg) |M| (fun t => ?_),fun t => rfl⟩
  change ‖ψ (-t)‖ ≤ |M|
  by_cases h : ψ (-t) = 0
  · rw [h,norm_zero]
    exact abs_nonneg _
  exact (hM _ (subset_closure h)).trans (le_abs_self M)

variable {I : Type*} [Fintype I] {α : I → Type*} {L : ∀ j, α j → ℝ}
    {weight : ∀ j, α j → ℂ} {ρ : I → ℂ}
    {a : ℕ → ℝ} {m : ℕ → ℕ} {w : ℕ → ℕ → I → ℝ} {z : ℕ → ℕ → ℂ}
    {A : ℕ → (((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ))}

/-- Diagonal integer thresholds are cofinal even for the empty family. -/
theorem center_countably_generated (I : Type*) [Fintype I] :
    (atTop : Filter (I → ℝ)).IsCountablyGenerated := by
  have h : (atTop : Filter (I → ℝ)).HasCountableBasis (fun _ : ℕ => True)
      (fun n => Ici (fun _ => (n : ℝ))) := by
    refine ⟨atTop_basis.to_hasBasis ?_ ?_,to_countable _⟩
    · intro x _
      obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
      refine ⟨n,trivial,Ici_subset_Ici.mpr ?_⟩
      intro i
      refine (le_abs_self (x i)).trans ?_
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans hn.le
    · exact fun n _ => ⟨_,trivial,Subset.rfl⟩
  exact h.isCountablyGenerated

theorem finiteVolumeLimit_of_euler (h : GoodFactors A m w z)
    (hp : ∀ v, 0 < a v) (hs : Summable fun v => ‖a v - 1‖)
    (he : EulerIndexing (fun (x : ∀ j, α j) j => L j (x j))
      (fun x => ∏ j, weight j (x j)) m w z)
    (hf : ∀ j b, {i | L j i ≤ b}.Finite) (hb : ∀ j, IntervalBound (L j) (weight j))
    (ha : ∀ j (ψ : ℝ → ℂ), Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t : ℝ => ∑' i, weight j i * ψ (L j i - t))
        atTop (𝓝 (ρ j * ∫ s, ψ s))) :
    ∃ b : ℂ, Tendsto (fun n => ∏ v ∈ Finset.range n,
        (A v 1 0 * ∏ i ∈ Finset.range (m v), (1 - z v i))) atTop (𝓝 b) ∧
      FiniteVolumeLimit a A volume (b * ∏ j, ρ j) := by
  letI := center_countably_generated I
  obtain ⟨R,hR,hm,ht⟩ := exists_good_operator h hp hs
  refine ⟨R 1 0,hm,fun ψ hc hk => ?_⟩
  obtain ⟨F,hF⟩ := exists_reflected_test hc hk
  obtain ⟨D,hD,hd⟩ := exists_tensor_limit hf hb ha hc hk
  refine ⟨F,R D,hF,fun t => ht F D t ?_,?_⟩
  · filter_upwards [eventually_inverse_eq_ideal he h.2.2.2.1
      (finite_tensor_sublevels hf) hk hF t] with n hn s hs'
    exact (hn s hs').trans (hD s).symm
  · rw [mul_assoc]
    exact hR.2 D _ hd

end Manin
