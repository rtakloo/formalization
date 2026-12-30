import Manin.RegularLimits
import Manin.RegularProduct
import Manin.LocalCancel

/-! §3. Apply the uniform first-order cancellation estimate to a sequence
of local factors on functions of the translation center. -/

namespace Manin

open Filter Topology
open scoped BoundedContinuousFunction

variable {W : Type*} [TopologicalSpace W] [Preorder W] [Zero W]

theorem preservesBoxLimit_sub {A B : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} (hA : PreservesBoxLimit A) (hB : PreservesBoxLimit B) :
    PreservesBoxLimit (A - B) := by
  refine ⟨fun w => congrArg₂ (· - ·) (hA.1 w) (hB.1 w), ?_⟩
  intro F z h
  change Tendsto (fun w => A F w - B F w) atTop (𝓝 ((A 1 0 - B 1 0) * z))
  rw [sub_mul]
  exact (hA.2 F z h).sub (hB.2 F z h)

theorem preservesBoxLimit_theta {T : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {m : ℕ}
    (hT : ∀ i < m, PreservesBoxLimit (T i)) :
    PreservesBoxLimit (localTheta T m) ∧
      localTheta T m 1 0 = ∏ i ∈ Finset.range m, (1 - T i 1 0) := by
  induction m with
  | zero =>
    rw [localTheta, Finset.range_zero, Finset.prod_empty]
    exact ⟨preservesBoxLimit_id W, rfl⟩
  | succ m ih =>
    obtain ⟨hp,he⟩ := ih fun i hi => hT i (Nat.lt_succ_of_lt hi)
    have hd : PreservesBoxLimit (1 - T m) :=
      preservesBoxLimit_sub (preservesBoxLimit_id W) (hT m m.lt_succ_self)
    rw [localTheta, Finset.prod_range_succ]
    refine ⟨preservesBoxLimit_comp hd hp, ?_⟩
    change ((1 - T m).comp (localTheta T m)) 1 0 = _
    rw [boxMass_comp _ hp.1, he, mul_comm]
    rfl

theorem regularProduct_properties {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} (hA : ∀ n, PreservesBoxLimit (A n)) (n : ℕ) :
    PreservesBoxLimit (regularProduct A n) ∧
    regularProduct A n 1 0 = ∏ k ∈ Finset.range n, A k 1 0 := by
  induction n with
  | zero =>
    rw [regularProduct, Finset.range_zero, Finset.prod_empty]
    exact ⟨preservesBoxLimit_id W, rfl⟩
  | succ n ih =>
    rw [regularProduct, Finset.prod_range_succ]
    exact ⟨preservesBoxLimit_comp ih.1 (hA n), by rw [boxMass_comp _ (hA n).1, ih.2]⟩

theorem exists_regular_limit {A : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))}
    (hA : ∀ n, PreservesBoxLimit (A n)) (hS : Summable (fun n => ‖A n - 1‖)) :
    ∃ R : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)), Tendsto (regularProduct A) atTop (𝓝 R) ∧ PreservesBoxLimit R ∧
      Tendsto (fun n => ∏ k ∈ Finset.range n, A k 1 0) atTop (𝓝 (R 1 0)) := by
  obtain ⟨R,ht,_⟩ := tendsto_regularProduct (A := A) hS
  refine ⟨R,ht,(isClosed_preservesBoxLimit W).mem_of_tendsto ht
    (Eventually.of_forall fun n => (regularProduct_properties hA n).1),?_⟩
  have hc : Continuous (fun A : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) => A 1 0) :=
    BoundedContinuousFunction.continuous_eval_const.comp
      (continuous_id.clm_apply continuous_const)
  exact (hc.continuousAt.tendsto.comp ht).congr'
    (Eventually.of_forall fun n => (regularProduct_properties hA n).2)

variable {E : Type*} [NormedRing E]

theorem summable_regular_errors {A : ℕ → E} {T L : ℕ → ℕ → E}
    {m : ℕ → ℕ} {N : ℕ} {r δ : ℕ → ℝ}
    (hm : ∀ v, m v ≤ N) (hr : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (hT : ∀ v i, i < m v → ‖T v i‖ ≤ r v) (hL : ∀ v i, i < m v → ‖L v i‖ ≤ r v)
    (hTL : ∀ v i, i < m v → ‖T v i - L v i‖ ≤ r v ^ 2)
    (he : ∀ v, ‖A v - (1 + ∑ i ∈ Finset.range (m v), L v i)‖ ≤ δ v)
    (hs : Summable fun v => δ v + r v ^ 2) :
    Summable (fun v => ‖A v * localTheta (T v) (m v) - 1‖) := by
  refine Summable.of_nonneg_of_le (fun v => norm_nonneg _) (fun v => ?_)
    (hs.mul_left (2 ^ N * ((N : ℝ) + 1)))
  simpa only [add_sub_cancel] using norm_local_cancel_uniform (hm v) (hr v) (hr1 v)
    (hT v) (hL v) (hTL v) (he v)

end Manin
