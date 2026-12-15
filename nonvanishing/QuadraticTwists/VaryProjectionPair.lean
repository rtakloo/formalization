import QuadraticTwists.VaryProjectionClip
import QuadraticTwists.SmallProductMeans
import QuadraticTwists.VariableList

/-! Theorem 20.3, simultaneous nonvanishing and the two size thresholds. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Transfer
open scoped Classical

def above (J : Instance) (h : ℝ) : Finset (Fin J.F.d) :=
  univ.filter fun i => J.scale h < ‖J.X.central i‖

theorem miss (J : ℕ → Instance) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Inputs (fun k => (J k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (hs : ∀ k, sign (J k).F (J k).D = 1)
    {j : ℕ} (hj : 0 < j) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) :
    Tendsto (fun k => (tilted (J k).F j (T.pos k)).avg (fun i =>
      if i ∈ above (J k) (h k) then 0 else |V (J k) (places j) i|)) atTop (𝓝 0) := by
  have he := (VariableList.single_row J E H F T D hw hd hs hj (places j) (places_prime j)
    (subset_refl _) (show 0 < θ by norm_num [θ]) (show θ < 1/3 by norm_num [θ])
    (fun k => h k - 1) (by
      refine tendsto_atTop.2 fun a => ?_
      filter_upwards [hh.eventually (eventually_ge_atTop (a+1))] with n hn
      linarith)).2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · refine Eventually.of_forall fun k => sum_nonneg fun i _ =>
      mul_nonneg ((tilted (J k).F j (T.pos k)).nonneg i) ?_
    dsimp only
    split <;> simp
  filter_upwards [(tendsto_log_atTop.comp (tendsto_log_atTop.comp hw)).eventually
    (eventually_gt_atTop 0)] with k hk
  have hb : (J k).scale (h k) < (J k).scale (h k-1) := by
    change 0 < log (log (K (J k))) at hk
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_)
      (Real.rpow_pos_of_pos (log_pos (weight_gt (J k))) _)
    exact mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr hk)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ ((tilted (J k).F j (T.pos k)).nonneg i)
  change (if i ∈ above (J k) (h k) then 0 else |V (J k) (places j) i|) ≤
    if (J k).scale (h k-1) ≤ ‖(J k).X.central i‖ then 0 else |V (J k) (places j) i|
  simp only [above,mem_filter,mem_univ,true_and]
  split_ifs <;> first | exact le_rfl | exact abs_nonneg _ | linarith

variable (R : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (D : Ramanujan)
    (ho : OrderedAtOne) {C : ℝ} (hH : Exceptions.Ratio.Hadamard C)
    (hs : Siegel) (sw : SW) {A : ℝ} (hA : 0 < A)
    (hk : Tendsto (fun k => K (left R k)) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((Exceptions.pairChar (R k).D₁.χ (R k).D₂.χ).conductor:ℝ) ≤
      (log (K (left R k)))^A)
include E H F D ho hH hs sw hA hk hi hj hq

theorem cross (T : Inputs (fun k => (R k).F)) (j : ℕ) (h : 0 < j) :
    let μ := fun k => tilted (R k).F j (T.pos k)
    Cov R μ (LeftV R (places j)) (RightV R (places j)) 1 ∧ ProjectedEstimates R μ (places j) := by
  have hp := places_prime j
  have hm := SmallProduct.mixed R (places j) hp H F E ho hH hs D T.pos hA
    (show 0 < θ by norm_num [θ]) (show θ < 1/3 by norm_num [θ]) hk hi hj
    (Eventually.of_forall fun k => (R k).admissible₁)
    (Eventually.of_forall fun k => (R k).admissible₂) hq
  exact ⟨clipped_mixed_on R E H F T D h (places j) hp (subset_refl _) hk hi hj hm,
    project_harmonic R E H F T D hk hi hj h (places j) hp sw hA hq (subset_refl _)⟩

theorem pair (T : Inputs (fun k => (R k).F)) :
    BothProbabilities R (fun k => (R k).simultaneous) ∧
    (∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε)) ∧
    (∀ h : ℕ → ℝ, Tendsto h atTop atTop → BothProbabilities R
      (fun k => above (left R k) (h k) ∩ above (right R k) (h k))) := by
  have hc := cross R E H F D ho hH hs sw hA hk hi hj hq T
  refine ⟨both_probabilities R T _ (pair_of_cross_estimates R E H F T D hk hi hj hc),
    fun _ he => both_probabilities R T _ (pair_size_of_cross_estimates R E H F T D he hk hi hj hc),?_⟩
  intro h hh
  apply both_probabilities R T
  apply both T
  intro j hj'
  let μ := fun k => tilted (R k).F j (T.pos k)
  have h₁ := fun k => (R k).admissible₁
  have h₂ := fun k => (R k).admissible₂
  have hd := pair_data R μ (places j) (assemble_pair R μ (places j) E hk hi hj (places_prime j)
    ⟨projection_remainder (left R) E H F T D hj' hk (Eventually.of_forall h₁) hi,
      projection_remainder (right R) E H F T D hj' hk (Eventually.of_forall h₂) hj,
      (hc j hj').1,(hc j hj').2⟩)
  exact hd.joint_size (fun k => above (left R k) (h k)) (fun k => above (right R k) (h k))
    (miss (left R) E H F T D hk hi h₁ hj' h hh)
    (miss (right R) E H F T D hk hj h₂ hj' h hh)

end QuadraticTwists.Arithmetic.Joint.VaryProjection
