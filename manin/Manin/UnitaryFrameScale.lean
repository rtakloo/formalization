import Manin.UnitaryLists
import Manin.UnitaryMesh

namespace Manin
open Real Filter Topology
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {F : Finset ℕ} {N : ℕ} {block : ι → ℕ}
    (w : UnitaryFixed E F N block)

noncomputable def unitaryFrameScale (C L t : ℝ) := exp (C * (2 * (L * exp (-t))))

/-- The auxiliary frame bound in the records argument grows more slowly
than every fixed positive power of every selected scale. -/
theorem unitary_frame_scale {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (k : ℕ) (L : ℝ) (R : ι → ℝ),
      let t := s * (1+unitaryScaleBeta N/2)^k
      0 < L → UnitaryListScales w L t R → ∀ i,
        1 ≤ unitaryFrameScale C L t ∧ unitaryFrameScale C L t < (R i)^ε := by
  have hg := unitary_gamma_pos N
  have ht := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hg)
  filter_upwards [ht.eventually (eventually_gt_atTop (2*C/ε)),eventually_ge_atTop (0:ℝ)]
    with s hs hs'
  intro k L R t hl hr i
  have hc' := zero_lt_one.trans_le hc
  have hst : s ≤ t := le_mul_of_one_le_right hs'
    (one_le_pow₀ (le_add_of_nonneg_right (half_pos (unitary_beta_range N).1).le))
  have hj : unitaryBlockWidth N ≤ unitaryBlockStart N (block i) := by
    unfold unitaryBlockStart
    exact le_add_of_nonneg_right (by positivity)
  have hx := (div_lt_iff₀ he).mp (lt_of_lt_of_le
    (show 2*C/ε < exp (unitaryBlockWidth N*s) from hs)
    (exp_le_exp.mpr (mul_le_mul hj hst hs' (hg.le.trans hj))))
  have hb := (unitary_scale_bounds hl (hs'.trans hst) (unitary_list_full w hr i)).1
  have hp : 0 < R i := by obtain ⟨n,hn,_⟩ := hr i; rw [hn]; positivity
  unfold unitaryFrameScale
  refine ⟨one_le_exp_iff.mpr (by positivity),?_⟩
  rw [Real.rpow_def_of_pos hp,exp_lt_exp]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hb he.le)
  linarith only [mul_lt_mul_of_pos_left hx (mul_pos hl (exp_pos (-t)))]

theorem unitary_list_mesh {L t : ℝ} {R : ι → ℝ}
    (hr : UnitaryListScales w L t R) (i : ι) : UnitaryMeshBlock w L t i (R i) := by
  obtain ⟨j,hj,hl,hu⟩ := hr i
  exact ⟨⟨j,hj⟩,hl,hu⟩


/-- Final round of §34. The mesh and excluded set are fixed before
taking L large. Every restriction uses the full cell denominator. -/
theorem unitary_final_mesh (ht : UnitaryChebotarev)
    {κ : Type} [Fintype κ] (a b : κ → ℝ) (ha : ∀ j, 1 ≤ a j)
    (hab : ∀ j, a j < b j) (hb : ∀ j, b j ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      let t := (1-unitaryScaleBeta N)*log L
      ∀ R : ι → ℝ, UnitaryListScales w L t R → ∀ i : ι, ∀ j : κ,
        let W := unitaryWindow (unitarySplit E \ (F : Set ℕ)) (a j * R i) (b j * R i)
        W ⊆ unitaryFixedSlot w L t i ∧ UnitaryContactBounds W c (R i) ∧
        (∀ p : ℕ, unitaryContactWeight W p ≤ (2 / c) * (log (R i) / R i)) ∧
        ∀ U : Finset ℕ, U ⊆ W →
          (∑ p ∈ U, unitaryContactWeight W p) ≤ 1 ∧
          ∀ f : ℕ → ℝ, (∀ p ∈ W, 0 ≤ f p) →
            (∑ p ∈ U, unitaryContactWeight W p * f p) ≤
              2 / (W.card : ℝ) * ∑ p ∈ W, f p := by
  obtain ⟨c,hc,he⟩ := unitary_mesh_contact ht w a b ha hab hb
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with L hL hl
  intro t R hr i j
  have hx : 0 ≤ t := mul_nonneg (sub_nonneg.mpr (unitary_beta_range N).2.le) (log_nonneg hl)
  exact hL t hx le_rfl i (R i) (unitary_list_mesh w hr i) j

end Manin
