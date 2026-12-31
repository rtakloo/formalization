import Manin.NilRatios
import Manin.BoxTail

/-! Section 6. Uniform variation of the angular test at the identity,
on the enlarged height window used for both sides of a moving cutoff. -/

namespace Manin

open Filter Set Topology

variable {A V : Type*} [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V]

/-- Renormalizing the larger window at the original height B expands
the compact support set by a scalar between zero and two as soon as log B ≥ R. -/
theorem nil_angular_compact {P : Type*} {D : CountingData P A V} (hw : WindowSupport D)
    {R : ℝ} (hR : 0 < R) :
    ∃ W : Set V, IsCompact W ∧ ∀ᶠ B : ℝ in atTop, ∀ x ∈ D.window (Real.exp R * B),
      (Real.log B)⁻¹ • D.multiheight x ∈ W := by
  obtain ⟨W, hW, hmem⟩ := hw
  let F : ℝ × V → V := fun p => p.1 • p.2
  have hF : Continuous F := continuous_fst.smul continuous_snd
  refine ⟨F '' (Icc 0 2 ×ˢ W), (isCompact_Icc.prod hW).image hF, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop R]
    with B hB hlog x hx
  have hB' : 0 < B := by linarith
  have hL : 2 ≤ Real.exp R * B :=
    hB.trans (le_mul_of_one_le_left hB'.le (Real.one_le_exp hR.le))
  have hl : 0 < Real.log B := hR.trans_le hlog
  have hL' : 0 < Real.log (Real.exp R * B) := Real.log_pos (by linarith)
  refine ⟨(Real.log (Real.exp R * B) / Real.log B,
    (Real.log (Real.exp R * B))⁻¹ • D.multiheight x),
    ⟨⟨(div_pos hL' hl).le, (div_le_iff₀ hl).mpr ?_⟩, hmem _ hL _ hx⟩, ?_⟩
  · rw [Real.log_mul (Real.exp_pos _).ne' hB'.ne', Real.log_exp]
    linarith
  · dsimp only [F]
    rw [smul_smul, div_eq_mul_inv, mul_comm (Real.log (Real.exp R * B)), mul_assoc,
      mul_inv_cancel₀ hL'.ne', mul_one]

variable [TopologicalSpace A] [CompactSpace A] {φ : A → ℂ} {ψ : V → ℂ}

theorem nil_angular_bound {P : Type*} {D : CountingData P A V} (hw : WindowSupport D)
    (hφ : Continuous φ) (hψ : Continuous ψ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℝ in atTop, ∀ x ∈ D.window (Real.exp R * B),
      ‖φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x)‖ ≤ C := by
  obtain ⟨W, hW, hmem⟩ := nil_angular_compact hw hR
  obtain ⟨C, hC⟩ := (isCompact_univ.prod hW).exists_bound_of_continuousOn
    ((hφ.comp continuous_fst).mul (hψ.comp continuous_snd)).continuousOn
  refine ⟨|C|, abs_nonneg _, ?_⟩
  filter_upwards [hmem] with B hB x hx
  exact (hC (D.adelic x, _) ⟨mem_univ _, hB x hx⟩).trans (le_abs_self _)

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ}
    {u : G → V} {ξ : G → A} {act : G × A → A}
    (H : GroupHeight D κ u ξ) (hw : WindowSupport D)
    (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g)) (hφ : Continuous φ) (hψ : Continuous ψ)

include H hw ha h1 he hφ hψ

/-- The metric displacement is multiplied by the reciprocal logarithm.
The argument only requires compactness of the unshifted normalized heights. -/
theorem nil_angular_variation {R : ℝ} (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝 (1 : G), ∀ x ∈ D.window (Real.exp R * p.1),
      ‖φ (ξ ((x:G)*p.2)) * ψ ((Real.log p.1)⁻¹ • u ((x:G)*p.2)) -
        φ (D.adelic x) * ψ ((Real.log p.1)⁻¹ • D.multiheight x)‖ ≤ ε := by
  obtain ⟨W, hW, hmem⟩ := nil_angular_compact hw hR
  obtain ⟨L, hL, hn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨F, hf, _, hd⟩ := displacement_of_ratios H.ratios hL
  have hc : Continuous (fun r : (G × ℝ) × A × V =>
      ‖φ (act (r.1.1, r.2.1)) * ψ (r.1.2 • F (r.1.1,r.2.1) + r.2.2) -
        φ r.2.1 * ψ r.2.2‖) := by
    have hp : Continuous (fun r : (G × ℝ) × A × V => (r.1.1, r.2.1)) :=
      continuous_fst.fst.prodMk continuous_snd.fst
    exact (((hφ.comp (ha.comp hp)).mul (hψ.comp
      ((continuous_fst.snd.smul (hf.comp hp)).add continuous_snd.snd))).sub
      ((hφ.comp continuous_snd.fst).mul (hψ.comp continuous_snd.snd))).norm
  have hv : ∀ᶠ r in 𝓝 ((1 : G), (0 : ℝ)), ∀ a ∈ (univ : Set A) ×ˢ W,
      ‖φ (act (r.1,a.1)) * ψ (r.2 • F (r.1,a.1) + a.2) - φ a.1 * ψ a.2‖ < ε := by
    apply (isCompact_univ.prod hW).eventually_forall_of_forall_eventually
    intro a _
    exact (hc.tendsto ((1,0),a)).eventually (gt_mem_nhds (by simp [h1,hε]))
  have ht : Tendsto (fun p : ℝ × G => (p.2, (Real.log p.1)⁻¹))
      (atTop ×ˢ 𝓝 (1 : G)) (𝓝 (1,0)) :=
    tendsto_snd.prodMk_nhds ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).comp tendsto_fst)
  filter_upwards [ht.eventually hv, tendsto_fst.eventually hmem,
    tendsto_snd.eventually (show ∀ᶠ h in 𝓝 (1 : G), h ∈ L from hn)] with p hvar hB hp x hx
  have hx' := hd p.2 hp 1 x
  simp only [one_mul, mul_one, H.rational, H.adelic] at hx'
  have h := hvar (D.adelic x, (Real.log p.1)⁻¹ • D.multiheight x) ⟨mem_univ _, hB x hx⟩
  dsimp only at h
  rw [← hx', ← smul_add, sub_add_cancel] at h
  rw [he, H.adelic]
  exact h.le

theorem nil_angular_common_bound {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝 (1 : G),
      ∀ x ∈ D.window (Real.exp R * p.1),
        ‖φ (ξ ((x:G)*p.2)) * ψ ((Real.log p.1)⁻¹ • u ((x:G)*p.2))‖ ≤ C ∧
        ‖φ (D.adelic x) * ψ ((Real.log p.1)⁻¹ • D.multiheight x)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := nil_angular_bound hw hφ hψ hR
  refine ⟨1 + C, add_nonneg zero_le_one hC, ?_⟩
  filter_upwards [nil_angular_variation H hw ha h1 he hφ hψ hR 1 zero_lt_one,
    tendsto_fst.eventually hb] with p hp hB x hx
  exact ⟨((sub_le_iff_le_add).mp ((norm_sub_norm_le _ _).trans (hp x hx))).trans (add_le_add le_rfl (hB x hx)),
    (hB x hx).trans (le_add_of_nonneg_left zero_le_one)⟩

end Manin
