import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Support

/-! §4, p. 31. Uniform approximation on the contributing terms for fixed v,
and a single compact domain for the transverse integrals for every B ≥ 2.
The argument also works when the transverse space is zero-dimensional. -/

namespace Manin

open Filter Set Topology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The chart displacement stays in the compact product of the two supports.
Multiplying this displacement by 1 / log B makes the error small uniformly
in all contributing height vectors, for a fixed transverse coordinate v. -/
theorem eventually_close_on_bump (e : V ≃L[ℝ] (W × ℝ)) {ψ : V → ℂ}
    {ρ : W → ℝ} {q : ℝ → ℝ} (hψ : Continuous ψ) (hρ : HasCompactSupport ρ)
    (hq : HasCompactSupport q) (v : W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ t : V, ρ ((e t).1 - Real.log B • v) ≠ 0 →
      q ((e t).2 - Real.log B) ≠ 0 →
      ‖ψ ((Real.log B)⁻¹ • t) - ψ (e.symm (v,1))‖ < ε := by
  have hK : IsCompact (tsupport ρ ×ˢ tsupport q) :=
    (show IsCompact (tsupport ρ) from hρ).prod hq
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, ∀ y ∈ tsupport ρ ×ˢ tsupport q,
      ‖ψ (e.symm ((v,1) + r • y)) - ψ (e.symm (v,1))‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have hc : Continuous (fun p : ℝ × (W × ℝ) =>
        ‖ψ (e.symm ((v,1) + p.1 • p.2)) - ψ (e.symm (v,1))‖) :=
      ((hψ.comp (e.symm.continuous.comp
        (continuous_const.add (continuous_fst.smul continuous_snd)))).sub continuous_const).norm
    exact (hc.tendsto (0,y)).eventually (gt_mem_nhds (by simp [hε]))
  have hi : Tendsto (fun B : ℝ => (Real.log B)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  filter_upwards [hi.eventually hnear, eventually_gt_atTop (1 : ℝ)] with B hb hB t h₁ h₂
  have hy : e t - Real.log B • (v, (1 : ℝ)) ∈ tsupport ρ ×ˢ tsupport q := by
    refine ⟨subset_closure (show (e t).1 - Real.log B • v ∈ Function.support ρ from h₁), ?_⟩
    simpa only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, mul_one] using
      (show (e t).2 - Real.log B ∈ tsupport q from
        subset_closure (show _ ∈ Function.support q from h₂))
  have hshift := hb _ hy
  rw [smul_sub, inv_smul_smul₀ (Real.log_pos hB).ne', add_sub_cancel,
    ← map_smul, e.symm_apply_apply] at hshift
  exact hshift

/-- A compact domain contains the contributions of the scaled tests and
of their limiting values. Compactness is preserved by the continuous map
(u,r,y) ↦ (e u).1 − r • y with 0 ≤ r ≤ 1 / log 2. -/
theorem exists_bump_compact (e : V ≃L[ℝ] (W × ℝ)) {ψ : V → ℂ}
    {ρ : W → ℝ} (hψ : HasCompactSupport ψ) (hρ : HasCompactSupport ρ) :
    ∃ K : Set W, IsCompact K ∧ (∀ v, ψ (e.symm (v,1)) ≠ 0 → v ∈ K) ∧
      ∀ B : ℝ, 2 ≤ B → ∀ t : V, ∀ v : W, ψ ((Real.log B)⁻¹ • t) ≠ 0 →
        ρ ((e t).1 - Real.log B • v) ≠ 0 → v ∈ K := by
  let F := fun p : V × ℝ × W => (e p.1).1 - p.2.1 • p.2.2
  have hF : Continuous F :=
    (e.continuous.comp continuous_fst).fst.sub
      (continuous_snd.fst.smul continuous_snd.snd)
  have hψc : IsCompact (tsupport ψ) := hψ
  have hr : IsCompact (Icc 0 (Real.log 2)⁻¹ ×ˢ tsupport ρ) := isCompact_Icc.prod hρ
  refine ⟨_, (hψc.image e.continuous.fst).union ((hψc.prod hr).image hF), ?_, ?_⟩
  · intro v hv
    left
    exact ⟨e.symm (v,1), subset_closure (show _ ∈ Function.support ψ from hv), by simp⟩
  intro B hB t v ht hv
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num) hB
  have hpos := h₂.trans_le hlog
  right
  refine ⟨((Real.log B)⁻¹ • t, (Real.log B)⁻¹, (e t).1 - Real.log B • v),
    ⟨subset_closure (show _ ∈ Function.support ψ from ht),
      ⟨(inv_pos.mpr hpos).le, inv_anti₀ h₂ hlog⟩,
      subset_closure (show _ ∈ Function.support ρ from hv)⟩, ?_⟩
  simp only [F, map_smul, Prod.smul_fst, smul_sub, inv_smul_smul₀ hpos.ne', sub_sub_cancel]

end Manin
