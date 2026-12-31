import Manin.NilScaling
import Manin.NilFinite
import Manin.NilSandwich
import Manin.NilAngularVariation

/-! End of §6. Joint convergence as the height tends to infinity and the
translate approaches the identity. Only the fixed translate needs (5). -/

namespace Manin

open Filter Topology
open scoped Classical

variable {G A V : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ}
    {u : G → V} {ξ : G → A} {act : G × A → A} {φ : A → ℂ} {ψ : V → ℂ}
    (H : GroupHeight D κ u ξ) (hw : WindowSupport D) (h5 : Formula5 D)
    (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g)) (hφ : Continuous φ) (hψ : Continuous ψ)

include H hw h5 ha h1 he hφ hψ

theorem nil_angular_error :
    Tendsto (fun p : ℝ × G =>
      nilAngular (nilShift D κ u ξ H p.2) φ ψ p.1 - nilAngular D φ ψ p.1)
      (atTop ×ˢ 𝓝 (1 : G)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,hC,hbd⟩ := nil_angular_bound hw hφ hψ zero_lt_one
  let K := |D.alpha * D.beta * D.tau * Real.exp 1| + 1
  have hK : 0 < K := by unfold K; positivity
  have hB := (normalizedCount_mul_of_formula5 h5 (Real.exp_pos 1)).eventually
    (gt_mem_nhds (show D.alpha * D.beta * D.tau * Real.exp 1 < K from
      (le_abs_self _).trans_lt (lt_add_one _)))
  let η := ε / 2 / K
  have hη : 0 < η := div_pos (half_pos hε) hK
  have hC' : 0 < 2 * C + 1 := by positivity
  obtain ⟨δ,hδ,hd⟩ := exists_small_shell_of_formula5 h5 (div_pos (half_pos hε) hC')
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (1 : ℝ)),
    tendsto_fst.eventually hbd, tendsto_fst.eventually hB, tendsto_fst.eventually hd,
    tendsto_snd.eventually (nilShift_window_sandwich H hδ),
    tendsto_snd.eventually (nilShift_window_sandwich H zero_lt_one),
    nil_angular_variation H hw ha h1 he hφ hψ zero_lt_one η hη] with p hp hb hcount hshell hws hwe hv
  have hpos : 0 < p.1 := zero_lt_one.trans hp
  have hm {a b : ℝ} (hab : a ≤ b) : D.window a ⊆ D.window b := by
    intro x hx
    rw [D.mem_window] at hx ⊢
    exact hx.trans hab
  have hu (a : ℝ) (ha' : 0 < a) : D.window p.1 ⊆ D.window (Real.exp a * p.1) :=
    hm (le_mul_of_one_le_left hpos.le (Real.one_le_exp ha'.le))
  have hl : D.window (Real.exp (-δ) * p.1) ⊆ D.window p.1 :=
    hm (mul_le_of_le_one_left hpos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ.le)))
  rw [dist_zero_right]
  refine lt_of_le_of_lt (nil_angular_finite hη.le hC (scale_pos D.b hp)
    (hws p.1).1 hl (hws p.1).2 (hu δ hδ) (hwe p.1).2 (hu 1 zero_lt_one) hv hb) ?_
  have hleft := mul_lt_mul_of_pos_right hcount hη
  rw [show K * η = ε / 2 by unfold η; field_simp; ring] at hleft
  have hright := (lt_div_iff₀ hC').mp hshell
  have haux {n : ℕ} (h : (n : ℝ) / scale D.b p.1 * (2 * C + 1) < ε / 2) :
      (n : ℝ) / scale D.b p.1 * (2 * C) < ε / 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (div_nonneg (Nat.cast_nonneg _) (scale_pos _ hp).le)).trans_lt h
  have hr := haux hright
  exact (add_lt_add hleft hr).trans_eq (add_halves ε)

theorem nil_angular_joint_one :
    Tendsto (fun p : ℝ × G => nilAngular (nilShift D κ u ξ H p.2) φ ψ p.1)
      (atTop ×ˢ 𝓝 (1 : G))
      (𝓝 ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * (∫ v, ψ v ∂D.sigma))) := by
  have ht : Tendsto (fun p : ℝ × G => nilAngular D φ ψ p.1) (atTop ×ˢ 𝓝 (1 : G))
      (𝓝 ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * (∫ v, ψ v ∂D.sigma))) :=
    (h5 φ ψ hφ hψ).comp tendsto_fst
  simpa only [sub_add_cancel, zero_add] using
    (nil_angular_error H hw h5 ha h1 he hφ hψ).add ht

end Manin
