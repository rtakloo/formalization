import Manin.NilSmoothShift
import Manin.NilSmoothError
import Manin.NilSmoothFixed
import Manin.NilAngular

/-! End of §6. The compactly supported height weight is defined on the
positive ray. The limit includes its integral in the original coordinates. -/
namespace Manin

open Filter Set Topology MeasureTheory

variable {G A V : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [LocallyCompactSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ}
    {u : G → V} {ξ : G → A} {act : G × A → A} {φ : A → ℂ} {ψ : V → ℂ}
    {W : ℝ → ℂ} {R : ℝ}
    (H : GroupHeight D κ u ξ)
    (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g)) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hW : ContinuousOn W (Ioi 0)) (hk : HasCompactSupport (fun x : Ioi (0:ℝ) => W x))
    (hR : 0 < R) (hc : ∀ z > R, W (Real.exp z) = 0)

include H ha h1 he hφ hψ hW hk hR hc

theorem nil_smooth_joint_one (h5 : Formula5 D) (hv : VagueProducts D) (hctrl : CompactControl D) :
    Tendsto (fun p : ℝ × G => nilSmooth (nilShift D κ u ξ H p.2) φ ψ W R p.1)
      (atTop ×ˢ 𝓝 (1:G)) (𝓝 ((∫ x in Ioi 0, W x) * testConstant D φ ψ)) := by
  have ht : Tendsto (fun p : ℝ × G => nilSmooth D φ ψ W R p.1) (atTop ×ˢ 𝓝 (1:G))
      (𝓝 ((∫ x in Ioi 0, W x) * testConstant D φ ψ)) :=
    (nil_smooth_fixed hv hctrl hφ hψ hW hk hR hc).comp tendsto_fst
  have hw := windowSupport_of_compactControl hctrl
  simpa only [sub_add_cancel, zero_add] using
    (nil_smooth_error H hw h5 ha h1 he hφ hψ hW hk hR hc).add ht

theorem nil_smooth_uniform [ContinuousMul G] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {p : G → X} (hp : IsOpenMap p) (hs : Function.Surjective p)
    (hf : ∀ g g', p g = p g' → ∃ γ : Γ, γ • g = g')
    (hfix : ∀ k, Formula5 (nilShift D κ u ξ H k) ∧ VagueProducts (nilShift D κ u ξ H k) ∧
      CompactControl (nilShift D κ u ξ H k)) :
    TendstoUniformly (fun B k => nilSmooth (nilShift D κ u ξ H k) φ ψ W R B)
      (fun _ => (∫ x in Ioi 0, W x) * testConstant D φ ψ) atTop := by
  apply nil_uniform_of_joint hp hs hf (nil_smooth_invariant H φ ψ W R)
  intro k
  apply nil_joint_of_one (F := fun B g => nilSmooth (nilShift D κ u ξ H g) φ ψ W R B) k
  let a' := fun z : G × A => act (k⁻¹ * z.1 * k,z.2)
  have ha' : Continuous a' := ha.comp
    (((continuous_const.mul continuous_fst).mul continuous_const).prodMk continuous_snd)
  have h1' : ∀ y, a' (1,y) = y := by intro y; simp [a',h1]
  have he' : ∀ g h, ξ ((g*h)*k) = a' (h, ξ (g*k)) := by
    intro g h
    change _ = act (k⁻¹*h*k, ξ (g*k))
    rw [← he]
    simp [mul_assoc]
  obtain ⟨h5,hv,hctrl⟩ := hfix k
  refine (nil_smooth_joint_one (groupHeight_nilShift H k) ha' h1' he' hφ hψ hW hk hR hc h5 hv
    hctrl).congr' (Eventually.of_forall fun z => ?_)
  exact nil_smooth_mul H k z.2 z.1 φ ψ W R

end Manin
