import Manin.NilJoint
import Manin.NilReindex

/-! End of §6. Angular counting uniform over all right translates. -/
namespace Manin
open Filter Set Topology MeasureTheory

variable {G A V : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [ContinuousMul G] [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ}
    {u : G → V} {ξ : G → A} {act : G × A → A} {φ : A → ℂ} {ψ : V → ℂ}
    (H : GroupHeight D κ u ξ)
    (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g)) (hφ : Continuous φ) (hψ : Continuous ψ)

omit [LocallyCompactSpace G] in
theorem nil_joint_of_one {F : ℝ → G → ℂ} {c : ℂ} (k : G)
    (ht : Tendsto (fun z : ℝ × G => F z.1 (z.2*k)) (atTop ×ˢ 𝓝 (1 : G)) (𝓝 c)) :
    Tendsto (fun z : ℝ × G => F z.1 z.2) (atTop ×ˢ 𝓝 k) (𝓝 c) := by
  have hm : Tendsto (fun h : G => h * k⁻¹) (𝓝 k) (𝓝 (1 : G)) := by
    simpa only [id_eq, mul_inv_cancel] using
      (continuous_id.mul (continuous_const (y := k⁻¹))).tendsto k
  have hm' : Tendsto (fun z : ℝ × G => (z.1,z.2*k⁻¹)) (atTop ×ˢ 𝓝 k)
      (atTop ×ˢ 𝓝 (1 : G)) := tendsto_fst.prodMk (hm.comp tendsto_snd)
  refine (ht.comp hm').congr' (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, inv_mul_cancel_right]

include H ha h1 he hφ hψ in
theorem nil_angular_uniform {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {p : G → X} (hp : IsOpenMap p) (hs : Function.Surjective p)
    (hf : ∀ g g', p g = p g' → ∃ γ : Γ, γ • g = g')
    (hfix : ∀ k, Formula5 (nilShift D κ u ξ H k) ∧ WindowSupport (nilShift D κ u ξ H k)) :
    TendstoUniformly (fun B k => nilAngular (nilShift D κ u ξ H k) φ ψ B)
      (fun _ => (D.beta : ℂ) * (∫ a, φ a ∂D.omega) * (∫ v, ψ v ∂D.sigma)) atTop := by
  apply nil_uniform_of_joint hp hs hf (nil_angular_invariant H φ ψ)
  intro k
  apply nil_joint_of_one (F := fun B g => nilAngular (nilShift D κ u ξ H g) φ ψ B) k
  let a' := fun z : G × A => act (k⁻¹ * z.1 * k,z.2)
  have ha' : Continuous a' := ha.comp
    (((continuous_const.mul continuous_fst).mul continuous_const).prodMk continuous_snd)
  have h1' : ∀ y, a' (1,y) = y := by intro y; simp [a',h1]
  have he' : ∀ g h, ξ ((g*h)*k) = a' (h, ξ (g*k)) := by
    intro g h
    change _ = act (k⁻¹*h*k, ξ (g*k))
    rw [← he]
    simp [mul_assoc]
  obtain ⟨h5,hw⟩ := hfix k
  refine (nil_angular_joint_one (groupHeight_nilShift H k) hw h5 ha' h1' he' hφ hψ).congr'
    (Eventually.of_forall fun z => ?_)
  exact nilShift_angular_mul H k z.2 z.1 φ ψ

end Manin
