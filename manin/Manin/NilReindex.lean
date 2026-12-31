import Manin.NilCompact
import Manin.NilSandwich

/-! End of §6. Passing from compact representatives to all translates. -/
namespace Manin
open Set Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] {Γ : Subgroup G}

theorem nil_uniform_of_joint [LocallyCompactSpace G] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {p : G → X} (hp : IsOpenMap p) (hs : Function.Surjective p)
    (hf : ∀ g g', p g = p g' → ∃ γ : Γ, γ • g = g')
    {F : ℝ → G → ℂ} {c : ℂ}
    (hinv : ∀ B (γ : Γ) k, F B (γ • k) = F B k)
    (ht : ∀ k, Tendsto (fun z : ℝ × G => F z.1 z.2) (atTop ×ˢ 𝓝 k) (𝓝 c)) :
    TendstoUniformly F (fun _ => c) atTop := by
  obtain ⟨L,hL,hcover⟩ := exists_nil_compact_cover hp hs
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have h : ∀ᶠ B in atTop, ∀ k ∈ L, dist c (F B k) < ε := by
    have hh : ∀ᶠ z : ℝ × G in atTop ×ˢ 𝓝ˢ L, dist c (F z.1 z.2) < ε := by
      rw [hL.prod_nhdsSet_eq_biSup]
      simp only [eventually_iSup]
      intro k _
      filter_upwards [Metric.tendsto_nhds.mp (ht k) ε hε] with z hz
      exact (dist_comm _ _).trans_lt hz
    exact hh.curry.mono fun _ h => h.self_of_nhdsSet
  filter_upwards [h] with B hB g
  obtain ⟨k,hk,he⟩ : p g ∈ p '' L := hcover.symm ▸ mem_univ _
  obtain ⟨γ,rfl⟩ := hf k g he
  rw [hinv]
  exact hB k hk

variable {A V : Type*} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {u : G → V} {ξ : G → A}
    (H : GroupHeight D κ u ξ)

theorem nil_shift_sum (B : ℝ) (γ : Γ) (k : G) (f : G → ℂ) :
    (∑ x ∈ (nilShift D κ u ξ H (γ • k)).window B, f ((x : G) * (γ • k))) =
      ∑ x ∈ (nilShift D κ u ξ H k).window B, f ((x : G) * k) := by
  refine Finset.sum_equiv (Equiv.mulRight γ) ?_ ?_
  · intro x
    change x ∈ (nilShift D κ u ξ H ((γ : G) * k)).window B ↔
      x * γ ∈ (nilShift D κ u ξ H k).window B
    rw [CountingData.mem_window, CountingData.mem_window, nilShift_height, nilShift_height,
      Subgroup.coe_mul, mul_assoc]
  · intro x _
    change f ((x : G) * ((γ : G) * k)) = f (((x * γ : Γ) : G) * k)
    rw [Subgroup.coe_mul, mul_assoc]

theorem nil_angular_invariant (φ : A → ℂ) (ψ : V → ℂ) (B : ℝ) (γ : Γ) (k : G) :
    nilAngular (nilShift D κ u ξ H (γ • k)) φ ψ B =
      nilAngular (nilShift D κ u ξ H k) φ ψ B := by
  unfold nilAngular
  exact congrArg (fun z : ℂ => z / (scale D.b B : ℂ))
    (nil_shift_sum H B γ k (fun x => φ (ξ x) * ψ ((Real.log B)⁻¹ • u x)))

end Manin
