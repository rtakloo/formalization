import Manin.NilBoxMass
import Manin.NilVariation
import Manin.NilRatios
import Manin.NilCompact

/-! Corollary 6.4. For the uniform bound, work with one compact set of
representatives. A fixed enlargement then suffices in the box estimate of §4. -/
namespace Manin
open Filter Set Topology

variable {G X A V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {u : G → V} {ξ : G → A}
    {φ : A → ℂ} {ψ : V → ℂ} {act : G × A → A} {p : G → X}
    {P : V → X → ℂ}

theorem nil_group_equicontinuous (H : GroupHeight D κ u ξ)
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (hp : IsOpenMap p) (hs : Function.Surjective p)
    (ha : Continuous act) (h1 : ∀ y, act (1,y) = y)
    (he : ∀ g h, ξ (g*h) = act (h, ξ g))
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (ht : ∀ t g, HasSum (fun γ : Γ => groupWeight κ u ξ φ ψ t ((γ : G) * g)) (P t (p g))) :
    Equicontinuous P := by
  obtain ⟨r,hvar⟩ := nil_groupWeight_variation H ha h1 he hφ hψ hk
  obtain ⟨L,hL,hcov⟩ := exists_nil_compact_cover hp hs
  have hr (x : X) : ∃ k ∈ L, p k = x := by
    change x ∈ p '' L
    simp [hcov]
  choose k hkL hpk using hr
  obtain ⟨B,hB⟩ := nil_box_compact H hb hL r
  choose b hle hsum using fun t x => hB t (k x) (hkL x)
  refine nil_equicontinuous_of_variation (fun x h => p (k x * h))
    (fun x => by simp [hpk]) (fun x => hp.comp (isOpenMap_mul_left (k x)))
    (A := b) ⟨B,hle⟩ ?_
  intro ε hε
  filter_upwards [hvar ε hε] with h hh t x
  have hdiff := (ht t (k x * h)).sub (ht t (k x))
  rw [hpk] at hdiff
  refine hdiff.norm_le_of_bounded ((hsum t x).mul_left ε) ?_
  intro γ
  simpa only [nilBoxTerm, mul_assoc] using hh t ((γ : G) * k x)

end Manin
