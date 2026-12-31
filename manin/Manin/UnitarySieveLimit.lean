import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-! §19. Pass from finite sieves to all primes using a summable uniform
bound for the cost of each omitted condition. -/

namespace Manin
open Filter Topology
open scoped Classical

/-- A finite population needs only finitely many witnesses of failure.
In particular, the omitted index set need not be countable. -/
theorem unitary_sieve_cover {β γ : Type} (B : Finset γ) (bad : β → γ → Prop) (T : Finset β) :
    ∃ D : Finset β, Disjoint T D ∧ ∀ J ∈ B, (∃ p, p ∉ T ∧ bad p J) →
      ∃ p ∈ D, bad p J := by
  let F := B.filter fun J => ∃ p, p ∉ T ∧ bad p J
  have hw (J : F) : ∃ p, p ∉ T ∧ bad p J.val := (Finset.mem_filter.mp J.property).2
  choose w h using hw
  refine ⟨F.attach.image w, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro p hp hd
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hd
    exact (h J).1 hp
  · intro J hj hb
    let y : F := ⟨J, Finset.mem_filter.mpr ⟨hj, hb⟩⟩
    exact ⟨w y, Finset.mem_image_of_mem w (Finset.mem_attach F y), (h y).2⟩

/-- A single cutoff controls both the product and every finite error
tail. The population and the finite set of witnesses can depend on x. -/
theorem unitary_sieve_limit {α β : Type} {l : Filter α}
    {f : α → ℝ} {g : Finset β → α → ℝ} {A W : ℝ} {w h : β → ℝ}
    (hn : ∀ p, 0 ≤ h p) (hh : Summable h) (hw : HasProd w W)
    (hg : ∀ T : Finset β, Tendsto (g T) l (𝓝 (A * ∏ p ∈ T, w p)))
    (err : ∀ᶠ x in l, ∀ T : Finset β, ∃ D : Finset β, Disjoint T D ∧
      |g T x - f x| ≤ ∑ p ∈ D, h p) :
    Tendsto f l (𝓝 (A * W)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε / 3 := by linarith
  obtain ⟨S, hs⟩ := summable_iff_vanishing_norm.mp hh _ he'
  change Tendsto (fun T : Finset β => ∏ p ∈ T, w p) atTop (𝓝 W) at hw
  obtain ⟨T, ht, hp⟩ := ((eventually_ge_atTop S).and
    ((Metric.tendsto_nhds.mp (hw.const_mul A)) _ he')).exists
  filter_upwards [err, (Metric.tendsto_nhds.mp (hg T)) _ he'] with x hx hg'
  obtain ⟨D, hd, hd'⟩ := hx T
  have htail := hs D (hd.symm.mono_right ht)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => hn i))] at htail
  have hf : dist (f x) (g T x) < ε / 3 := by
    rw [dist_comm, Real.dist_eq]
    exact hd'.trans_lt htail
  refine (dist_triangle4 (f x) (g T x) (A * ∏ p ∈ T, w p) (A * W)).trans_lt ?_
  linarith only [hf, hg', hp]

end Manin
