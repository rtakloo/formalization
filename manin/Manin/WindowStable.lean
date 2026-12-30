import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.Compact

/-! Lemma 3.3, Step 2. Finite sublevel sets and compact support give
one finite set of indices for all centers below a fixed center. -/

namespace Manin

open Filter Set Topology

variable {I α : Type*} {ℓ : α → I → ℝ} {ψ : (I → ℝ) → ℂ}

/-- Bound each coordinate of the compact support separately. No lower
bound on the log norms is needed once the sublevel sets are finite. -/
theorem exists_lower_ideal_window (hℓ : ∀ b, {i | ℓ i ≤ b}.Finite)
    (hk : HasCompactSupport ψ) (t : I → ℝ) :
    ∃ T : Finset α, ∀ s ≤ t, ∀ i ∉ T, ψ (ℓ i - s) = 0 := by
  classical
  have hK : IsCompact (tsupport ψ) := hk
  have hcoord (j : I) : ∃ r : ℝ, ∀ x ∈ tsupport ψ, x j ≤ r := by
    obtain ⟨r, hr⟩ := hK.bddAbove_image (continuous_apply j).continuousOn
    exact ⟨r, fun x hx => hr ⟨x, hx, rfl⟩⟩
  choose r hr using hcoord
  refine ⟨(hℓ (r + t)).toFinset, fun s hs i hi => ?_⟩
  by_contra hn
  apply hi
  rw [Set.Finite.mem_toFinset]
  intro j
  have hj : ℓ i j - s j ≤ r j := hr j _ (subset_closure hn)
  exact (sub_le_iff_le_add.mp hj).trans (add_le_add_left (hs j) _)

theorem summable_ideal_sum (hℓ : ∀ b, {i | ℓ i ≤ b}.Finite) (hk : HasCompactSupport ψ)
    (weight : α → ℂ) (s : I → ℝ) : Summable (fun i => weight i * ψ (ℓ i - s)) := by
  obtain ⟨T, hT⟩ := exists_lower_ideal_window hℓ hk s
  exact (hasSum_sum_of_ne_finset_zero (s := T) (fun i hi => by simp [hT s le_rfl i hi])).summable

/-- Pointwise eventual inclusion of the indices suffices for simultaneous
stabilization throughout a lower set. The exhaustion need not be nested. -/
theorem eventually_ideal_sum_stable {P : ℕ → α → Prop} [∀ n i, Decidable (P n i)]
    (hℓ : ∀ b, {i | ℓ i ≤ b}.Finite) (hp : ∀ i, ∀ᶠ n in atTop, P n i)
    (hk : HasCompactSupport ψ) (weight : α → ℂ) (t : I → ℝ) :
    ∀ᶠ n in atTop, ∀ s ≤ t,
      (∑' i, if P n i then weight i * ψ (ℓ i - s) else 0) =
        ∑' i, weight i * ψ (ℓ i - s) := by
  obtain ⟨T, hT⟩ := exists_lower_ideal_window hℓ hk t
  have hall : ∀ᶠ n in atTop, ∀ i ∈ T, P n i := (eventually_all_finset T).mpr fun i _ => hp i
  filter_upwards [hall] with n hn s hs
  apply tsum_congr
  intro i
  by_cases hi : i ∈ T
  · exact if_pos (hn i hi)
  · simp [hT s hs i hi]

/-- A coordinatewise upper bound on a neighborhood gives local finiteness,
including the empty coordinate space. -/
theorem continuous_ideal_sum [Fintype I] (hℓ : ∀ b, {i | ℓ i ≤ b}.Finite)
    (hψ : Continuous ψ) (hk : HasCompactSupport ψ) (weight : α → ℂ) :
    Continuous (fun s => ∑' i, weight i * ψ (ℓ i - s)) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨T, hT⟩ := exists_lower_ideal_window hℓ hk (fun j => t j + 1)
  have hN : ∀ᶠ s in 𝓝 t, ∀ j, s j < t j + 1 :=
    eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually
      (gt_mem_nhds (lt_add_one (t j)))
  have hc : Continuous (fun s => ∑ i ∈ T, weight i * ψ (ℓ i - s)) :=
    continuous_finset_sum _ fun _ _ => continuous_const.mul
      (hψ.comp (continuous_const.sub continuous_id))
  apply hc.continuousAt.congr
  filter_upwards [hN] with s hs
  exact (tsum_eq_sum (s := T) fun i hi => by simp [hT s (fun j => (hs j).le) i hi]).symm

end Manin
