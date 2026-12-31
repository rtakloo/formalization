import Manin.OpenProbability
import Manin.ContactTube
import Manin.TubeCondition

/-! §6, Lemma 6.2. The relative mass of a tube in the open orbit is the
raw mass divided by the total mass on the group. -/

namespace Manin

open MeasureTheory Set
open scoped NNReal

variable {G Y : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {η : G → Y}
    (μ : Measure G) (hη : Topology.IsOpenEmbedding η) {a : ℝ≥0} (ha : 0 < a)

include hη ha

theorem orbit_mass_eq_ratio {U : Set G} (hU : MeasurableSet U) :
    (peyreProbability (a • μ.map η)).real (η '' U) = μ.real U / μ.real univ := by
  rw [peyreProbability_openProbability_eq_map μ hη.continuous.measurable ha,
    map_measureReal_apply hη.continuous.measurable (hη.measurableEmbedding.measurableSet_image' hU),
    preimage_image_eq _ hη.injective]
  exact cond_real_tube_subset hU (subset_univ _)

theorem orbit_mass_of_raw {U : Set G} (hU : MeasurableSet U) {N q : ℝ} {d : ℕ}
    (hm : μ.real U = N * (q - 1) / q ^ (d + 1)) :
    (peyreProbability (a • μ.map η)).real (η '' U) =
      N * (q - 1) / (q ^ (d + 1) * μ.real univ) := by
  rw [orbit_mass_eq_ratio μ hη ha hU, hm, div_div]

variable [IsFiniteMeasure μ] {Z A U : Type*} {r : G → Z} {p : Z → A} {w : Z → U}
    {e : A → U} {T : Finset A} {q : ℝ} {d : ℕ}

theorem orbit_mass_contactTube (hr : IsLocallyConstant r)
    (hm : ∀ b ∈ T, μ.real (contactTubeFiber r p w e b) = (q - 1) / q ^ (d + 1)) :
    (peyreProbability (a • μ.map η)).real (η '' contactTube r p w e T) =
      (T.card : ℝ) * (q - 1) / (q ^ (d + 1) * μ.real univ) :=
  orbit_mass_of_raw μ hη ha (isClopen_contactTube hr).isOpen.measurableSet
    (measureReal_contactTube hr hm)

theorem orbit_mass_contactTube_of_equal_parts [Fintype U] (hr : IsLocallyConstant r)
    (hq : (Fintype.card U : ℝ) = q) (hq₀ : 0 < q)
    (hm : ∀ b ∈ T, μ.real {x | p (r x) = b} = 1 / q ^ d)
    (he : ∀ b ∈ T, ∀ i, μ.real {x | p (r x) = b ∧ w (r x) = i} =
      μ.real {x | p (r x) = b ∧ w (r x) = e b}) :
    (peyreProbability (a • μ.map η)).real (η '' contactTube r p w e T) =
      (T.card : ℝ) * (q - 1) / (q ^ (d + 1) * μ.real univ) :=
  orbit_mass_of_raw μ hη ha (isClopen_contactTube hr).isOpen.measurableSet
    (measureReal_contactTube_of_equal_parts hr hq hq₀ hm he)

end Manin
