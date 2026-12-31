import Manin.PadicDiskRaw
import Manin.TubeCondition

/-! Lemma 6.2. Compute the relative mass in the whole compactification.
Neither a pole function nor an additive character is needed. -/
namespace Manin
open MeasureTheory Set

variable {p d : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {D P : Type*} [MeasurableSpace D] [Fintype P] {μ : Measure D} {U : Set D}
    {A : P → Set D} {S : P → Set ℤ_[p]}
    {c : P → PadicTangents p d × ℤ_[p] → D} {L : P → D → PadicTangents p d × ℤ_[p]}
    (hd : 1 ≤ d) (hU : U = ⋃ i, padicContact (A i) (L i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (h : ∀ i, PadicDisk μ (A i) (padicTangentMeasure (padicHaar p) d)
      (padicHaar p) (c i) (L i) (S i))

include hd hU hdis h

theorem padic_disk_mass :
    μ.real U = (Fintype.card P : ℝ) * ((p : ℝ) - 1) / (p : ℝ) ^ (d + 1) := by
  haveI := padic_haar_addHaar p
  haveI := padic_haar_probability p
  haveI : IsFiniteMeasure (padicTangentMeasure (padicHaar p) d) := by
    unfold padicTangentMeasure
    infer_instance
  have hc := fun i => padic_disk_to_chart (h i)
  have he (i : P) := padic_cell_mass (padicHaar p) (hc i).param
    (hc i).law.symm (padicTransverse_mass (padicHaar p) hd)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hm := div_pos (sub_pos.mpr hp1) (pow_pos (zero_lt_one.trans hp1) (d + 1))
  rw [mul_div_assoc]
  exact measureReal_tube_partition hU
    (fun _ _ hij => (hdis hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1))
    (fun i => (hc i).cell) hm he

theorem padic_disk_relative [IsFiniteMeasure μ] (hne : μ univ ≠ 0) :
    IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ((μ univ)⁻¹ • μ).real U =
        (Fintype.card P : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) ^ (d + 1) * μ.real univ) := by
  refine ⟨⟨by rw [Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]⟩, ?_⟩
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, padic_disk_mass hd hU hdis h,
    mul_comm, ← div_eq_mul_inv, div_div, measureReal_def]

end Manin
