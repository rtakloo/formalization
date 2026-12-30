import Manin.DegreeOneIdeals
import Manin.FieldFactors

/-! §3, Lemma 3.3. The trivial character row uses the elementary
count in degree one and the ray class estimate in higher degrees. -/

namespace Manin

open Filter Topology IsDedekindDomain
open scoped NumberField nonZeroDivisors

section Counts

variable {E : Type*} [Field E] [NumberField E]

/-- The degree-one normalization is explicit. In higher degrees one
supplies finite nonempty labels satisfying the ray class estimate. -/
def FieldCountInput (q : (Ideal (𝓞 E))⁰) (α : ℝ) : Prop :=
  (Module.finrank ℚ E = 1 ∧ α = 1) ∨
  (2 ≤ Module.finrank ℚ E ∧ ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H),
    Nonempty H ∧ ∃ c : PrimeToIdeal q → H, RayClassEstimate q c α)

theorem tendsto_field_count {q : (Ideal (𝓞 E))⁰} {α : ℝ} (h : FieldCountInput q α) :
    Tendsto (fun X : ℝ => ((normWindow q X).card : ℝ) / X) atTop (𝓝 (rayResidue q α)) := by
  rcases h with ⟨hd, rfl⟩ | ⟨hd, H, hfin, hdec, hne, c, he⟩
  · exact tendsto_degreeOne_count hd q
  · exact tendsto_ray_class_count (rayClassCount_of_estimate hd he)

end Counts

variable {K : Type} [Field K] [NumberField K] (E : Type) [Field E] [NumberField E] [Algebra K E]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)

include hV

theorem validRow_field {α : ℝ} (h : FieldCountInput (primeModulus E S) α) :
    ValidRow (placeNorm V) (fieldRow E hcov)
      ((α : ℂ) * ∏ v : S, (extensionZeta E v.val : ℂ)⁻¹) :=
  validRow_field_of_count E hV hcov (tendsto_field_count h)

/-- No external count is required for fields of absolute degree one. -/
theorem validRow_field_degreeOne (hE : Module.finrank ℚ E = 1) :
    ValidRow (placeNorm V) (fieldRow E hcov)
      (∏ v : S, (extensionZeta E v.val : ℂ)⁻¹) := by
  simpa only [Complex.ofReal_one, one_mul] using
    validRow_field E hV hcov (α := 1) (Or.inl ⟨hE, rfl⟩)

end Manin
