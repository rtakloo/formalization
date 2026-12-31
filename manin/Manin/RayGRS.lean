import Manin.NarrowCounts
import Manin.IdealTotient

/-! Gun, Ramaré and Sivaraman, Theorem 1 and §2.3. Transfer
the source's class index and product definition of φ to the
representative and quotient-unit conventions of NarrowGRS. -/
namespace Manin
open NumberField UniqueFactorizationMonoid Filter Topology
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

noncomputable def grsTotient (q : (Ideal (𝓞 K))⁰) : ℝ :=
  (Ideal.absNorm q.val : ℝ) * ∏ P ∈ (factors q.val).toFinset, (1 - (Ideal.absNorm P : ℝ)⁻¹)

theorem grs_totient_eq (q : (Ideal (𝓞 K))⁰) :
    grsTotient q = (Nat.card (𝓞 K ⧸ q.val)ˣ : ℝ) := by
  have hn : (Ideal.absNorm q.val : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr q.property)
  rw [grsTotient,← ideal_totient_ratio,mul_div_cancel₀ _ hn]

/-- The fixed-field, fixed-modulus consequence of the estimate.
The argument α is the residue of the full Dedekind zeta series. -/
def GRSEstimate (q : (Ideal (𝓞 K))⁰) (α : ℝ) : Prop :=
  ∃ C D : ℝ, ∀ c : NarrowClass q, ∀ X : ℝ, 1 ≤ X →
    |(((normWindow q X).filter fun I => narrowClass I = c).card : ℝ) -
      α * grsTotient q / Nat.card (NarrowClass q) * (X / Ideal.absNorm q.val)| ≤
        C * (X / (Ideal.absNorm q.val : ℝ)) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) + D

theorem grs_narrow_input {α : ℝ}
    (hz : Tendsto (fullZetaScaled K) (𝓝[>] (1 : ℝ)) (𝓝 α))
    (hg : 2 ≤ Module.finrank ℚ K → GRSEstimate q α) : NarrowGRS q := by
  intro hn
  obtain ⟨C,D,he⟩ := hg hn
  refine ⟨α,hz,C,D,fun J X hX => ?_⟩
  have h := he (narrowClass J) X hX
  rw [grs_totient_eq,narrow_window] at h
  exact h

end Manin
