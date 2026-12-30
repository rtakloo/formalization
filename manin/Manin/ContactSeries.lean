import Manin.GoodVolumes
import Manin.PrimeSummability
import Manin.RestrictedVolumes

/-! §3, Lemma 3.3. Assemble the local contact and ideal series hypotheses.
The coefficient c is the product of the coordinate means. The factor
D v is the scalar correction at one good place. -/

namespace Manin
open MeasureTheory Filter Set Topology Asymptotics
open scoped BoundedContinuousFunction

variable {I : Type*} [Fintype I]

/-- All factors above a place occur in the indexing. Only residue degree
one contributes to the linear term of its variation estimate. -/
def ContactSeries (q : ℕ → ℝ) (ε : ℝ)
    (A : ℕ → (((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ))) (c : ℂ) (D : ℕ → ℂ) : Prop :=
  ∃ (N : ℕ) (m : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (w : ℕ → ℕ → I → ℝ)
    (z : ℕ → ℕ → ℂ) (δ : ℕ → ℝ) (E : ℕ → ComplexMeasure (I → ℝ)),
    (∀ v, m v ≤ N) ∧ (∀ v, ∀ i < m v, 0 < d v i) ∧
    (∀ v, ∀ i < m v, 0 ≤ w v i) ∧ (∀ v, ∀ i < m v, ‖z v i‖ ≤ (q v)⁻¹ ^ d v i) ∧
    (∀ v, KernelMeasure (A v - (1 + ∑ i ∈ Finset.range (m v),
      degreeOneShift (d v i) (w v i) (z v i))) (E v)) ∧
    (∀ v, PartitionVariationLE (E v) (δ v)) ∧ δ =O[atTop] (fun v => q v ^ (-(1 + ε))) ∧
    (∀ v, (∏ i ∈ Finset.range (m v), (1 - z v i)) = D v) ∧
    ∃ (α : I → Type) (L : ∀ j, α j → ℝ) (weight : ∀ j, α j → ℂ) (ρ : I → ℂ),
      EulerIndexing (fun (x : ∀ j, α j) j => L j (x j))
        (fun x => ∏ j, weight j (x j)) m w z ∧
      (∀ j b, {i | L j i ≤ b}.Finite) ∧ (∀ j, IntervalBound (L j) (weight j)) ∧
      (∀ j (ψ : ℝ → ℂ), Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun t : ℝ => ∑' i, weight j i * ψ (L j i - t))
          atTop (𝓝 (ρ j * ∫ s, ψ s))) ∧ (∏ j, ρ j) = c

variable {p : ℕ → ℕ} {q : ℕ → ℝ} {d : ℕ} {ε : ℝ}
    {X : ℕ → Type} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsFiniteMeasure (μ i)] {u : ∀ i, X i → I → ℝ}
    {χ : ∀ i, X i → ℂ} {a : ℕ → ℝ} {c : ℂ} {D : ℕ → ℂ}

theorem finiteVolumeLimit_of_contacts
    (hp : ∀ v, 2 ≤ p v) (hq : ∀ v, (p v : ℝ) ≤ q v)
    (hd : ∀ n, {v | p v = n}.encard ≤ d) (hε : 0 < ε)
    (ha : ∀ v, 0 < a v) (hs : Summable fun v => ‖a v - 1‖)
    (hu : ∀ i, Measurable (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (hm : ∀ i, Measurable (χ i)) (hi : ∀ i, Integrable (χ i) (μ i))
    (h : ContactSeries q ε (fun i => boxOperator (hu i) (hi i)) c D) :
    ∃ b : ℂ, Tendsto (fun n => ∏ v ∈ Finset.range n,
      ((∫ x, χ v x ∂μ v) * D v)) atTop (𝓝 b) ∧
      FiniteVolumeLimit a (fun i => boxOperator (hu i) (hi i)) volume (b * c) := by
  letI := center_countably_generated I
  obtain ⟨N,m,f,w,z,δ,E,hN,hf,hw,hz,he,hb,hδ,hD,α,L,weight,ρ,hix,hL,hW,hρ,rfl⟩ := h
  have hq' (v) : 1 < q v :=
    lt_of_lt_of_le (by exact_mod_cast (show 1 < p v from hp v)) (hq v)
  have hg := goodFactors_of_contacts
    (fun i => hasKernel_boxOperator (hu i) (hm i) (hi i))
    (fun i => respectsLowerSets_boxOperator (hu i) (hi i) (Eventually.of_forall (hn i)))
    hw hN (r := fun v => (q v)⁻¹)
    (fun v => inv_nonneg.mpr (zero_le_one.trans (hq' v).le))
    (fun v => inv_lt_one_of_one_lt₀ (hq' v)) hf hz he hb
    (summable_local_errors hp hq hd hε hδ)
  obtain ⟨b,ht,hv⟩ := finiteVolumeLimit_of_euler hg ha hs hix hL hW hρ
  exact ⟨b,by simpa only [boxOperator_mass,hD] using ht,hv⟩

end Manin
