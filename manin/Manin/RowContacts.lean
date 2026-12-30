import Manin.PrimeRows
import Manin.ContactError
import Manin.ContactSeries

/-! §3. Convert the first-contact estimate in the statement of Lemma 3.3
to the series and kernel hypotheses of the regularization argument. -/

namespace Manin
open MeasureTheory Filter Topology Asymptotics

variable {I : Type*} [Fintype I] [DecidableEq I]
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)}
    {u : ∀ v, X v → I → ℝ} {χ : ∀ v, X v → ℂ}
    {q : ℕ → ℝ} {r : I → PrimeRow} {ρ : I → ℂ} {ε : ℝ}

noncomputable def rowCorrection (q : ℕ → ℝ) (r : I → PrimeRow) (v : ℕ) : ℂ :=
  ∏ j, ∏ x : (r j).primes v, (1 - rowWeight q (r j) v x)

noncomputable def firstContact (q : ℕ → ℝ) (r : I → PrimeRow) (v : ℕ) :
    ComplexMeasure (I → ℝ) :=
  atomMeasure 0 1 + ∑ j, ∑ x : (r j).primes v, if (r j).degree v x = 1 then
    atomMeasure (Pi.single j (Real.log (q v))) ((r j).phase v x / (q v : ℂ)) else 0

def LocalEstimate (q : ℕ → ℝ) (ε : ℝ) (r : I → PrimeRow)
    (μ : ∀ v, Measure (X v)) (u : ∀ v, X v → I → ℝ) (χ : ∀ v, X v → ℂ) : Prop :=
  ∃ δ : ℕ → ℝ, (∀ v, PartitionVariationLE
    (boxMeasure (μ v) (u v) (χ v) - firstContact q r v) (δ v)) ∧
    δ =O[atTop] (fun v => q v ^ (-(1 + ε)))

noncomputable def rowShift (q : ℕ → ℝ) (r : I → PrimeRow)
    (j : I) (v : ℕ) (x : (r j).primes v) : I → ℝ :=
  Pi.single j (rowLog q (r j) v x)

theorem contactError_rows (q : ℕ → ℝ) (r : I → PrimeRow) (v : ℕ)
    (μ : Measure (X v)) (u : X v → I → ℝ) (χ : X v → ℂ) :
    contactError μ u χ (atPlace (fun j => (r j).degree) v)
      (atPlace (rowShift q r) v) (atPlace (fun j => rowWeight q (r j)) v)
      (placeCount (fun j => (r j).primes) v) =
        boxMeasure μ u χ - firstContact q r v := by
  rw [contactError,firstContact,sum_atPlace]
  congr 2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [atPlace_apply]
  by_cases h : (r j).degree v x = 1 <;> simp [h,rowShift,rowWeight,rowLog]

omit [DecidableEq I] in
theorem prod_rowCorrection (q : ℕ → ℝ) (r : I → PrimeRow) (v : ℕ) :
    (∏ i ∈ Finset.range (placeCount (fun j => (r j).primes) v),
      (1 - atPlace (fun j => rowWeight q (r j)) v i)) = rowCorrection q r v := by
  rw [prod_atPlace,rowCorrection]
  simp only [atPlace_apply]

theorem contactSeries_of_localEstimate (hq : ∀ v, 1 ≤ q v) (hr : ∀ j, ValidRow q (r j) (ρ j))
    (hu : ∀ v, Measurable (u v)) (hi : ∀ v, Integrable (χ v) (μ v))
    (he : LocalEstimate q ε r μ u χ) :
    ContactSeries q ε (fun v => boxOperator (hu v) (hi v)) (∏ j, ρ j) (rowCorrection q r) := by
  obtain ⟨δ,hδ,ho⟩ := he
  choose D hD using fun j => (hr j).1
  choose α L weight f hL hc hb hW hm using fun j => (hr j).2.2.2
  let B := fun j => (r j).primes
  refine ⟨∑ j, D j,placeCount B,atPlace (fun j => (r j).degree),
    atPlace (rowShift q r),atPlace (fun j => rowWeight q (r j)),δ,
    fun v => boxMeasure (μ v) (u v) (χ v) - firstContact q r v,
    placeCount_le B hD,?_,?_,?_,?_,hδ,ho,prod_rowCorrection q r,
    α,L,weight,ρ,?_,hb,hW,hm,rfl⟩
  · intro v
    apply atPlace_forall (B := B)
    intro j x
    rw [atPlace_apply]
    exact (hr j).2.1 v x
  · intro v
    apply atPlace_forall (B := B)
    intro j x
    rw [atPlace_apply]
    intro k
    by_cases hk : k = j
    · subst k
      simp only [rowShift,Pi.single_eq_same,Pi.zero_apply,rowLog]
      exact Real.log_nonneg (one_le_pow₀ (hq v))
    · simp [rowShift,Pi.single_eq_of_ne hk]
  · intro v
    apply atPlace_forall (B := B)
    intro j x
    rw [atPlace_apply,atPlace_apply]
    exact norm_rowWeight_le hq (hr j) v x
  · intro v
    dsimp only
    rw [← contactError_rows (X := X) q r v (μ v) (u v) (χ v)]
    exact kernelMeasure_contactError (hu v) (hi v) _ _ _ _
  · exact eulerIndexing_of_coordinates f (placeIndex B)
      (fun j p => rowLog q (r j) p.1 p.2) (fun j p => rowWeight q (r j) p.1 p.2)
      hL hc (atPlace_index (rowShift q r)) (atPlace_index (fun j => rowWeight q (r j)))

end Manin
