import Manin.PlaceData

/-! Corollary 6.4. At good places the integral subgroup has mass one.
Both reductive quotients have trivial character modules. -/
namespace Manin
open MeasureTheory Set IsDedekindDomain
open scoped NumberField

theorem nil_order_formulas (q : ℕ → ℝ) : OrderFormulas q (fun _ => 1) (fun _ => 1) := by
  left
  let A : ℕ → Matrix (Fin 0) (Fin 0) ℝ := fun _ => 0
  have hA : (Set.range A).Finite := by simp [A]
  refine ⟨0,0,0,A,A,A,fun _ => 1,fun _ => 1,hA,hA,hA, ?_, ?_, ?_, ?_, ?_⟩
  · simp [A]
  · simp
  · simp [A]
  all_goals
    simp [A]
    exact Asymptotics.isBigO_zero _ _

variable {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {V : ℕ → HeightOneSpectrum (𝓞 K)} {I : Type} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} {R : ∀ v, Set (X v)} {u : ∀ v, X v → I → ℝ}

omit [Fintype I] in
theorem nil_place_data (C : ∀ v, ContactCell F hcov v → Set (X v)) {n : ℕ}
    (hR : ∀ v, C v none = R v) (hm : ∀ v, (μ v).real (R v) = 1)
    (hc : ∀ v i, MeasurableSet (C v i))
    (hd : ∀ v, Pairwise (fun i j => Disjoint (C v i) (C v j)))
    (hw : ∀ v i, ∀ y ∈ C v i, u v y = cellShift F hcov v i)
    (he : ∀ v j P, (fieldRow (F j) hcov).degree v P ≠ 1 → C v (some ⟨j,P⟩) = ∅)
    (hn : ∀ _ : I, 1 ≤ n)
    (hcover : ExceptionalCover μ (fun v => (⋃ i, C v i)ᶜ) (placeNorm V) n)
    (hf : ReductionFibers F hcov (fun _ => .trivial) C μ (fun _ _ => 1) (fun _ => 1) n) :
    PlaceData F hcov (fun _ => .trivial) μ R u (fun _ _ => 1) := by
  refine ⟨C,n,fun _ => 1,hR,hc,hd,hw,fun _ _ _ => rfl,he,hn,?_,hcover,hf⟩
  simp_rw [hR,hm]
  exact nil_order_formulas _

end Manin
