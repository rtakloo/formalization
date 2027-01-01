import Manin.UnitaryMixReindex

/-! A finite, exact part of the §35 coset unfolding. A truncated rational
point is given a narrow-class label and a tuple of prime-to-modulus ideals.
The centered coefficient is the sum of the residual contributions of the
points in that fiber. No quotient disintegration or frame estimate is
asserted here; those are application obligations. -/

namespace Manin

open NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (q : ∀ i, (Ideal (𝓞 (K i)))⁰)

/-- Tuples occurring among the points in one class fiber. -/
noncomputable def unitaryMixFiberSet {P : Type} (X : Finset P) (label : P → ℕ)
    (tuple : P → UnitaryTuple q) (a : ℕ) : Finset (UnitaryTuple q) :=
  (X.filter fun x ↦ label x = a).image tuple

/-- The centered residual coefficient of a tuple is the *actual finite
fiber sum*. Distinct rational points with the same tuple remain distinct
summands. It vanishes outside `unitaryMixFiberSet`. -/
noncomputable def unitaryMixFiberCoeff {P : Type} (X : Finset P) (label : P → ℕ)
    (tuple : P → UnitaryTuple q) (h : P → ℂ) (a : ℕ) (J : UnitaryTuple q) : ℂ :=
  ∑ x ∈ (X.filter fun x ↦ label x = a).filter (fun x ↦ tuple x = J), h x

private theorem mix_fiber_sum_generic {P A B : Type} [DecidableEq A] [DecidableEq B]
    (X : Finset P) (s : Finset A)
    (label : P → A) (tuple : P → B) (F : A → B → ℂ) (h : P → ℂ)
    (hs : ∀ x ∈ X, label x ∈ s) :
    (∑ x ∈ X, F (label x) (tuple x) * h x) =
      ∑ a ∈ s, ∑ J ∈ (X.filter fun x ↦ label x = a).image tuple,
        F a J * ∑ x ∈ (X.filter fun x ↦ label x = a).filter (fun x ↦ tuple x = J),
          h x := by
  let Y (a : A) := X.filter fun x ↦ label x = a
  have hsub : X.image label ⊆ s := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact hs x hx
  calc
    (∑ x ∈ X, F (label x) (tuple x) * h x) =
        ∑ a ∈ X.image label, ∑ x ∈ Y a, F (label x) (tuple x) * h x := by
          simpa [Y] using
            (Finset.sum_fiberwise_of_maps_to
              (s := X) (t := X.image label) (g := label)
              (fun x hx ↦ Finset.mem_image_of_mem label hx)
              (fun x ↦ F (label x) (tuple x) * h x)).symm
    _ = ∑ a ∈ s, ∑ x ∈ Y a, F (label x) (tuple x) * h x := by
          apply Finset.sum_subset hsub
          intro a _ ha
          have hempty : Y a = ∅ := by
            apply Finset.eq_empty_iff_forall_not_mem.mpr
            intro x hx
            have hxa := (Finset.mem_filter.mp hx).2
            exact ha (Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, hxa⟩)
          simp [hempty]
    _ = ∑ a ∈ s, ∑ J ∈ (Y a).image tuple,
          F a J * ∑ x ∈ (Y a).filter (fun x ↦ tuple x = J), h x := by
          apply Finset.sum_congr rfl
          intro a _
          calc
            (∑ x ∈ Y a, F (label x) (tuple x) * h x) =
                ∑ x ∈ Y a, F a (tuple x) * h x := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [(Finset.mem_filter.mp hx).2]
            _ = ∑ J ∈ (Y a).image tuple,
                  ∑ x ∈ (Y a).filter (fun x ↦ tuple x = J), F a (tuple x) * h x := by
                    simpa using
                      (Finset.sum_fiberwise_of_maps_to
                        (s := Y a) (t := (Y a).image tuple) (g := tuple)
                        (fun x hx ↦ Finset.mem_image_of_mem tuple hx)
                        (fun x ↦ F a (tuple x) * h x)).symm
            _ = _ := by
                  apply Finset.sum_congr rfl
                  intro J _
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [(Finset.mem_filter.mp hx).2]
    _ = _ := rfl

/-- A finite collision check: points 1 and 2 carry the same frozen tuple
factor, but their residual weights are still counted separately. -/
example (h₀ h₁ h₂ F₀ F₁ : ℂ) :
    (∑ x : Fin 3,
      (if x = 0 then F₀ else F₁) *
        (if x = 0 then h₀ else if x = 1 then h₁ else h₂)) =
      F₀ * h₀ + F₁ * (h₁ + h₂) := by
  simp [Fin.sum_univ_succ]
  ring

/-- Exact finite reindexing from labeled rational points to ideal tuples.
This is the algebraic step before the dyadic parent cover. -/
theorem unitary_mix_fiber_sum {P : Type} (X : Finset P) (s : Finset ℕ)
    (label : P → ℕ) (tuple : P → UnitaryTuple q) (h : P → ℂ)
    (w : ℕ → ℂ) (u : ℕ → ι → ℝ) (t : ι → ℝ)
    (ψ : (ι → ℝ) → ℂ) (C : ℝ) (hs : ∀ x ∈ X, label x ∈ s) :
    (∑ x ∈ X, w (label x) *
      (((C / (unitaryTupleNorm q (tuple x) : ℝ) : ℝ) : ℂ) *
        ψ (u (label x) - t + fun i ↦ Real.log (idealNorm (tuple x i)))) * h x) =
      ∑ a ∈ s, w a * ∑ J ∈ unitaryMixFiberSet q X label tuple a,
        ((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
          ψ (u a - t + fun i ↦ Real.log (idealNorm (J i))) *
            unitaryMixFiberCoeff q X label tuple h a J := by
  classical
  let F : ℕ → UnitaryTuple q → ℂ := fun a J ↦
    w a * (((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
      ψ (u a - t + fun i ↦ Real.log (idealNorm (J i))))
  calc
    _ = ∑ a ∈ s, ∑ J ∈ unitaryMixFiberSet q X label tuple a,
          F a J * unitaryMixFiberCoeff q X label tuple h a J := by
            convert (mix_fiber_sum_generic X s label tuple F h hs) using 1
    _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro J _
          simp only [F, mul_assoc]

/-- The fiber coefficient has the support needed by the dyadic reindexing
theorem. -/
theorem unitary_mix_fiber_coeff_support {P : Type} (X : Finset P) (label : P → ℕ)
    (tuple : P → UnitaryTuple q) (h : P → ℂ) (a : ℕ) (J : UnitaryTuple q)
    (hJ : J ∉ unitaryMixFiberSet q X label tuple a) :
    unitaryMixFiberCoeff q X label tuple h a J = 0 := by
  classical
  simp only [unitaryMixFiberCoeff]
  apply Finset.sum_eq_zero
  intro x hx
  exfalso
  have hx' := Finset.mem_filter.mp hx
  exact hJ (Finset.mem_image.mpr ⟨x, hx'.1, hx'.2⟩)

/-- A pointwise scalar/measure factorization and finite geometric support
give the exact dyadic parent formula with one `N` independent of `t`, `X`
and the class. This does not construct those arithmetic/quotient data. -/
theorem unitary_mix_points_to_parents {R U : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U) :
    ∃ N : ℕ, ∀ {P : Type} (X : Finset P) (s : Finset ℕ)
      (label : P → ℕ) (tuple : P → UnitaryTuple q) (h actual : P → ℂ)
      (c : ℕ → UnitaryLabels q) (w : ℕ → ℂ) (u : ℕ → ι → ℝ)
      (t : ι → ℝ) (ψ : (ι → ℝ) → ℂ) (C : ℝ),
      (∀ x ∈ X, label x ∈ s) →
      (∀ a ∈ s, ‖u a‖ ≤ U) →
      (∀ x ∈ X, ∀ i, narrowClass (tuple x i) = c (label x) i) →
      (∀ x ∈ X, unitaryFree q (tuple x)) →
      (∀ x ∈ X, ψ (u (label x) - t + fun i ↦ Real.log (idealNorm (tuple x i))) ≠ 0 →
        ‖u (label x) - t + fun i ↦ Real.log (idealNorm (tuple x i))‖ ≤ R) →
      (∀ x ∈ X, actual x = w (label x) *
        (((C / (unitaryTupleNorm q (tuple x) : ℝ) : ℝ) : ℂ) *
          ψ (u (label x) - t + fun i ↦ Real.log (idealNorm (tuple x i)))) * h x) →
      (∑ x ∈ X, actual x) =
        ∑ a ∈ s, w a * ∑ d ∈ unitaryMixOffsets ι N,
          ∑ J ∈ unitaryMixParent q (c a) t d,
            ((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
              ψ (u a - t + fun i ↦ Real.log (idealNorm (J i))) *
                unitaryMixFiberCoeff q X label tuple h a J := by
  classical
  obtain ⟨N, hN⟩ := unitary_mix_reindex_of_window q hR hU
  refine ⟨N, ?_⟩
  intro P X s label tuple h actual c w u t ψ C hs hu hc hf hw hactual
  have hpoint :
      (∑ x ∈ X, actual x) =
        ∑ x ∈ X, w (label x) *
          (((C / (unitaryTupleNorm q (tuple x) : ℝ) : ℝ) : ℂ) *
            ψ (u (label x) - t + fun i ↦ Real.log (idealNorm (tuple x i)))) * h x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact hactual x hx
  rw [hpoint, unitary_mix_fiber_sum q X s label tuple h w u t ψ C hs]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  let S := unitaryMixFiberSet q X label tuple a
  let g := unitaryMixFiberCoeff q X label tuple h a
  apply hN (c a) t (u a) S ψ g C (hu a ha)
  · intro J hJ i
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hJ
    exact (hc x (Finset.mem_filter.mp hx).1 i).trans
      (congrArg (fun z : ℕ ↦ c z i) (Finset.mem_filter.mp hx).2)
  · intro J hJ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hJ
    exact hf x (Finset.mem_filter.mp hx).1
  · intro J hJ hψ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hJ
    have hxa := (Finset.mem_filter.mp hx).2
    have h := hw x (Finset.mem_filter.mp hx).1 (by simpa [hxa] using hψ)
    simpa [hxa] using h
  · intro J hJ
    exact unitary_mix_fiber_coeff_support q X label tuple h a J hJ

end Manin
