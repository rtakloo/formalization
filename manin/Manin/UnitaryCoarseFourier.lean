import Manin.SliceTranslate
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! §§20 and 35, v1 lines 5741–5748 and 7892–7896. Fourier expansion of the
normalized fiber mean, and its compatibility with refinement of the class map.

For the level application, both class maps are defined on the common space
`[G]`. Each kernel translation must act on `[G]` and preserve `dy`. The right
action of `K` may fail to descend to `[G]/K′` when `K′` is nonnormal in `K`.
The application must supply the translation witnesses and verify their effects
on the refined class and the test. -/

namespace Manin

open MeasureTheory Set
open scoped Classical

variable {X Q R : Type*} [MeasurableSpace X] [AddCommGroup Q]
    [AddCommGroup R] {μ : Measure X} {Φ : X → ℂ}

section Fiber

variable [Fintype Q]

/-- The full dual sum is the class indicator multiplied by the order of the group. -/
theorem unitary_coarse_fourier_indicator (c a : Q) :
    (∑ χ : AddChar Q ℂ, (χ a)⁻¹ * χ c) =
      ({c} : Set Q).indicator (fun _ ↦ (Fintype.card Q : ℂ)) a := by
  have he (χ : AddChar Q ℂ) : (χ a)⁻¹ * χ c = χ (c - a) := by
    rw [AddChar.map_sub_eq_div, div_eq_mul_inv, mul_comm]
  simp_rw [he]
  rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
  by_cases h : a = c
  · simp [h]
  · simp [h, Ne.symm h]

/-- The coefficient against the conjugate character, with the ambient measure. -/
noncomputable def unitaryCoarseFourierCoeff (μ : Measure X) (q : X → Q) (Φ : X → ℂ)
    (χ : AddChar Q ℂ) : ℂ :=
  ∫ x, Φ x * (χ (q x))⁻¹ ∂μ

/-- The character expansion evaluated at a class. -/
noncomputable def unitaryCoarseFourierSum (μ : Measure X) (q : X → Q) (Φ : X → ℂ)
    (c : Q) : ℂ :=
  ∑ χ : AddChar Q ℂ, unitaryCoarseFourierCoeff μ q Φ χ * χ c

variable [MeasurableSpace Q] [MeasurableSingletonClass Q] {q : X → Q}

/-- Translation invariance of the probability pushforward gives the mass of each class. -/
theorem unitary_coarse_fourier_mass [IsProbabilityMeasure μ] (hq : Measurable q)
    (hinv : ∀ a : Q, (μ.map q).map (a + ·) = μ.map q) (c : Q) :
    μ.real (q ⁻¹' {c}) = (Fintype.card Q : ℝ)⁻¹ := by
  have hequal (b : Q) : μ.real (q ⁻¹' {b}) = μ.real (q ⁻¹' {c}) := by
    have hs : (fun a ↦ c - b + a) ⁻¹' {c} = {b} := by
      ext a
      change c - b + a = c ↔ a = b
      exact ⟨fun h ↦ add_left_cancel (h.trans (sub_add_cancel c b).symm),
        fun h ↦ by rw [h, sub_add_cancel]⟩
    have h := Measure.measure_preimage_of_map_eq_self (hinv (c - b))
      (measurableSet_singleton c).nullMeasurableSet
    rw [hs, Measure.map_apply hq (measurableSet_singleton b),
      Measure.map_apply hq (measurableSet_singleton c)] at h
    exact congrArg ENNReal.toReal h
  have h := sum_measureReal_preimage_singleton (μ := μ) (f := q) Finset.univ
    (fun b _ ↦ hq (measurableSet_singleton b))
  simp only [hequal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.coe_univ,
    preimage_univ, measureReal_univ_eq_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-- The bounded character twist of an integrable test is integrable. -/
theorem unitary_coarse_fourier_integrable (hq : Measurable q) (hΦ : Integrable Φ μ)
    (χ : AddChar Q ℂ) : Integrable (fun x ↦ Φ x * (χ (q x))⁻¹) μ := by
  have hχ := (measurable_of_countable (fun a ↦ (χ a)⁻¹)).comp hq
  simpa only [Function.comp_def, mul_comm] using
    hΦ.bdd_mul' hχ.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun x ↦ by simp)

/-- The full sum equals the integral on the fiber, scaled by the group order. -/
theorem unitary_coarse_fourier_integral (hq : Measurable q) (hΦ : Integrable Φ μ) (c : Q) :
    unitaryCoarseFourierSum μ q Φ c =
      (Fintype.card Q : ℂ) * ∫ x in q ⁻¹' {c}, Φ x ∂μ := by
  unfold unitaryCoarseFourierSum unitaryCoarseFourierCoeff
  simp_rw [← integral_mul_const]
  rw [← integral_finset_sum _ (fun χ _ ↦
    (unitary_coarse_fourier_integrable hq hΦ χ).mul_const (χ c)),
    ← integral_indicator (hq (measurableSet_singleton c)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [mul_assoc, ← Finset.mul_sum, unitary_coarse_fourier_indicator]
  by_cases hx : q x = c <;> simp [Set.indicator, hx, mul_comm]

/-- Uniform fiber mass cancels the group order in the normalized restriction. -/
theorem unitary_coarse_fourier_mean (hq : Measurable q) (hΦ : Integrable Φ μ)
    (c : Q) (hmass : μ.real (q ⁻¹' {c}) = (Fintype.card Q : ℝ)⁻¹) :
    (∫ x, Φ x ∂ProbabilityTheory.cond μ (q ⁻¹' {c})) =
      unitaryCoarseFourierSum μ q Φ c := by
  rw [integral_cond_slice, hmass, inv_inv, Complex.real_smul, Complex.ofReal_natCast,
    unitary_coarse_fourier_integral hq hΦ]

end Fiber

section Refinement

variable {p : R →+ Q} {r : X → R}

/-- A character trivial on the kernel of a surjection descends to the coarse group. -/
theorem unitary_coarse_fourier_descend (hp : Function.Surjective p) (ψ : AddChar R ℂ)
    (hψ : ∀ k : p.ker, ψ k = 1) : ∃ χ : AddChar Q ℂ, χ.compAddMonoidHom p = ψ := by
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  have he (a b : R) (hab : p a = p b) : ψ a = ψ b := by
    have h := hψ ⟨a - b, by rw [AddMonoidHom.mem_ker, map_sub, hab, sub_self]⟩
    change ψ (a - b) = 1 at h
    rw [AddChar.map_sub_eq_div] at h
    exact eq_of_div_eq_one h
  refine ⟨⟨fun c ↦ ψ (s c), ?_, ?_⟩, ?_⟩
  · exact (he _ 0 ((hs 0).trans (map_zero p).symm)).trans ψ.map_zero_eq_one
  · intro a b
    rw [← AddChar.map_add_eq_mul]
    exact he _ _ (by rw [hs, map_add, hs, hs])
  · exact AddChar.ext _ _ fun a ↦ he _ _ (hs (p a))

/-- Pullback preserves the coefficient by composition of the class maps. -/
theorem unitary_coarse_fourier_pullback (p : R →+ Q) (r : X → R) (χ : AddChar Q ℂ) :
    unitaryCoarseFourierCoeff μ r Φ (χ.compAddMonoidHom p) =
      unitaryCoarseFourierCoeff μ (p ∘ r) Φ χ := rfl

variable [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- An invariant test has zero coefficient at any character detecting a kernel translation. -/
theorem unitary_coarse_fourier_vanish (hr : Measurable r) (hΦ : Integrable Φ μ)
    (ψ : AddChar R ℂ) (k : R) (hk : ψ k ≠ 1) (T : X → X)
    (hT : MeasurePreserving T μ μ) (hclass : ∀ᵐ x ∂μ, r (T x) = r x + k)
    (htest : ∀ᵐ x ∂μ, Φ (T x) = Φ x) : unitaryCoarseFourierCoeff μ r Φ ψ = 0 := by
  let f := fun x ↦ Φ x * (ψ (r x))⁻¹
  have hf : Integrable f μ := unitary_coarse_fourier_integrable hr hΦ ψ
  have he : (∫ x, f x ∂μ) = (∫ x, f x ∂μ) * (ψ k)⁻¹ := by
    calc
      _ = ∫ x, f (T x) ∂μ := by
        have hm : AEStronglyMeasurable f (μ.map T) := hT.map_eq.symm ▸ hf.aestronglyMeasurable
        rw [← integral_map hT.measurable.aemeasurable hm, hT.map_eq]
      _ = _ := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards [hclass, htest] with x hx hy
        simp only [f, hx, hy, AddChar.map_add_eq_mul, mul_inv, mul_assoc]
  have hn : (ψ k)⁻¹ ≠ 1 := by simpa using hk
  exact (mul_eq_zero.mp (show (∫ x, f x ∂μ) * ((ψ k)⁻¹ - 1) = 0 by
    rw [mul_sub, mul_one, ← he, sub_self])).resolve_right (sub_ne_zero.mpr hn)

/-- Each character outside the pullback image is detected by some kernel translation. -/
theorem unitary_coarse_fourier_new (hp : Function.Surjective p) (hr : Measurable r)
    (hΦ : Integrable Φ μ)
    (htrans : ∀ k : p.ker, ∃ T : X → X, MeasurePreserving T μ μ ∧
      (∀ᵐ x ∂μ, r (T x) = r x + k) ∧ (∀ᵐ x ∂μ, Φ (T x) = Φ x))
    (ψ : AddChar R ℂ) (hψ : ψ ∉ range (fun χ : AddChar Q ℂ ↦ χ.compAddMonoidHom p)) :
    unitaryCoarseFourierCoeff μ r Φ ψ = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : p.ker, ψ k ≠ 1 := by
    by_contra! h
    exact hψ (unitary_coarse_fourier_descend hp ψ h)
  obtain ⟨T, hT, hc, ht⟩ := htrans k
  exact unitary_coarse_fourier_vanish hr hΦ ψ k hk T hT hc ht

variable [Fintype Q]

/-- The refined expansion agrees at every class with the coarse expansion at its image. -/
theorem unitary_coarse_fourier_refinement (hp : Function.Surjective p) (hr : Measurable r)
    (hΦ : Integrable Φ μ)
    (htrans : ∀ k : p.ker, ∃ T : X → X, MeasurePreserving T μ μ ∧
      (∀ᵐ x ∂μ, r (T x) = r x + k) ∧ (∀ᵐ x ∂μ, Φ (T x) = Φ x))
    (c : R) :
    unitaryCoarseFourierSum μ r Φ c = unitaryCoarseFourierSum μ (p ∘ r) Φ (p c) := by
  let pull := fun χ : AddChar Q ℂ ↦ χ.compAddMonoidHom p
  have hi : Function.Injective pull := AddChar.compAddMonoidHom_injective_left p hp
  unfold unitaryCoarseFourierSum
  calc
    _ = ∑ ψ ∈ Finset.univ.image pull, unitaryCoarseFourierCoeff μ r Φ ψ * ψ c := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ψ _ hψ ↦ ?_
      rw [unitary_coarse_fourier_new hp hr hΦ htrans ψ ?_, zero_mul]
      rintro ⟨χ, rfl⟩
      exact hψ (Finset.mem_image_of_mem pull (Finset.mem_univ χ))
    _ = _ := by
      rw [Finset.sum_image hi.injOn]
      exact Finset.sum_congr rfl fun χ _ ↦
        congrArg (· * χ (p c)) (unitary_coarse_fourier_pullback p r χ)

end Refinement

end Manin
