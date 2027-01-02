import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! Provisional A160. arXiv:2612.37749v1, §31, lines 7145–7185, 7254–7269 and
7342–7358. The evaluation uses the centered orbit estimate and local Sobolev
evaluation. The cusp estimate uses a probability measure given by the bump.
The geometric chart, derivative bounds for the bump, factor disintegration,
and the passage from the finite slice estimates to the orbit estimate remain open. -/

namespace Manin

open Finset MeasureTheory Real

/-- The derivatives through a given order, including the identity at order zero. -/
structure UnitaryHeckeDerivatives (X ι : Type) where
  indices : ℕ → Finset ι
  D : ι → (X → ℝ) →ₗ[ℝ] (X → ℝ)
  identity : ι
  mem_identity : ∀ n, identity ∈ indices n
  apply_identity : ∀ f, D identity f = f
  comp : ι → ι → ι
  comp_injective : ∀ j, Function.Injective fun i ↦ comp i j
  mem_comp : ∀ {n m i j}, i ∈ indices n → j ∈ indices m → comp i j ∈ indices (n + m)
  apply_comp : ∀ i j f, D (comp i j) f = D i (D j f)

/-- Sum of the suprema of the absolute values of all derivatives through order n. -/
noncomputable def unitaryHeckeCNorm {X ι : Type} (A : UnitaryHeckeDerivatives X ι)
    (n : ℕ) (f : X → ℝ) : ℝ :=
  ∑ i ∈ A.indices n, sSup (Set.range fun x ↦ |A.D i f x|)

/-- The local or global L² norm with respect to the indicated measure. -/
noncomputable def unitaryHeckeL2 {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) : ℝ :=
  √(∫ x, f x ^ 2 ∂μ)

/-- The local chart measure is bounded by the global measure times the multiplicity. -/
theorem unitary_hecke_chart_l2 {X : Type} [MeasurableSpace X] {μ η : Measure X}
    {M : ℝ} (hM : 0 ≤ M) (hchart : η ≤ ENNReal.ofReal M • μ)
    {f : X → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) μ) :
    unitaryHeckeL2 η f ≤ √M * unitaryHeckeL2 μ f := by
  unfold unitaryHeckeL2
  rw [← sqrt_mul hM]
  apply sqrt_le_sqrt
  have h := integral_mono_measure hchart (ae_of_all _ fun x ↦ sq_nonneg (f x))
    (hf.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul] at h

variable {X ι : Type} [MeasurableSpace X] {μ η : Measure X} [IsProbabilityMeasure μ]
  (A : UnitaryHeckeDerivatives X ι) (P T : (X → ℝ) →ₗ[ℝ] (X → ℝ))

/-- Centered derivatives have global L² norm at most twice the corresponding
supremum for the original function. -/
theorem unitary_hecke_centered_l2 (x : X) (f : X → ℝ)
    (hf : BddAbove (Set.range fun x ↦ |f x|))
    (hP : ∀ x, |P f x| ≤ sSup (Set.range fun y ↦ |f y|)) :
    unitaryHeckeL2 μ (f - P f) ≤ 2 * sSup (Set.range fun y ↦ |f y|) := by
  let S := sSup (Set.range fun y ↦ |f y|)
  have hS (x : X) : |f x| ≤ S := le_csSup hf ⟨x, rfl⟩
  have hbound (x : X) : |(f - P f) x| ≤ 2 * S := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hS x) (hP x))
  have hpos : 0 ≤ 2 * S := (abs_nonneg _).trans (hbound x)
  unfold unitaryHeckeL2
  refine (sqrt_le_sqrt (show (∫ x, (f - P f) x ^ 2 ∂μ) ≤ (2 * S) ^ 2 from ?_)).trans_eq
    (sqrt_sq hpos)
  have h := integral_mono_of_nonneg (ae_of_all μ fun x ↦ sq_nonneg ((f - P f) x))
    (integrable_const ((2 * S) ^ 2)) (ae_of_all μ fun x ↦ sq_le_sq.mpr
      ((hbound x).trans_eq (abs_of_nonneg hpos).symm))
  simpa using h

/-- The pointwise estimate of Lemma 31.2. The two derivative orders add when
applying the centered orbit bound to each derivative in the local Sobolev sum. -/
theorem unitary_hecke_evaluation (smooth : Submodule ℝ (X → ℝ)) (d ℓ₀ : ℕ)
    (x : X) (f : X → ℝ) (hf : f ∈ smooth)
    (hbounded : ∀ i ∈ A.indices (d + ℓ₀), BddAbove (Set.range fun y ↦ |A.D i f y|))
    (hD : ∀ i g, g ∈ smooth → A.D i g ∈ smooth)
    (hP : ∀ g, g ∈ smooth → P g ∈ smooth) (hT : ∀ g, g ∈ smooth → T g ∈ smooth)
    (hproj : ∀ g, g ∈ smooth → P (P g) = P g)
    (hDP : ∀ i g, g ∈ smooth → A.D i (P g) = P (A.D i g))
    (hDT : ∀ i g, g ∈ smooth → A.D i (T g) = T (A.D i g))
    (hcontract : ∀ g, g ∈ smooth → BddAbove (Set.range fun y ↦ |g y|) →
      ∀ y, |P g y| ≤ sSup (Set.range fun z ↦ |g z|))
    (hsquare : ∀ g, g ∈ smooth → Integrable (fun y ↦ g y ^ 2) μ)
    {q R a C B : ℝ} (hq : 1 ≤ q) (hR : 1 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hchart : η ≤ ENNReal.ofReal (R ^ a) • μ)
    (hsobolev : ∀ g, g ∈ smooth → |g x| ≤ B * ∑ j ∈ A.indices ℓ₀,
      unitaryHeckeL2 η (A.D j g))
    (horbit : ∀ g, g ∈ smooth → P g = 0 → unitaryHeckeL2 μ (T g) ≤
      C * q ^ (-(1 : ℝ) / 16) * ∑ i ∈ A.indices d, unitaryHeckeL2 μ (A.D i g)) :
    |T f x - T (P f) x| ≤
      (2 * B * C * (A.indices ℓ₀).card) * R ^ (a / 2) * q ^ (-(1 : ℝ) / 16) *
        unitaryHeckeCNorm A (d + ℓ₀) f := by
  let g := f - P f
  let S := unitaryHeckeCNorm A (d + ℓ₀) f
  have hg : g ∈ smooth := smooth.sub_mem hf (hP _ hf)
  have hcenter : P g = 0 := by rw [show g = f - P f from rfl, map_sub, hproj _ hf, sub_self]
  have hq' := zero_lt_one.trans_le hq
  have hR' := zero_lt_one.trans_le hR
  let size := fun k ↦ sSup (Set.range fun y ↦ |A.D k f y|)
  have hsum (j : ι) (hj : j ∈ A.indices ℓ₀) :
      ∑ i ∈ A.indices d, unitaryHeckeL2 μ (A.D i (A.D j g)) ≤
        2 * S := by
    classical
    calc
      _ ≤ ∑ i ∈ A.indices d, 2 * size (A.comp i j) := by
        refine sum_le_sum fun i hi ↦ ?_
        have hk := A.mem_comp hi hj
        rw [← A.apply_comp, show g = f - P f from rfl, map_sub, hDP _ _ hf]
        exact unitary_hecke_centered_l2 P x _ (hbounded _ hk)
          (hcontract _ (hD _ _ hf) (hbounded _ hk))
      _ ≤ 2 * S := by
        rw [← mul_sum, ← sum_image (A.comp_injective j).injOn]
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr fun i hi ↦ A.mem_comp hi hj) ?_) (by norm_num)
        intro i hi _
        exact (abs_nonneg _).trans (le_csSup (hbounded i hi) ⟨x, rfl⟩)
  have hterm (j : ι) (hj : j ∈ A.indices ℓ₀) :
      unitaryHeckeL2 η (A.D j (T g)) ≤
        √(R ^ a) * (C * q ^ (-(1 : ℝ) / 16) * (2 * S)) := by
    rw [hDT _ _ hg]
    have hzero : P (A.D j g) = 0 := by rw [← hDP _ _ hg, hcenter, map_zero]
    refine (unitary_hecke_chart_l2 (by positivity) hchart
      (hsquare _ (hT _ (hD _ _ hg)))).trans ?_
    exact mul_le_mul_of_nonneg_left ((horbit _ (hD _ _ hg) hzero).trans
      (mul_le_mul_of_nonneg_left (hsum j hj) (by positivity))) (sqrt_nonneg _)
  rw [← Pi.sub_apply, ← map_sub]
  refine (hsobolev _ (hT _ hg)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hterm) hB).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, sqrt_eq_rpow, ← rpow_mul hR'.le, ← div_eq_mul_one_div]
  unfold S
  ring

/-- A constant factor projection gives the mean as the Hecke main term. -/
theorem unitary_hecke_constant_main_term (x : X) (f : X → ℝ)
    (hconst : ∃ b : ℝ, P f = fun _ ↦ b)
    (hmean : (∫ y, P f y ∂μ) = ∫ y, f y ∂μ) (hone : T 1 = 1) :
    T (P f) x = ∫ y, f y ∂μ := by
  obtain ⟨b, hb⟩ := hconst
  have heq : P f = b • (1 : X → ℝ) := hb.trans (by ext; simp)
  rw [← hmean, heq, map_smul, hone]
  simp

variable {U : Type} [MeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]

/-- The bump measure on the identity chart acts on the enlarged cusp indicator. -/
noncomputable def unitaryHeckeBump (ν : Measure U) (act : U → X → X)
    (minimum : X → ℝ) (s : ℝ) (x : X) : ℝ :=
  ∫ u, {y | minimum y < s}.indicator (1 : X → ℝ) (act u x) ∂ν

omit [MeasurableSpace X] in
/-- The distortion bound makes the enlarged, averaged indicator a majorant. -/
theorem unitary_hecke_bump_majorant (act : U → X → X) (minimum : X → ℝ)
    {c r : ℝ} (hc : 0 < c) (hdist : ∀ᵐ u ∂ν, ∀ x, minimum (act u x) ≤ c * minimum x) :
    {x | minimum x < r}.indicator (1 : X → ℝ) ≤ unitaryHeckeBump ν act minimum (c * r) := by
  intro x
  unfold unitaryHeckeBump
  by_cases hx : minimum x < r
  · rw [Set.indicator_of_mem (show x ∈ {y | minimum y < r} from hx)]
    have heq : (∫ u, {y | minimum y < c * r}.indicator (1 : X → ℝ) (act u x) ∂ν) =
        ∫ _ : U, (1 : ℝ) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hdist] with u hu
      exact Set.indicator_of_mem (show act u x ∈ {y | minimum y < c * r} from
        (hu x).trans_lt (mul_lt_mul_of_pos_left hx hc)) (1 : X → ℝ)
    rw [heq]
    simp
  · rw [Set.indicator_of_not_mem (show x ∉ {y | minimum y < r} from hx)]
    exact integral_nonneg fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Fubini and invariance identify the mass of the bump average with the
volume of the enlarged cusp. -/
theorem unitary_hecke_bump_mass (act : U → X → X) (minimum : X → ℝ) (s : ℝ)
    (hs : MeasurableSet {x | minimum x < s})
    (hact : Measurable fun p : U × X ↦ act p.1 p.2)
    (hpres : ∀ᵐ u ∂ν, MeasurePreserving (act u) μ μ) :
    ∫ x, unitaryHeckeBump ν act minimum s x ∂μ = μ.real {x | minimum x < s} := by
  let I := {x | minimum x < s}.indicator (1 : X → ℝ)
  have hI : Measurable I := measurable_const.indicator hs
  have hint : Integrable (fun p : U × X ↦ I (act p.1 p.2)) (ν.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' (hI.comp hact).aestronglyMeasurable ?_
    refine ae_of_all _ fun p ↦ ?_
    by_cases hp : minimum (act p.1 p.2) < s
    · simp [I, hp]
    · simp [I, hp]
  change (∫ x, ∫ u, I (act u x) ∂ν ∂μ) = _
  rw [← integral_integral_swap (f := fun u x ↦ I (act u x)) hint]
  calc
    _ = ∫ _ : U, (∫ x, I x ∂μ) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hpres] with u hu
      rw [← integral_map_of_stronglyMeasurable hu.measurable hI.stronglyMeasurable, hu.map_eq]
    _ = _ := by simp [I, integral_indicator_one hs]

/-- When the enlarged radius exceeds one, the probability bound replaces
the small-radius cusp estimate. -/
theorem unitary_hecke_enlarged_cusp (minimum : X → ℝ) {a₀ K c r : ℝ}
    (ha : 0 < a₀) (hc : 0 < c) (hr : 0 < r)
    (hvol : ∀ s, 0 < s → s ≤ 1 → μ.real {x | minimum x < s} ≤ K * s ^ a₀) :
    μ.real {x | minimum x < c * r} ≤ max K 1 * c ^ a₀ * r ^ a₀ := by
  rw [mul_assoc, ← mul_rpow hc.le hr.le]
  by_cases hs : c * r ≤ 1
  · exact (hvol _ (mul_pos hc hr) hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · calc
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := measureReal_univ_eq_one
      _ ≤ _ := one_le_mul_of_one_le_of_one_le (le_max_right _ _)
        (one_le_rpow (le_of_not_ge hs) ha.le)

/-- Cusp-tail estimate from the pointwise estimate applied to the regularized
indicator. The constant projection comes from the factorwise dependence of
that average. -/
theorem unitary_hecke_cusp_tail (smooth : Submodule ℝ (X → ℝ)) (d ℓ₀ : ℕ)
    (x : X) (act : U → X → X) (minimum : X → ℝ)
    {q R a C B a₀ K c r L : ℝ} (hq : 1 ≤ q) (hR : 1 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ha : 0 < a₀) (hc : 0 < c) (hr : 0 < r)
    (hvol : ∀ s, 0 < s → s ≤ 1 → μ.real {y | minimum y < s} ≤ K * s ^ a₀)
    (hs : MeasurableSet {y | minimum y < c * r})
    (hact : Measurable fun p : U × X ↦ act p.1 p.2)
    (hpres : ∀ᵐ u ∂ν, MeasurePreserving (act u) μ μ)
    (hdist : ∀ᵐ u ∂ν, ∀ y, minimum (act u y) ≤ c * minimum y)
    (hbump : unitaryHeckeBump ν act minimum (c * r) ∈ smooth)
    (hbounded : ∀ i ∈ A.indices (d + ℓ₀), BddAbove
      (Set.range fun y ↦ |A.D i (unitaryHeckeBump ν act minimum (c * r)) y|))
    (hL : unitaryHeckeCNorm A (d + ℓ₀) (unitaryHeckeBump ν act minimum (c * r)) ≤ L)
    (hconst : ∃ b : ℝ, P (unitaryHeckeBump ν act minimum (c * r)) = fun _ ↦ b)
    (hmean : ∀ g, g ∈ smooth → (∫ y, P g y ∂μ) = ∫ y, g y ∂μ)
    (hpositive : ∀ g, 0 ≤ g → 0 ≤ T g) (hone : T 1 = 1)
    (hD : ∀ i g, g ∈ smooth → A.D i g ∈ smooth)
    (hP : ∀ g, g ∈ smooth → P g ∈ smooth) (hT : ∀ g, g ∈ smooth → T g ∈ smooth)
    (hproj : ∀ g, g ∈ smooth → P (P g) = P g)
    (hDP : ∀ i g, g ∈ smooth → A.D i (P g) = P (A.D i g))
    (hDT : ∀ i g, g ∈ smooth → A.D i (T g) = T (A.D i g))
    (hcontract : ∀ g, g ∈ smooth → BddAbove (Set.range fun y ↦ |g y|) →
      ∀ y, |P g y| ≤ sSup (Set.range fun z ↦ |g z|))
    (hsquare : ∀ g, g ∈ smooth → Integrable (fun y ↦ g y ^ 2) μ)
    (hchart : η ≤ ENNReal.ofReal (R ^ a) • μ)
    (hsobolev : ∀ g, g ∈ smooth → |g x| ≤ B * ∑ j ∈ A.indices ℓ₀,
      unitaryHeckeL2 η (A.D j g))
    (horbit : ∀ g, g ∈ smooth → P g = 0 → unitaryHeckeL2 μ (T g) ≤
      C * q ^ (-(1 : ℝ) / 16) * ∑ i ∈ A.indices d, unitaryHeckeL2 μ (A.D i g)) :
    T ({y | minimum y < r}.indicator 1) x ≤ max K 1 * c ^ a₀ * r ^ a₀ +
      (2 * B * C * (A.indices ℓ₀).card) * R ^ (a / 2) * q ^ (-(1 : ℝ) / 16) * L := by
  let f := unitaryHeckeBump ν act minimum (c * r)
  have hmajor : {y | minimum y < r}.indicator (1 : X → ℝ) ≤ f :=
    unitary_hecke_bump_majorant act minimum hc hdist
  have hmono := hpositive _ (sub_nonneg.mpr hmajor) x
  rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_nonneg] at hmono
  have hmain : T (P f) x = μ.real {y | minimum y < c * r} :=
    (unitary_hecke_constant_main_term P T x f hconst (hmean _ hbump) hone).trans
      (unitary_hecke_bump_mass act minimum _ hs hact hpres)
  have heval := unitary_hecke_evaluation A P T smooth d ℓ₀ x f hbump hbounded hD hP hT
    hproj hDP hDT hcontract hsquare hq hR hC hB hchart hsobolev horbit
  have hq' := zero_lt_one.trans_le hq
  have hR' := zero_lt_one.trans_le hR
  calc
    _ ≤ T f x := hmono
    _ ≤ T (P f) x + |T f x - T (P f) x| := by linarith [le_abs_self (T f x - T (P f) x)]
    _ ≤ _ := by
      rw [hmain] at heval ⊢
      exact add_le_add (unitary_hecke_enlarged_cusp minimum ha hc hr hvol)
        (heval.trans (mul_le_mul_of_nonneg_left hL (by positivity)))

end Manin
