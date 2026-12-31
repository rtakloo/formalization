import Manin.BigTestSlab
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Proposition 11.1. Normalize a bounded nonnegative test by the untested
volume. The local test integrals can vanish, including at several places. -/
namespace Manin

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

variable {Y J Ω : Type*} [MeasurableSpace Y] [Fintype J]
    {μ : Measure Y} {H : Y → ℝ} {a M m : ℝ}
    {ℓ ρ : J → ℝ} {I T : Ω → ℝ} {ζ : J → Ω → ℝ}
    (hH : ∀ y, 0 < H y) (hm : Measurable H) (ha : 0 < a)
    (hℓ : ∀ j, 0 < ℓ j) (hρ : ∀ j, 0 < ρ j)
    (hI : ∀ v, 0 < I v) (hζ : ∀ j v, 0 < ζ j v)
    (he : Summable fun v => ‖bigEulerFactor I ζ v - 1‖)
    (hvol : m = 1 / ((Nat.factorial (Fintype.card J - 1) : ℝ) * ∏ j, ℓ j))
    (hM : 0 ≤ M) (hs : BigSlabBound μ (fun y => Real.log (H y)) a (Fintype.card J) M)
    (hv : BigAngularTests μ (fun y => Real.log (H y)) a (Fintype.card J) (bigLeading ρ I ζ * m))

include hH hm ha hℓ hρ hI hζ he hvol hM hs hv

theorem big_test_limit (s : Finset Ω) (ht : ∀ v ∉ s, T v = I v) (htn : ∀ v ∈ s, 0 ≤ T v)
    {φ : Y → ℝ} {C : ℝ} (hf : Measurable φ) (hn : ∀ y, 0 ≤ φ y)
    (hc : 0 ≤ C) (hb : ∀ y, φ y ≤ C)
    (hw : BigTestAngular μ H φ a (Fintype.card J) (bigLeading ρ T ζ * m)) :
    Tendsto (fun B : ℝ => (∫ y in {y | H y ≤ B}, φ y ∂μ) / μ.real {y | H y ≤ B})
      atTop (𝓝 (∏ v ∈ s, T v / I v)) := by
  have hpos : 0 ≤ bigLeading ρ T ζ * m := by
    unfold bigLeading
    rw [(big_euler_tested hI hζ he s ht).tprod_eq,hvol]
    exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => (hρ j).le)
      (mul_nonneg (big_euler_product hI hζ he).2.le
        (Finset.prod_nonneg fun v hv' => div_nonneg (htn v hv') (hI v).le)))
      (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun j _ => (hℓ j).le)))
  have hW := big_test_height_limit hH hm ha hM hs hf hn hc hb hpos hw
  have hV := (big_volume_asymptotic hH hm ha hℓ hρ hI hζ he hvol hM hs hv).2.2.1
  have heq : bigLeading ρ T ζ * m / a = bigConstant a ℓ ρ T ζ := by
    rw [← big_constant_simplex a ℓ ρ T ζ hvol,one_div,div_eq_mul_inv]
  rw [heq,big_constant_eq_leading] at hW
  rw [big_constant_eq_leading] at hV
  exact big_local_ratio ha hℓ hρ hI hζ he s ht
    (W := fun B => ∫ y in {y | H y ≤ B}, φ y ∂μ)
    (V := fun B => μ.real {y | H y ≤ B}) hW hV

theorem big_product_test_limit {X : Ω → Type*} [∀ v, MeasurableSpace (X v)]
    [∀ v, TopologicalSpace (X v)] [∀ v, OpensMeasurableSpace (X v)]
    (s : Finset Ω) (π : ∀ v, Y → X v) (hπ : ∀ v ∈ s, Measurable (π v))
    (f : ∀ v, X v →ᵇ ℝ) (hn : ∀ v ∈ s, ∀ x, 0 ≤ f v x)
    (P : ∀ v, Measure (X v)) (ht : ∀ v ∉ s, T v = I v)
    (hts : ∀ v ∈ s, T v = I v * ∫ x, f v x ∂P v)
    (hw : BigTestAngular μ H (fun y => ∏ v ∈ s, f v (π v y)) a (Fintype.card J)
      (bigLeading ρ T ζ * m)) :
    Tendsto (fun B : ℝ => (∫ y in {y | H y ≤ B}, ∏ v ∈ s, f v (π v y) ∂μ) /
        μ.real {y | H y ≤ B}) atTop (𝓝 (∏ v ∈ s, ∫ x, f v x ∂P v)) := by
  have htn (v) (h : v ∈ s) : 0 ≤ T v := by
    rw [hts v h]
    exact mul_nonneg (hI v).le (integral_nonneg (hn v h))
  have hprod : (∏ v ∈ s, ∫ x, f v x ∂P v) = ∏ v ∈ s, T v / I v := by
    refine Finset.prod_congr rfl fun v h => ?_
    rw [hts v h,mul_div_cancel_left₀ _ (hI v).ne']
  rw [hprod]
  refine big_test_limit hH hm ha hℓ hρ hI hζ he hvol hM hs hv s ht htn
    (φ := fun y => ∏ v ∈ s, f v (π v y)) (C := ∏ v ∈ s, ‖f v‖) ?_ ?_ ?_ ?_ hw
  · exact Finset.measurable_prod (f := fun v y => f v (π v y)) s fun v h =>
      (f v).continuous.measurable.comp (hπ v h)
  · exact fun y => Finset.prod_nonneg fun v h => hn v h (π v y)
  · exact Finset.prod_nonneg fun v _ => norm_nonneg _
  · intro y
    refine Finset.prod_le_prod (fun v h => hn v h (π v y)) fun v h => ?_
    rw [← Real.norm_of_nonneg (hn v h (π v y))]
    exact (f v).norm_coe_le_norm _

theorem big_compact_test_limit {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (v : Ω) {π : Y → X} (hπ : Measurable π)
    {f : X → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (P : Measure X) (ht : ∀ w, w ≠ v → T w = I w)
    (htv : T v = I v * ∫ x, f x ∂P)
    (hw : BigTestAngular μ H (fun y => f (π y)) a (Fintype.card J) (bigLeading ρ T ζ * m)) :
    Tendsto (fun B : ℝ => (∫ y in {y | H y ≤ B}, f (π y) ∂μ) / μ.real {y | H y ≤ B})
      atTop (𝓝 (∫ x, f x ∂P)) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hf
  have ht' : ∀ w ∉ ({v} : Finset Ω), T w = I w := fun w h =>
    ht w (fun heq => h (Finset.mem_singleton.mpr heq))
  have htn : ∀ w ∈ ({v} : Finset Ω), 0 ≤ T w := by
    intro w h
    rw [Finset.mem_singleton.mp h,htv]
    exact mul_nonneg (hI v).le (integral_nonneg hn)
  have hb : ∀ y, f (π y) ≤ |C| := by
    intro y
    rw [← Real.norm_of_nonneg (hn (π y))]
    exact (hC (π y)).trans (le_abs_self C)
  have h := big_test_limit hH hm ha hℓ hρ hI hζ he hvol hM hs hv {v} ht' htn
    (φ := fun y => f (π y)) (hf.measurable.comp hπ) (fun y => hn (π y)) (abs_nonneg _) hb hw
  rw [Finset.prod_singleton,htv,mul_div_cancel_left₀ _ (hI v).ne'] at h
  exact h

end Manin
