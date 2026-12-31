import Manin.BigScale
import Manin.Tail
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed

/-! Proposition 11.1. The measure may include a nonnegative local test.
The bound is on the weighted unit slabs of log-height. Summing the
unweighted estimates also gives finiteness of all height balls. -/
namespace Manin

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {h : Y → ℝ}
    {a M : ℝ} {b : ℕ}

def BigSlabBound (μ : Measure Y) (h : Y → ℝ) (a : ℝ) (b : ℕ) (M : ℝ) : Prop :=
  ∀ᶠ B : ℝ in atTop, ∀ u : ℝ, u ≤ 0 →
    IntegrableOn (fun y => Real.exp (-a * h y))
      ((fun y => h y - Real.log B) ⁻¹' Icc (u-1) u) μ ∧
    (∫ y in (fun y => h y - Real.log B) ⁻¹' Icc (u-1) u, Real.exp (-a * h y) ∂μ) ≤
      M * Real.log B ^ (b-1)

theorem big_slab_mass (hh : Measurable h) (ha : 0 < a)
    (hs : BigSlabBound μ h a b M) :
    ∀ᶠ B : ℝ in atTop, ∀ u : ℝ, u ≤ 0 →
      μ ((fun y => h y - Real.log B) ⁻¹' Icc (u-1) u) ≤
        ENNReal.ofReal (M * bigScale a b B * Real.exp (a * u)) := by
  filter_upwards [hs, eventually_gt_atTop (1 : ℝ)] with B hB hB' u hu
  let S := (fun y => h y - Real.log B) ⁻¹' Icc (u-1) u
  have hm : MeasurableSet S := (hh.sub measurable_const) measurableSet_Icc
  let c := Real.exp (a * (u + Real.log B))
  have hc : 0 < c := Real.exp_pos _
  obtain ⟨hi,hbound⟩ := hB u hu
  have hi' : Integrable (fun y => c * Real.exp (-a * h y)) (μ.restrict S) :=
    Integrable.const_mul hi c
  have hle : ∀ᵐ y ∂μ.restrict S, (1 : ℝ) ≤ c * Real.exp (-a * h y) := by
    refine (ae_restrict_mem hm).mono fun y hy => ?_
    have hyl : h y - Real.log B ≤ u := hy.2
    unfold c
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hyl) ha.le]
  have hone : IntegrableOn (fun _ => (1 : ℝ)) S μ :=
    hi'.mono' aestronglyMeasurable_const (by simpa only [norm_one] using hle)
  have hfin := (integrableOn_const.mp hone).resolve_left one_ne_zero
  rw [← ofReal_measureReal hfin.ne]
  apply ENNReal.ofReal_le_ofReal
  calc
    μ.real S = ∫ _ in S, (1 : ℝ) ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_one]
    _ ≤ ∫ y in S, c * Real.exp (-a * h y) ∂μ := integral_mono_ae hone hi' hle
    _ = c * ∫ y in S, Real.exp (-a * h y) ∂μ := integral_const_mul _ _
    _ ≤ c * (M * Real.log B ^ (b-1)) := mul_le_mul_of_nonneg_left hbound hc.le
    _ = M * bigScale a b B * Real.exp (a * u) := by
      rw [bigScale, Real.rpow_def_of_pos (zero_lt_one.trans hB')]
      unfold c
      rw [mul_add,Real.exp_add,mul_comm a (Real.log B)]
      ring

theorem big_slab_tail (hh : Measurable h) (ha : 0 < a) (hM : 0 ≤ M)
    (hs : BigSlabBound μ h a b M) :
    ∀ᶠ B : ℝ in atTop, ∀ u : ℝ, u ≤ 0 →
      μ ((fun y => h y - Real.log B) ⁻¹' Iic u) ≤
        ENNReal.ofReal (M / (1 - Real.exp (-a)) * Real.exp (a * u) * bigScale a b B) := by
  filter_upwards [big_slab_mass hh ha hs, eventually_gt_atTop (1 : ℝ)] with B hB hB' u hu
  let z := fun y => h y - Real.log B
  let S := fun k : ℕ => z ⁻¹' Icc (u - k - 1) (u - k)
  have hcov : z ⁻¹' Iic u ⊆ ⋃ k : ℕ, S k := by
    intro y hy
    have hle : z y ≤ u := hy
    refine mem_iUnion.mpr ⟨⌊u - z y⌋₊, ?_⟩
    have hlo := Nat.floor_le (sub_nonneg.mpr hle)
    have hhi := Nat.lt_floor_add_one (u - z y)
    change u - ↑⌊u - z y⌋₊ - 1 ≤ z y ∧ z y ≤ u - ↑⌊u - z y⌋₊
    constructor <;> linarith
  let r := Real.exp (-a)
  let C := M * bigScale a b B * Real.exp (a * u)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg hM (big_scale_pos a b hB').le) (Real.exp_pos _).le
  have hsum : Summable (fun k : ℕ => C * r^k) :=
    (summable_geometric_of_lt_one hr hr').mul_left C
  refine (measure_mono hcov).trans ((measure_iUnion_le S).trans ?_)
  calc
    (∑' k : ℕ, μ (S k)) ≤ ∑' k : ℕ, ENNReal.ofReal (C * r^k) := by
      refine ENNReal.tsum_le_tsum fun k => (hB (u-k) (sub_nonpos.mpr
        (hu.trans (Nat.cast_nonneg k)))).trans_eq ?_
      unfold C r
      rw [mul_sub,sub_eq_add_neg,Real.exp_add,← Real.exp_nat_mul]
      rw [show -(a * (k : ℝ)) = k * (-a) by ring, ← mul_assoc (M * bigScale a b B)]
    _ = ENNReal.ofReal (∑' k : ℕ, C * r^k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hc (pow_nonneg hr k)) hsum).symm
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr']
      unfold C r
      congr 1
      ring

theorem big_slab_finite (hh : Measurable h) (ha : 0 < a) (hM : 0 ≤ M)
    (hs : BigSlabBound μ h a b M) (c : ℝ) : μ {y | h y ≤ c} < ⊤ := by
  obtain ⟨B,hB,hc⟩ := ((big_slab_tail hh ha hM hs).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop c))).exists
  refine lt_of_le_of_lt ((measure_mono ?_).trans (hB 0 le_rfl)) ENNReal.ofReal_lt_top
  exact fun y hy => sub_nonpos.mpr (le_trans (show h y ≤ c from hy) hc)

/-- Use the §4 exponential tail criterion with lower endpoint −n/a. -/
theorem big_slab_transfer (hh : Measurable h) (ha : 0 < a) (hM : 0 ≤ M)
    (hs : BigSlabBound μ h a b M) {L : ℝ}
    (hi : ∀ n : ℕ, 0 < n → Tendsto (fun B : ℝ =>
        μ.real ((fun y => h y - Real.log B) ⁻¹' Icc (-(n : ℝ) / a) 0) / bigScale a b B)
        atTop (𝓝 ((1 - Real.exp (-(n : ℝ))) * L))) :
    Tendsto (fun B : ℝ => μ.real {y | h y ≤ Real.log B} / bigScale a b B) atTop (𝓝 L) := by
  let C := M / (1 - Real.exp (-a))
  have hC : 0 ≤ C := div_nonneg hM (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)))
  apply Filter.tendsto_ofReal_iff.mp
  refine tendsto_of_exp_tail (C := C) (G := fun n B =>
    ((μ.real ((fun y => h y - Real.log B) ⁻¹' Icc (-(n : ℝ) / a) 0) /
      bigScale a b B : ℝ) : ℂ)) ?_ ?_
  · intro n hn
    simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
      using (hi n hn).ofReal
  intro n _
  filter_upwards [big_slab_tail hh ha hM hs, eventually_gt_atTop (1 : ℝ)] with B hB hB'
  let u := -(n : ℝ) / a
  let z := fun y => h y - Real.log B
  let S := {y | h y ≤ Real.log B}
  let T := z ⁻¹' Icc u 0
  let U := z ⁻¹' Iic u
  have hu : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) ha.le
  have he : a * u = -(n : ℝ) := mul_div_cancel₀ _ ha.ne'
  have hT : T ⊆ S := fun y hy => sub_nonpos.mp hy.2
  have hU : U ⊆ S := fun y hy => sub_nonpos.mp (le_trans (show z y ≤ u from hy) hu)
  have hST : S ⊆ T ∪ U := by
    intro y hy
    rcases le_total (z y) u with hy' | hy'
    · exact Or.inr hy'
    · exact Or.inl ⟨hy', sub_nonpos.mpr hy⟩
  have hfin : μ S < ⊤ := big_slab_finite hh ha hM hs _
  have hlo : μ.real T ≤ μ.real S := measureReal_mono hT hfin.ne
  have hhi : μ.real S ≤ μ.real T + μ.real U :=
    (measureReal_mono hST ((measure_mono (union_subset hT hU)).trans_lt hfin).ne).trans
      (measureReal_union_le T U)
  have hscale := big_scale_pos a b hB'
  have hu' : μ.real U ≤ C * Real.exp (-(n : ℝ)) * bigScale a b B := by
    have hle := hB u hu
    rw [he] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) hscale.le))
  change ‖((μ.real S / bigScale a b B : ℝ) : ℂ) -
    ((μ.real T / bigScale a b B : ℝ) : ℂ)‖ ≤ C * Real.exp (-(n : ℝ))
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlo) hscale.le), div_le_iff₀ hscale]
  exact (sub_le_iff_le_add'.mpr hhi).trans hu'

end Manin
