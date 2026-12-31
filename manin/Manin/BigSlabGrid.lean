import Manin.BigOrthant
import Manin.BigSlabs
import Manin.BumpMeasure
import Manin.SlabGrid
import Manin.VolumeBound

/-! Proposition 11.1. Up to log-height L, the transverse coordinates
are in a cube of radius O(L). A unit slab requires only O(L^n) balls
of fixed radius, independently of its depth below the cutoff. -/

namespace Manin

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {n : ℕ} (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)

/-- Uniform transverse support from a fixed lower bound in each coordinate. -/
theorem big_orthant_bound (r : Fin (n+1) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin (n+1) → ℝ) (L : ℝ), r ≤ x → 1 ≤ L →
      (∑ j, ℓ j * x j) ≤ L → ‖(bigOrthantChart ℓ hℓ x).1‖ ≤ C * L := by
  let R := ∑ j, |ℓ j * r j|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + R,add_nonneg zero_le_one hR,?_⟩
  intro x L hx hL hs
  have hL' := zero_le_one.trans hL
  have hRL := le_mul_of_one_le_right hR hL
  have hn (j) : 0 ≤ ℓ j * x j + |ℓ j * r j| := by
    linarith only [mul_le_mul_of_nonneg_left (hx j) (hℓ j).le,neg_le_abs (ℓ j * r j)]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg zero_le_one hR) hL')).mpr ?_
  intro i
  change ‖ℓ i.succ * x i.succ‖ ≤ (1 + R) * L
  have hb : ℓ i.succ * x i.succ + |ℓ i.succ * r i.succ| ≤ L + R := by
    refine (Finset.single_le_sum (f := fun j => ℓ j * x j + |ℓ j * r j|)
      (fun j _ => hn j) (Finset.mem_univ i.succ)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add hs le_rfl
  have hi : |ℓ i.succ * r i.succ| ≤ R :=
    Finset.single_le_sum (f := fun j => |ℓ j * r j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i.succ)
  rw [Real.norm_eq_abs,abs_le,add_mul,one_mul]
  constructor
  · linarith only [hRL,hL',hi,hn i.succ]
  · linarith only [hRL,hb,abs_nonneg (ℓ i.succ * r i.succ)]

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Finite mass for a restricted positive density gives both integrability
and its actual integral. No finiteness of the original measure is required. -/
theorem big_grid_weight {f : Y → ℝ} {S : Set Y} (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hs : MeasurableSet S) (hfin : bumpMeasure μ f S < ⊤) :
    IntegrableOn f S μ ∧ (∫ y in S, f y ∂μ) = (bumpMeasure μ f).real S := by
  have htop : ∀ᵐ y ∂μ.restrict S, ENNReal.ofReal (f y) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have ht : (fun y => (ENNReal.ofReal (f y)).toReal • (1 : ℝ)) = f := by
    funext y
    rw [ENNReal.toReal_ofReal (hn y),smul_eq_mul,mul_one]
  have hi : Integrable (fun _ => (1 : ℝ)) ((bumpMeasure μ f).restrict S) :=
    integrableOn_const.mpr (Or.inr hfin)
  rw [bumpMeasure,restrict_withDensity hs,integrable_withDensity_iff_integrable_smul'
    hf.ennreal_ofReal htop,ht] at hi
  refine ⟨hi,?_⟩
  have he : (∫ _y in S, (1 : ℝ) ∂bumpMeasure μ f) = (bumpMeasure μ f).real S := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [bumpMeasure,restrict_withDensity hs,integral_withDensity_eq_integral_toReal_smul
    hf.ennreal_ofReal htop,ht] at he
  exact he

variable {u : Y → Fin (n+1) → ℝ} {r : Fin (n+1) → ℝ} {h : Y → ℝ} {a : ℝ}

include hℓ in
theorem big_slab_of_boxes (hu : Measurable u) (hr : ∀ y, r ≤ u y)
    (hh : ∀ y, h y = ∑ j, ℓ j * u y j)
    (hb : VolumeBoxBound (bumpMeasure μ (fun y => Real.exp (-a * h y))) u) :
    ∃ M : ℝ, 0 ≤ M ∧ BigSlabBound μ h a (n+1) M := by
  classical
  let e := bigOrthantChart ℓ hℓ
  let ν := bumpMeasure μ (fun y => Real.exp (-a * h y))
  have hm : Measurable h := by
    rw [funext hh]
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_pi_apply j).comp hu)
  have hf : Measurable (fun y => Real.exp (-a * h y)) := (measurable_const.mul hm).exp
  obtain ⟨C,hC,hbound⟩ := big_orthant_bound ℓ hℓ r
  obtain ⟨D,hD,hbox⟩ := hb ‖e.symm.toContinuousLinearMap‖
  refine ⟨D.toReal * (2 * C + 1) ^ n,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with B hB z hz
  let L := Real.log B
  have hL : 0 ≤ L := zero_le_one.trans hB
  let S := (fun y => h y - L) ⁻¹' Icc (z-1) z
  have hs : MeasurableSet S := (hm.sub measurable_const) measurableSet_Icc
  obtain ⟨T,hT,hgrid⟩ := unitGridCover n (mul_nonneg hC hL)
  let A := fun t => u ⁻¹' Metric.closedBall (e.symm (t,L+z)) ‖e.symm.toContinuousLinearMap‖
  have hcov : S ⊆ ⋃ t ∈ T, A t := by
    intro y hy
    change z - 1 ≤ h y - L ∧ h y - L ≤ z at hy
    have hx : (∑ j, ℓ j * u y j) ≤ L := by
      rw [← hh y]
      linarith only [hy.2,hz]
    obtain ⟨t,ht,hclose⟩ := hgrid _ (hbound _ L (hr y) hB hx)
    refine mem_iUnion₂.mpr ⟨t,ht,mem_chart_closedBall e hclose ?_⟩
    rw [abs_le,show (e (u y)).2 = h y from
      (big_orthant_height ℓ hℓ (u y)).trans (hh y).symm]
    constructor <;> linarith only [hy.1,hy.2]
  have hfin : ν (⋃ t ∈ T, A t) < ⊤ :=
    measure_biUnion_lt_top (f := A) T.finite_toSet (fun t _ =>
      (hbox (e.symm (t,L+z))).trans_lt hD.lt_top)
  obtain ⟨hi,he⟩ := big_grid_weight (μ := μ) hf (fun _ => (Real.exp_pos _).le) hs
    ((measure_mono hcov).trans_lt hfin)
  refine ⟨hi,he.le.trans ?_⟩
  have hA (t) (_ : t ∈ T) : ν.real (A t) ≤ D.toReal :=
    ENNReal.toReal_mono hD (hbox (e.symm (t,L+z)))
  refine (measureReal_mono hcov hfin.ne).trans ((measureReal_biUnion_finset_le T A).trans
    ((Finset.sum_le_sum hA).trans ?_))
  have hcard : (T.card : ℝ) ≤ ((2 * C + 1) * L) ^ n := by
    refine hT.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [add_mul,one_mul,mul_assoc]
    exact add_le_add le_rfl hB
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm (T.card : ℝ),Nat.add_sub_cancel,mul_assoc,
    ← mul_pow]
  exact mul_le_mul_of_nonneg_left hcard ENNReal.toReal_nonneg

end Manin
