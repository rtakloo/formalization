import HilbertUpperCharacter
import HilbertAbsoluteSeries
import HilbertAdelicTrace

/-! Unfold the first additive variable for each fixed second variable. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped ENNReal
variable {F : Type} [Field F] [NumberField F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F U
attribute [local instance] adelicMeas adelicBorel fieldMeas addA

local instance axisAction : AddAction F U where
  vadd b x := ι b + x
  zero_vadd x := by change ι 0 + x = x; simp
  add_vadd a b x := by change ι (a+b) + x = ι a + (ι b + x); simp [add_assoc]
local instance axisConst : MeasurableConstVAdd F U :=
  ⟨fun b => measurable_const_add (ι b)⟩
local instance axisMeas : MeasurableVAdd F U := ⟨fun _ => measurable_of_countable _⟩
local instance axisInv (μ : Measure U) [μ.IsAddLeftInvariant] : VAddInvariantMeasure F U μ :=
  ⟨fun b s _ => measure_preimage_add μ (ι b) s⟩

variable {μ : Measure (AdeleRing (𝓞 F) F)} [μ.IsAddLeftInvariant] {s : Set (AdeleRing (𝓞 F) F)}

theorem axis_mass (h : IsAddFundamentalDomain F s μ)
    (g : U → ℂ) (hg : Integrable g μ) :
    Integrable (fun x => ∑' b : F, g (ι b + x)) (μ.restrict s) ∧
    (∫ x in s, ‖∑' b : F, g (ι b + x)‖ ∂μ) ≤ ∫ x, ‖g x‖ ∂μ := by
  let f := fun (b : F) (x : U) => g (b +ᵥ x)
  have hi (b) : Integrable (f b) (μ.restrict s) :=
    (((measurePreserving_vadd b μ).integrable_comp hg.aestronglyMeasurable).mpr hg).integrableOn
  have he : (∫⁻ x in s, ∑' b, ‖f b x‖ₑ ∂μ) = ∫⁻ x, ‖g x‖ₑ ∂μ := by
    rw [lintegral_tsum (fun b => (hi b).aestronglyMeasurable.enorm)]
    exact (h.lintegral_eq_tsum'' (fun x => ‖g x‖ₑ)).symm
  have hs : Summable (fun b => (∫⁻ x in s, ‖f b x‖ₑ ∂μ).toReal) :=
    ENNReal.summable_toReal (by rw [← h.lintegral_eq_tsum'' (fun x => ‖g x‖ₑ)]; exact hg.hasFiniteIntegral.ne)
  have ht := absolute_series f hi (hs.congr fun b =>
    (integral_norm_eq_lintegral_enorm (hi b).aestronglyMeasurable).symm)
  refine ⟨ht,?_⟩
  change (∫ x in s, ‖∑' b, f b x‖ ∂μ) ≤ _
  rw [integral_norm_eq_lintegral_enorm ht.aestronglyMeasurable,
    integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable]
  apply ENNReal.toReal_mono hg.hasFiniteIntegral.ne
  rw [← he]
  apply lintegral_mono_ae
  have hn := ae_lt_top' (AEMeasurable.ennreal_tsum (fun b =>
    (hi b).aestronglyMeasurable.enorm)) (he.symm ▸ hg.hasFiniteIntegral.ne :
      (∫⁻ x in s, ∑' b, ‖f b x‖ₑ ∂μ) ≠ ∞)
  filter_upwards [hn] with x hx
  have hh : Summable fun b => ‖f b x‖ := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx.ne
  simp only [← ofReal_norm_eq_enorm,← ENNReal.ofReal_tsum_of_nonneg (fun b => norm_nonneg (f b x)) hh]
  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hh)

theorem upper_fiber (h : IsAddFundamentalDomain F s μ)
    (ψ f : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ b : F, ψ (ι b) = 1) (hn : ∀ z, ‖ψ z‖ = 1)
    (hi : Integrable (fun x => ψ (-x) * f x) μ) (r : Fˣ) (y : U) :
    Integrable (fun x => upperSeries ψ f r (x,y)) (μ.restrict s) ∧
    (∫ x in s, ‖upperSeries ψ f r (x,y)‖ ∂μ) ≤ (∫ x, ‖f x‖ ∂μ) ∧
    (∫ x in s, upperSeries ψ f r (x,y) ∂μ) =
      ψ ((1-ι (r:F))*y) * ∫ x, ψ (-x) * f x ∂μ := by
  let g := fun x => ψ (-x) * f x
  let t := ι (r:F) * y
  let c := ψ ((1-ι (r:F))*y)
  have hg : Integrable (fun x => g (x-t)) μ :=
    ((measurePreserving_sub_right μ t).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he (x : U) : upperSeries ψ f r (x,y) = c * ∑' b : F, g (ι b + x - t) := by
    unfold upperSeries
    dsimp only
    rw [← tsum_mul_left,← tsum_mul_left]
    apply tsum_congr
    intro b
    unfold g c
    rw [← mul_assoc,← ha,show (1-ι (r:F))*y + -(ι b + x - t) =
      ι (-b) + (y-x) by unfold t; rw [map_neg]; ring,ha,hp,one_mul]
  obtain ⟨hi',hb⟩ := axis_mass h _ hg
  simp only [he]
  refine ⟨hi'.const_mul c,?_,?_⟩
  · simp only [norm_mul,show ‖c‖ = 1 from hn _,one_mul]
    refine hb.trans_eq ?_
    rw [integral_sub_right_eq_self (fun x => ‖g x‖) t]
    simp only [g,norm_mul,hn,one_mul]
  · rw [integral_const_mul]
    exact congrArg (c * ·) ((unfold_free h hg).trans (integral_sub_right_eq_self g t))

theorem upper_unfold (h : IsAddFundamentalDomain F s μ)
    [IsFiniteMeasure (μ.restrict s)] (vol : (μ.restrict s).real Set.univ = 1)
    (ψ f : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ b : F, ψ (ι b) = 1) (hn : ∀ z, ‖ψ z‖ = 1)
    (hi : Integrable (fun x => ψ (-x) * f x) μ) (r : Fˣ)
    (hm : AEStronglyMeasurable (upperSeries ψ f r) ((μ.restrict s).prod (μ.restrict s))) :
    let ν := μ.restrict s
    Integrable (upperSeries ψ f r) (ν.prod ν) ∧
    (∫ z, ‖upperSeries ψ f r z‖ ∂ν.prod ν) ≤ (∫ x, ‖f x‖ ∂μ) ∧
    (r = 1 → (∫ z, upperSeries ψ f r z ∂ν.prod ν) = ∫ x, ψ (-x) * f x ∂μ) := by
  intro ν
  have H := upper_fiber h ψ f ha hp hn hi r
  have hg : Integrable (upperSeries ψ f r) (ν.prod ν) := by
    refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall fun y => (H y).1,?_⟩
    refine (integrable_const (μ := ν) (∫ x, ‖f x‖ ∂μ)).mono'
      hm.norm.prod_swap.integral_prod_right' (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (H y).2.1
  refine ⟨hg,?_,?_⟩
  · rw [integral_prod_symm _ hg.norm]
    refine (integral_mono hg.integral_norm_prod_right (integrable_const _)
      (fun y => (H y).2.1)).trans_eq ?_
    rw [integral_const,show ν.real Set.univ = 1 from vol,one_smul]
  · intro hr
    rw [integral_prod_symm _ hg]
    rw [show (fun y => ∫ x, upperSeries ψ f r (x,y) ∂ν) = _ from funext fun y => (H y).2.2]
    simp only [hr,Units.val_one,map_one,sub_self,zero_mul,
      show ψ 0 = 1 by simpa using hp 0,one_mul,integral_const,
      show ν.real Set.univ = 1 from vol,one_smul]

end QuadraticTwists.Hilbert.Hecke
