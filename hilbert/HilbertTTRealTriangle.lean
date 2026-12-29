import HilbertMixedNormFactors
import HilbertTTRadialTransform
import HilbertTTTriangleUnfold
import HilbertRealDecay

/-! §26, v1 lines 5873–5888. Takloo-Bighash's change of variables in the
absolute triangular integrals, with explicit constants. We use the signed
computation of HilbertTTRadialTransform for the same four real matrices. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory NumberField
open scoped ENNReal Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

theorem tt_upper_triangle_norm {h : ℕ} (hh : 2 ≤ h) (z v : ℝ) (hv : 0 < v) :
    ‖realProjector (2*h-1) !![v,z;0,1]‖ =
      realDegree (2*h-1) * (4*v / (z^2 + (1+v)^2))^h := by
  have hd : (!![v,z;0,1] : RealMat).det = v := by simp [Matrix.det_fin_two]
  have he : ‖realDen !![v,z;0,1]‖^2 = z^2+(1+v)^2 := by
    rw [realDen_sq,hd]
    simp [frobSq]
    ring
  rw [projector_norm _ (hd.symm ▸ hv : 0 < (!![v,z;0,1] : RealMat).det),hd,
    show 2*h-1+1=2*h by omega,pow_mul,div_pow,he,mul_pow,Real.sq_sqrt hv.le]
  norm_num

theorem tt_upper_triangle_scale {h : ℕ} (hh : 2 ≤ h) (z v : ℝ) :
    (1+|z|)^h * ‖realProjector (2*h-1) !![(1+|z|)*v,z;0,1]‖ ≤
      2^h * ‖realProjector (2*h-1) !![v,0;0,1]‖ := by
  let a := 1+|z|
  have ha : 0 < a := by unfold a; positivity
  by_cases hv : 0 < v
  · rw [tt_upper_triangle_norm hh z _ (mul_pos ha hv),tt_upper_triangle_norm hh 0 _ hv,
      mul_left_comm,mul_left_comm ((2:ℝ)^h),← mul_pow,← mul_pow,zero_pow (by decide : 2 ≠ 0),zero_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold realDegree; positivity)
    apply pow_le_pow_left₀ (by positivity)
    change a * (4*(a*v) / (z^2+(1+a*v)^2)) ≤ _
    have hd : (a*(1+v))^2 ≤ 2*(z^2+(1+a*v)^2) := by
      rw [show a*(1+v) = |z|+(1+a*v) by unfold a; ring]
      nlinarith only [sq_nonneg (|z|-(1+a*v)),sq_abs z]
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*v by positivity)]
  have hv' : ¬ 0 < (1+|z|)*v := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hv))
  simp [realProjector,Matrix.det_fin_two,hv,hv']

variable (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))

def ttTriangleCost (h : ℕ) : ℝ :=
  2^h * ∫ y : ℝˣ, ‖realProjector (2*h-1) !![y.val,0;0,1]‖ ∂ρ

include hρ in
theorem tt_upper_triangle_cost {h : ℕ} (hh : 2 ≤ h) (z : ℝ) :
    (1+|z|)^h * (∫ y : ℝˣ, ‖realProjector (2*h-1) !![y.val,z;0,1]‖ ∂ρ) ≤
      ttTriangleCost ρ h := by
  letI : BorelSpace ℝˣ := mixedUnitBorel
  let s := Units.mk0 (1+|z|) (by positivity)
  let f := fun y : ℝˣ => ‖realProjector (2*h-1) !![y.val,z;0,1]‖
  have hi : Integrable f ρ := (tt_real_upper ρ hρ hh z).1.norm
  have hs := ((measurePreserving_mul_left ρ s).integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← integral_mul_left_eq_self (μ:=ρ) f s,ttTriangleCost,← integral_const_mul,← integral_const_mul]
  exact integral_mono (hs.const_mul _) ((tt_real_diagonal ρ hρ hh).1.norm.const_mul _)
    (fun v => tt_upper_triangle_scale hh z v.val)

include hρ in
theorem tt_triangle_decay {h : ℕ} (hh : 2 ≤ h) (lower right : Bool) (z : ℝ) :
    (1+|z|)^h * (∫ y, ‖realProjector (2*h-1) (ttRadialTriangle lower right z y)‖ ∂ρ) ≤
      ttTriangleCost ρ h := by
  letI : BorelSpace ℝˣ := mixedUnitBorel
  letI : LocallyCompactSpace ℝˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℝ)).locallyCompactSpace
  letI : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology
  let f := fun y : ℝˣ => ‖realProjector (2*h-1) !![y.val,-z;0,1]‖
  have hu := tt_upper_triangle_cost ρ hρ hh (-z)
  rw [abs_neg,← integral_inv_eq_self f ρ] at hu
  cases lower <;> cases right <;>
    simp only [ttRadialTriangle,tt_radial_right_matrix h hh,tt_radial_lower_matrix h hh,
      Bool.false_eq_true,if_false,if_true,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]
  all_goals first | exact hu | exact tt_upper_triangle_cost ρ hρ hh z

attribute [local instance] mixedUnitBorel mixedUnitCountable
open IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "B" => (F ⊕ Fˣ)
local notation "ι" => algebraMap F A

def ttTriPoint (x : U) : B → A
  | .inl b => ι b * (x⁻¹).val
  | .inr b => ι (b:F) * x.val

theorem tt_tri_arch_matrix (x y : U) (a : B) (w : Bool) (j : V) :
    matrixReal j (ttTriMatrix x w a y) =
    ttRadialTriangle a.isRight w (realAxisCoord j (ttTriPoint x a)) (mellinRealUnit j y) := by
  have he (M : Matrix (Fin 2) (Fin 2) A) (r s) :
      matrixReal j M r s = realAxisCoord j (M r s) := rfl
  have hy : (mellinRealUnit j y).val = realAxisCoord j y.val := rfl
  cases a <;> cases w <;> ext r s <;> fin_cases r <;> fin_cases s <;>
    simp [he,ttTriMatrix,ttTriPoint,ttRadialTriangle,hy,mixed,Matrix.mul_apply,Fin.sum_univ_two]

def ttTriArch (h : V → ℕ) (lower w : Bool) (z : A) (y : V → ℝˣ) : ℂ :=
  ∏ j, realProjector (2*h j-1) (ttRadialTriangle lower w (realAxisCoord j z) (y j))

variable (h : InfinitePlace F → ℕ) (hh : ∀ j, 2 ≤ h j)

include hρ hh in
theorem tt_tri_arch_integral (lower w : Bool) (z : A) (g : Af → ℂ) :
    Integrable (ttTriArch h lower w z) (Measure.pi (fun _ : V => ρ)) ∧
    g z.2 * (∫ y, ttTriArch h lower w z y ∂(Measure.pi (fun _ : V => ρ))) =
      ttRadialTest false h (fun _ => if lower then -1 else 1)
        (fun b => g b * ∏ j, ttRadialFactor (h j) w) z := by
  letI : SigmaFinite ρ := mixed_real_unit_sigma ρ
  let f := fun j y => realProjector (2*h j-1) (ttRadialTriangle lower w (realAxisCoord j z) y)
  have ha := mixed_pi_integral (X:=fun _ : V => ℝˣ) (fun _ => ρ) f
    (fun j => (tt_radial_matrix_average ρ hρ _ (hh j) lower w (realAxisCoord j z)).1)
  refine ⟨ha.1,?_⟩
  unfold ttTriArch ttRadialTest
  rw [ha.2,mul_assoc,← Finset.prod_mul_distrib]
  exact congrArg (g z.2 * ·) (Finset.prod_congr rfl (fun j _ =>
    (tt_radial_matrix_average ρ hρ _ (hh j) lower w (realAxisCoord j z)).2))

include hρ hh in
theorem tt_tri_arch_decay (lower w : Bool) (z : A) :
    (∫ y, ‖ttTriArch h lower w z y‖ ∂(Measure.pi (fun _ : V => ρ))) *
      (∏ j, (1+|realAxisCoord j z|))^2 ≤ ∏ j, ttTriangleCost ρ (h j) := by
  letI : SigmaFinite ρ := mixed_real_unit_sigma ρ
  let f := fun j y => realProjector (2*h j-1) (ttRadialTriangle lower w (realAxisCoord j z) y)
  unfold ttTriArch
  rw [mixed_pi_norm (X:=fun _ : V => ℝˣ) (fun _ => ρ) f,
    ← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun j _ => mul_nonneg
    (integral_nonneg fun _ => norm_nonneg _) (sq_nonneg _)) (fun j _ => ?_)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (le_add_of_nonneg_right (abs_nonneg _)) (hh j))
    (integral_nonneg fun _ => norm_nonneg _)).trans (tt_triangle_decay ρ hρ (hh j) lower w _)

/- After the real computation, compact support and a uniform bound on
the finite masses suffice for the local estimate in the unfolding. -/
include hρ hh in
theorem tt_tri_local_of_finite (x : U) (w : Bool) (c : B → ℝ)
    {K : Set Af} (hk : IsCompact K) {D : ℝ} (hd : 0 ≤ D)
    (hs : ∀ a, c a ≠ 0 → (ttTriPoint x a).2 ∈ K)
    (hb : ∀ a, ‖c a‖ ≤ D) :
    ttTriangleLocal x (fun a => c a *
      ∫ y, ‖ttTriArch h a.isRight w (ttTriPoint x a) y‖ ∂(Measure.pi (fun _ : V => ρ))) := by
  refine ⟨K,D * ∏ j, ttTriangleCost ρ (h j),hk,mul_nonneg hd
    (Finset.prod_nonneg fun _ _ => mul_nonneg (by positivity)
      (integral_nonneg fun _ => norm_nonneg _)),?_⟩
  intro b p hp
  have he : ι (b:F) * p.2.val = ttTriPoint x p.1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> rfl
  rw [he]
  refine ⟨fun hn => hs p.1 (left_ne_zero_of_mul hn),?_⟩
  rw [norm_mul,Real.norm_eq_abs (∫ y, ‖ttTriArch h p.1.isRight w (ttTriPoint x p.1) y‖ ∂(Measure.pi (fun _ : V => ρ))),abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),mul_assoc]
  exact mul_le_mul (hb p.1) (tt_tri_arch_decay ρ hρ h hh _ _ _)
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (sq_nonneg _)) hd


end QuadraticTwists.Hilbert.Hecke
