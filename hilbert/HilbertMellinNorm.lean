import HilbertMellinProduct
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! §24. The norm in the Mellin parameter descends to idèle classes
by the product formula. At totally real places all multiplicities are one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
open scoped Classical
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F

theorem mellinNorm_support (y : Uˣ) :
    (Function.mulSupport fun w : FinitePlace F => ‖finiteAxisCoord w y.val‖).Finite := by
  refine (integral_cofinite (y.val,y.inv)).subset ?_
  intro w hw hh
  have ha : ‖finiteAxisCoord w y.val‖ ≤ 1 := (completion_le w.maximalIdeal _).mpr hh.1
  have hb : ‖finiteAxisCoord w y.inv‖ ≤ 1 := (completion_le w.maximalIdeal _).mpr hh.2
  have he : ‖finiteAxisCoord w y.val‖ * ‖finiteAxisCoord w y.inv‖ = 1 := by
    rw [← norm_mul,← map_mul,y.val_inv,map_one,norm_one]
  exact hw (le_antisymm ha (he ▸ (show ‖finiteAxisCoord w y.val‖ * ‖finiteAxisCoord w y.inv‖ ≤
    ‖finiteAxisCoord w y.val‖ from mul_le_of_le_one_right (norm_nonneg _) hb)))

variable [IsTotallyReal F]

def mellinNorm (y : Uˣ) : ℝ :=
  (∏ v : InfinitePlace F, ‖realAxisCoord v y.val‖) *
  ∏ᶠ w : FinitePlace F, ‖finiteAxisCoord w y.val‖

theorem mellinNorm_mul (x y : Uˣ) : mellinNorm (x*y) = mellinNorm x * mellinNorm y := by
  simp only [mellinNorm,Units.val_mul,map_mul,norm_mul]
  rw [Finset.prod_mul_distrib,finprod_mul_distrib (mellinNorm_support x) (mellinNorm_support y),
    mul_mul_mul_comm]

theorem mellinNorm_rational (x : Fˣ) :
    mellinNorm (Units.map (algebraMap F U).toMonoidHom x) = 1 := by
  have hr (v : InfinitePlace F) : ‖realAxisCoord v (algebraMap F U x.val)‖ = v x.val ^ v.mult := by
    have he : realAxisCoord v (algebraMap F U x.val) = realEmbedding v x.val :=
      InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal v) x.val
    rw [he,InfinitePlace.mult,if_pos (IsTotallyReal.isReal v),pow_one]
    exact InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal v) _
  have hf (w : FinitePlace F) : ‖finiteAxisCoord w (algebraMap F U x.val)‖ = w x.val :=
    FinitePlace.norm_embedding_eq w x.val
  change (∏ v : InfinitePlace F, ‖realAxisCoord v (algebraMap F U x.val)‖) *
    (∏ᶠ w : FinitePlace F, ‖finiteAxisCoord w (algebraMap F U x.val)‖) = 1
  simp only [hr,hf,prod_abs_eq_one x.ne_zero]

theorem mellinNorm_pos (y : Uˣ) : 0 < mellinNorm y := by
  have hs := mellinNorm_support y
  have hn : 0 ≤ mellinNorm y := by
    rw [mellinNorm,finprod_eq_prod_of_mulSupport_subset _ (s:=hs.toFinset) (by simp)]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have h1 : mellinNorm (1 : Uˣ) = 1 := by simpa using mellinNorm_rational (1 : Fˣ)
  have he : mellinNorm y * mellinNorm y⁻¹ = 1 := by rw [← mellinNorm_mul,mul_inv_cancel,h1]
  exact lt_of_le_of_ne hn (left_ne_zero_of_mul (he.trans_ne one_ne_zero)).symm

def mellinClassNorm : (Uˣ ⧸ (Units.map (algebraMap F U).toMonoidHom).range) → ℝ :=
  Quotient.lift (fun y : Uˣ => mellinNorm y) (by
    intro x y hxy
    obtain ⟨a,ha⟩ := (QuotientGroup.eq (s := (Units.map (algebraMap F U).toMonoidHom).range)
      (a := x) (b := y)).mp (Quotient.sound hxy)
    have h : y = x * Units.map (algebraMap F U).toMonoidHom a := by
      rw [ha,mul_inv_cancel_left]
    change mellinNorm x = mellinNorm y
    rw [h,mellinNorm_mul,mellinNorm_rational,mul_one])

theorem mellinClassNorm_mk (y : Uˣ) :
    mellinClassNorm (F:=F) (QuotientGroup.mk y) = mellinNorm y := rfl

theorem mellinClassNorm_pos (y : Uˣ ⧸ (Units.map (algebraMap F U).toMonoidHom).range) :
    0 < mellinClassNorm (F:=F) y := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  exact mellinNorm_pos x

end QuadraticTwists.Hilbert.Hecke
