import HilbertAdjointShellNorm
import HilbertMixedUnramBound
import HilbertWhittakerProduct
import HilbertSphericalScalar
import HilbertCompletionResidue
import Mathlib.Topology.Algebra.IsOpenUnits

/-! §29 lines 6730–6751, §24 lines 5438–5440. Evaluate the conductor-zero
smooth newvector at a finite completion, using only the first Satake
coefficient and the newvector table. The angular label is arbitrary. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Multiplicative
open NumberField.RingOfIntegers.HeightOneSpectrum
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)
set_option maxHeartbeats 300000

theorem adjoint_spherical_value (α : ℂˣ) (n : ℕ) :
    sphericalWhittaker w α n = satakeValue q α (α:ℂ)⁻¹ n := by
  have hq : 0 ≤ q := by positivity
  have hs : shellWeight w n = (Real.sqrt q)⁻¹ ^ n := by
    rw [shellWeight,inv_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hq,← Real.rpow_neg hq]
    congr 1
    ring
  rw [sphericalWhittaker,satakeValue,satake_laurent _ α.ne_zero,hs,
    Complex.ofReal_pow,Complex.ofReal_inv]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {h : X}
    (T : NewvectorTable X h 0) (u : T.ι)

def adjointNewvector (y : Kˣ) : ℂ :=
  T.kir (T.W 0) (tt_layer_cover v₀ y).choose u

theorem adjoint_newvector_layer (n : ℤ) (y : Kˣ) (hy : y ∈ ttLayer v₀ n) :
    adjointNewvector w T u y = T.a n := by
  have e := (ttVal_eq _ n).mp ((tt_layer_cover v₀ y).choose_spec.symm.trans hy)
  rw [adjointNewvector,T.values,e,Nat.cast_zero,sub_zero]

theorem adjoint_spherical_vector (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (hq : T.q = q) (hb : T.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹)
    (ν : Measure Kˣ) [ν.IsHaarMeasure] (mass : ν (Units.val ⁻¹' unitShell w) = 1) :
    let r := (↑q : ℂ)⁻¹
    let W := adjointNewvector w T u
    (∀ n : ℕ, ∀ y ∈ ttLayer v₀ n, W y = sphericalWhittaker w α n) ∧
    Integrable (fun y => ‖W y‖^2) ν ∧
    (↑(∫ y, ‖W y‖^2 ∂ν) : ℂ) =
      (1+r) / ((1-(α:ℂ)^2*r) * (1-r) * (1-((α:ℂ)⁻¹)^2*r)) := by
  intro r W
  have hp : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hpos (n : ℕ) (y : Kˣ) (hy : y ∈ ttLayer v₀ n) :
      W y = satakeValue q α (α:ℂ)⁻¹ n := by
    rw [show W y = T.a n from adjoint_newvector_layer w T u n y hy,
      mixed_unram_value T rfl (by rw [hq]; exact hp) α (α:ℂ)⁻¹
        (mul_inv_cancel₀ α.ne_zero) (by rw [hq]; exact hb),hq]
  refine ⟨fun n y hy => (hpos n y hy).trans (adjoint_spherical_value w α n).symm,?_⟩
  letI : BorelSpace Kˣ := by
    constructor
    change MeasurableSpace.comap Units.val (localMeas _) = borel Kˣ
    rw [BorelSpace.measurable_eq (α := K), ← borel_comap,
      ← (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced]
  letI : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  letI : (v₀).IsDiscrete := by
    obtain ⟨p,hp'⟩ := completion_generator w.maximalIdeal
    exact ⟨⟨p,hp'⟩⟩
  have he : ttLayer v₀ 0 = Units.val ⁻¹' unitShell w := by
    ext a
    change Valued.v (a:K) = ttVal 0 ↔ ‖(a:K)‖ = 1
    rw [show ttVal 0 = 1 by simp [ttVal],le_antisymm_iff,le_antisymm_iff (a := ‖(a:K)‖),
      ← not_lt (a := Valued.v (a:K)),← not_lt (a := ‖(a:K)‖),completion_lt w.maximalIdeal,completion_le w.maximalIdeal]
  have hm : MeasurableSet (ttLayer v₀ 0) := by
    rw [he]
    exact (isClosed_eq continuous_norm continuous_const).measurableSet.preimage
      Units.continuous_val.measurable
  exact adjoint_shell_norm v₀ ν hm (he.symm ▸ mass) q hp α (α:ℂ)⁻¹ ha
    (mul_inv_cancel₀ α.ne_zero) W (fun i hi y hy =>
      (adjoint_newvector_layer w T u i y hy).trans (T.neg i hi)) hpos

end QuadraticTwists.Hilbert.Hecke
