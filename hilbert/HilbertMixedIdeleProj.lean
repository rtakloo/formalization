import HilbertMixedAdelePair
import HilbertLineHaar
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
variable (T : Finset (FinitePlace F))
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

def mixedIdeleProj : Aˣ →* ((∀ w : T, (fieldAt w.val)ˣ) × (V → ℝˣ)) where
  toFun z := (fun w => mellinFiniteUnit w.val z, fun v => mellinRealUnit v z)
  map_one' := Prod.ext (funext fun w => map_one (Units.map (finiteAxisCoord w.val).toMonoidHom))
    (funext fun v => map_one (Units.map (realAxisCoord v).toMonoidHom))
  map_mul' x y := Prod.ext (funext fun w => map_mul (Units.map (finiteAxisCoord w.val).toMonoidHom) x y)
    (funext fun v => map_mul (Units.map (realAxisCoord v).toMonoidHom) x y)

theorem mixed_idele_continuous : Continuous (mixedIdeleProj T) := by
  refine Continuous.prodMk (continuous_pi ?_) (continuous_pi ?_)
  · intro w
    apply Continuous.units_map (finiteAxisCoord w.val).toMonoidHom
    exact (continuous_apply w.val.maximalIdeal).comp (RestrictedProduct.continuous_coe.comp
      (continuous_snd : Continuous (fun z : A => z.2)))
  · intro v
    apply Continuous.units_map (realAxisCoord v).toMonoidHom
    exact (continuous_apply v).comp upper_proj_continuous

end QuadraticTwists.Hilbert.Hecke
