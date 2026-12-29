import HilbertAdeleWW

/-! §25. Upper triangular term with phase ψ(y-x) and unipotent
coordinate x-r y. A translation on each domain may require a rational
correction depending on the representative. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F U

def upperSeries (ψ f : U → ℂ) (r : Fˣ) (z : U × U) :=
  ψ (z.2-z.1) * ∑' b : F, f (ι b + z.1 - ι (r:F) * z.2)

theorem upper_shift (ψ f : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ b : F, ψ (ι b) = 1) (r : Fˣ) (t : U) (b c : F) (z : U × U) :
    upperSeries ψ f r (z.1 + ι (r:F)*t + ι b, z.2 + t + ι c) =
      ψ ((1 - ι (r:F))*t) * upperSeries ψ f r z := by
  unfold upperSeries
  dsimp only
  rw [show z.2 + t + ι c - (z.1 + ι (r:F)*t + ι b) =
    ι (c-b) + ((1 - ι (r:F))*t + (z.2-z.1)) by rw [map_sub]; ring,
    ha,hp,one_mul,ha,mul_assoc]
  congr 2
  let e := Equiv.addRight (b - (r:F)*c)
  refine Eq.trans ?_ (e.tsum_eq (fun d : F => f (ι d + z.1 - ι (r:F)*z.2)))
  apply tsum_congr
  intro d
  change _ = f (ι (d + (b - (r:F)*c)) + z.1 - ι (r:F)*z.2)
  rw [map_add,map_sub,map_mul]
  congr 1
  ring

theorem upper_character [MeasurableSpace U] {ν : Measure U} [SFinite ν]
    (ψ f : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ b : F, ψ (ι b) = 1) (hn : ∃ y, ψ y ≠ 1)
    (rep : ∀ t : U, ∃ τ : U → U, MeasurePreserving τ ν ν ∧
      ∀ᵐ x ∂ν, ∃ b : F, τ x = x + t + ι b)
    (r : Fˣ) (hr : r ≠ 1) :
    ∃ (τ : U × U → U × U) (c : ℂ), MeasurePreserving τ (ν.prod ν) (ν.prod ν) ∧
      c ≠ 1 ∧ ∀ᵐ z ∂ν.prod ν, upperSeries ψ f r (τ z) = c * upperSeries ψ f r z := by
  obtain ⟨y,hy⟩ := hn
  have he : 1 - (r:F) ≠ 0 := sub_ne_zero.mpr (fun h => hr (Units.ext h.symm))
  let t := ι ((1-(r:F))⁻¹) * y
  have ht : (1 - ι (r:F))*t = y := by
    unfold t
    rw [← map_one ι,← map_sub,← mul_assoc,← map_mul,mul_inv_cancel₀ he,map_one,one_mul]
  obtain ⟨a,ha',ea⟩ := rep (ι (r:F)*t)
  obtain ⟨b,hb,eb⟩ := rep t
  refine ⟨Prod.map a b,ψ y,ha'.prod hb,hy,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ea,Measure.quasiMeasurePreserving_snd.ae eb] with z hz hw
  obtain ⟨j,hj⟩ := hz
  obtain ⟨k,hk⟩ := hw
  rw [Prod.map_apply,hj,hk,upper_shift ψ f ha hp r t j k z,ht]

end QuadraticTwists.Hilbert.Hecke
