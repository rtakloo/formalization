import HilbertGlobalUnfold
import Mathlib.NumberTheory.NumberField.AdeleRing

/-! §25. The open-cell sum on the actual adelic plane with both
rational translation variables. The quotient domain, its invariant
measure, and integrability are supplied separately. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Matrix
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A

local instance planeAction : AddAction (F × F) (A × A) where
  vadd g z := (ι g.1 + z.1, ι g.2 + z.2)
  zero_vadd z := by
    change (ι 0 + z.1, ι 0 + z.2) = z
    simp
  add_vadd g h z := by
    change (ι (g.1+h.1) + z.1, ι (g.2+h.2) + z.2) =
      (ι g.1 + (ι h.1 + z.1), ι g.2 + (ι h.2 + z.2))
    simp [add_assoc]

def openMatrix (x y b : A) : Matrix (Fin 2) (Fin 2) A :=
  !![x, x*y-b; 1, y]

theorem principal_twist (ψ : A → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ t : F, ψ (ι t) = 1) (g : F × F) (z : A × A) :
    ψ ((g +ᵥ z).1 + (g +ᵥ z).2) = ψ (z.1 + z.2) := by
  change ψ ((ι g.1 + z.1) + (ι g.2 + z.2)) = _
  simp only [ha,hp,one_mul]

local instance fieldMeas : MeasurableSpace F := ⊤
local instance adeleMeas : MeasurableSpace A := borel A

theorem adelic_open [Countable F] [MeasurableVAdd (F × F) (A × A)]
    {μ : Measure (A × A)} [VAddInvariantMeasure (F × F) (A × A) μ]
    {s : Set (A × A)} (h : IsAddFundamentalDomain (F × F) s μ)
    (ψ : A → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hp : ∀ t : F, ψ (ι t) = 1)
    (f : Matrix (Fin 2) (Fin 2) A → ℂ)
    (hi : ∀ b : Fˣ, Integrable (fun z : A × A =>
      ψ (z.1+z.2) * f (openMatrix z.1 z.2 (ι (b:F)))) μ)
    (hs : Summable fun b : Fˣ => ∫ z : A × A,
      ‖ψ (z.1+z.2) * f (openMatrix z.1 z.2 (ι (b:F)))‖ ∂μ) :
    (∫ z in s, ψ (z.1+z.2) * ∑' p : Fˣ × (F × F),
      f (openMatrix (ι p.2.1 + z.1) (ι p.2.2 + z.2) (ι (p.1:F))) ∂μ) =
    ∑' b : Fˣ, ∫ z : A × A, ψ (z.1+z.2) * f (openMatrix z.1 z.2 (ι (b:F))) ∂μ := by
  letI : Countable Fˣ := Function.Injective.countable ((fun _ _ e => Units.ext e) : Function.Injective (Units.val : Fˣ → F))
  exact global_twist h (fun z => ψ (z.1+z.2)) (principal_twist ψ ha hp)
    (fun (b : Fˣ) z => f (openMatrix z.1 z.2 (ι (b:F)))) hi hs

end QuadraticTwists.Hilbert.Hecke
