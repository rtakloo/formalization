import HilbertUnitSamples
import HilbertMatrixCutoffs

/-! §23. Noncircular ambient data for the local construction.
The matrix calculations can use the zero test with zero transform.
The auxiliary zero measure below serves only to instantiate those
calculations. It is never a Plancherel measure for the trace. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Matrix
open scoped Classical

def ambientDual (D : TestDual) (h : ∀ σ, D.X σ) (hu : ∀ σ, ‖h σ‖ = 1) :
    LocalPlancherel where
  G := D.G
  μ := D.μ
  Ω := D.Ω
  mo := ⊥
  pl := 0
  X := D.X
  ρ := D.ρ
  rep := D.rep
  f := 0
  hf := by intro σ v; simp
  A := 0
  h := h
  unit := hu
  proj := by
    intro σ v
    change (∫ g, (0:ℂ) • D.ρ σ g v ∂D.μ) = (0:ℂ) • _
    simp
  at_one := by
    intro g L _
    simp [leftTest]

def emptyLocalTests (F : Type) [Field F] [NumberField F] : LocalTests F where
  test := fun _ => 0
  cont := fun _ => continuous_const
  compact := fun _ => HasCompactSupport.zero

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar
variable (D : TestDual) (ψ : fieldAt w → ℂ) (P : KirillovAction w D ψ)
  (h : ∀ σ, D.X σ)

/-- The normalized model, with ψ of conductor O. No test is required
to have the desired spectral action. -/
structure AmbientModel where
  e : ProjectiveAt w ≃ D.G
  mul : ∀ m n : InvertibleAt w,
    e (projAt w ⟨m.val*n.val,by rw [det_mul]; exact mul_ne_zero m.property n.property⟩) =
      e (projAt w m) * e (projAt w n)
  unip : ∀ b, P.N b = e (unipAt w b)
  unit : ∀ σ, ‖h σ‖ = 1
  inv : ∀ a : K, a ≠ 0 → MeasurePreserving (fun y => a*y) P.ν P.ν
  density : P.ν.restrict (unitShell w) = ENNReal.ofReal (1-q⁻¹)⁻¹ •
    (localHaar w.maximalIdeal).restrict (unitShell w)
  vector : ∀ σ, P.W σ (h σ) = unitIndicator w
  action : ∀ σ b y, P.W σ (D.ρ σ (P.N b)⁻¹ (h σ)) y = ψ (-b*y) * P.W σ (h σ) y

variable (H : AmbientModel w D ψ P h)

def ambientKirillov : KirillovModel (F:=F) w ψ 0 where
  P := ambientDual D h H.unit
  iA := integrable_zero _ _ _
  Δ := 1
  delta := by simp
  N := P.N
  W := P.W
  ν := P.ν
  inv := H.inv
  density := by simpa using H.density
  isometry := P.iso
  vector := by
    intro σ
    funext y
    simpa [normalizedKirillov,unitIndicator] using congrFun (H.vector σ) y
  action := H.action

def ambientRealization : TestRealization w (ambientKirillov w D ψ P h H) (emptyLocalTests F) where
  e := H.e
  mul := H.mul
  unip := H.unip
  test := fun _ => rfl

theorem ambient_unitary : localUnitary (ambientKirillov w D ψ P h H).P := by
  intro σ g v u
  let L : D.X σ →ₗᵢ[ℂ] D.X σ :=
    { (D.ρ σ g).toLinearEquiv.toLinearMap with
      norm_map' := D.norm σ g }
  exact L.inner_map_map v u

end QuadraticTwists.Hilbert.Hecke
