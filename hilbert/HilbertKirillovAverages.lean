import HilbertCompactAverages
import HilbertMaskInversion

/-! §23. Construct compact multipliers using matrix coefficients.
The Hilbert model uses Michel–Venkatesh (3.8) with the normalized
character and Schmidt (48) for the unipotent action. The pointwise
action need hold only almost everywhere for each group element. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar
variable (D : TestDual) (ψ : fieldAt w → ℂ)

structure KirillovAction where
  N : K → D.G
  continuous : Continuous N
  ν : Measure K
  [sf : SFinite ν]
  W : ∀ σ, D.X σ → K → ℂ
  product : ∀ σ a b, Integrable (fun x => conj (W σ a x) * W σ b x) ν
  iso : ∀ σ a b, inner (𝕜:=ℂ) a b = ∫ x, conj (W σ a x) * W σ b x ∂ν
  action : ∀ σ y b, ∀ᵐ x ∂ν, W σ (D.ρ σ (N y) b) x = ψ (x*y) * W σ b x

attribute [instance] KirillovAction.sf
variable (P : KirillovAction w D ψ)
  (g : fieldAt w → ℂ) (hg : Continuous g) (hc : HasCompactSupport g)
include hg hc

theorem unipotent_integrable (σ : D.Ω) (v : D.X σ) :
    Integrable (fun y => g y • D.ρ σ (P.N y) v) μv :=
  (hg.smul ((D.cont σ v).comp P.continuous)).integrable_of_hasCompactSupport
    (hc.smul_right (f':=fun y => D.ρ σ (P.N y) v))

def unipotentAverage (h1 : Continuous g) (h2 : HasCompactSupport g) : FamilyOp D := fun σ =>
  { toFun := fun v => ∫ y, g y • D.ρ σ (P.N y) v ∂μv
    map_add' := by
      intro a b
      simp only [map_add,smul_add]
      exact integral_add (unipotent_integrable w D ψ P g h1 h2 σ a)
        (unipotent_integrable w D ψ P g h1 h2 σ b)
    map_smul' := by
      intro z a
      simp only [map_smul,RingHom.id_apply,smul_comm (g _) z]
      exact integral_smul z _ }

theorem unipotent_average : twoSidedAverage D (unipotentAverage w D ψ P g hg hc) :=
  average_test D μv hg hc P.N P.continuous _ (fun _ _ => rfl)

theorem unipotent_coefficient (hψ : BallConductor (F:=F) w ψ 0)
    (f : K → ℂ) (hf : ∀ x, (∫ y, g y * ψ (x*y) ∂μv) = f x)
    (σ : D.Ω) (a b : D.X σ) :
    inner (𝕜:=ℂ) a (unipotentAverage w D ψ P g hg hc σ b) =
      ∫ x, f x * (conj (P.W σ a x) * P.W σ b x) ∂P.ν := by
  let z := fun x => conj (P.W σ a x) * P.W σ b x
  obtain ⟨hψc,hψn⟩ := conductor_character w hψ
  have hi : Integrable (Function.uncurry fun y x => (g y * ψ (x*y)) * z x) ((μv).prod P.ν) := by
    have hm := (hg.integrable_of_hasCompactSupport (μ:=μv) hc).mul_prod (P.product σ a b)
    have hp : Continuous (fun p : K × K => ψ (p.2*p.1)) :=
      hψc.comp (continuous_snd.mul continuous_fst)
    refine hm.mono ?_ (Filter.Eventually.of_forall fun p => by
      simp [Function.uncurry,norm_mul,z,hψn])
    have e : (Function.uncurry fun y x => (g y * ψ (x*y)) * z x) =
        fun p : K × K => (g p.1 * (conj (P.W σ a p.2) * P.W σ b p.2)) * ψ (p.2*p.1) := by
      funext p
      simp only [Function.uncurry,z]
      ring
    rw [e]
    exact hm.aestronglyMeasurable.mul hp.aestronglyMeasurable
  have he (y : K) : inner (𝕜:=ℂ) a (g y • D.ρ σ (P.N y) b) =
      ∫ x, (g y * ψ (x*y)) * z x ∂P.ν := by
    rw [inner_smul_right,P.iso,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [P.action σ y b] with x hx
    simp only [hx,z]
    ring
  change inner (𝕜:=ℂ) a (∫ y, g y • D.ρ σ (P.N y) b ∂μv) = _
  rw [← integral_inner (unipotent_integrable w D ψ P g hg hc σ b) a]
  simp_rw [he]
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_const _ (fun y => g y * ψ (_*y)),hf]
  rfl
end QuadraticTwists.Hilbert.Hecke
