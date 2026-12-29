import HilbertTranslateTrace
import Mathlib.Topology.LocallyConstant.Basic

/-! §23. Simultaneous realization by a single smooth compact test
on a unimodular group. No spectral multiplier is assumed here. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory

structure TestDual where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [tgp : IsTopologicalGroup G]
  [sep : T2Space G]
  [mg : MeasurableSpace G]
  [bg : BorelSpace G]
  [mm : MeasurableMul G]
  μ : Measure G
  [left : μ.IsMulLeftInvariant]
  [right : μ.IsMulRightInvariant]
  [finite : IsFiniteMeasureOnCompacts μ]
  Ω : Type
  X : Ω → Type
  [nr : ∀ σ, NormedAddCommGroup (X σ)]
  [ip : ∀ σ, InnerProductSpace ℂ (X σ)]
  [cp : ∀ σ, CompleteSpace (X σ)]
  ρ : ∀ σ, G → X σ ≃L[ℂ] X σ
  rep : ∀ σ g x v, ρ σ (g*x) v = ρ σ g (ρ σ x v)
  cont : ∀ σ v, Continuous (fun g => ρ σ g v)
  norm : ∀ σ g v, ‖ρ σ g v‖ = ‖v‖

attribute [instance] TestDual.grp TestDual.top TestDual.tgp TestDual.sep TestDual.mg TestDual.bg
  TestDual.mm TestDual.left TestDual.right TestDual.finite TestDual.nr TestDual.ip TestDual.cp

variable (D : TestDual)
abbrev FamilyOp := ∀ σ, Module.End ℂ (D.X σ)

def SmoothTest (f : D.G → ℂ) : Prop := IsLocallyConstant f ∧ HasCompactSupport f

theorem smooth_integrable {f : D.G → ℂ} (hf : SmoothTest D f) (σ : D.Ω) :
    testIntegrable D.μ (D.ρ σ) f := by
  intro v
  exact (hf.1.continuous.smul (D.cont σ v)).integrable_of_hasCompactSupport
    (hf.2.smul_right (f':=fun g => D.ρ σ g v))

def testSpace : Submodule ℂ (FamilyOp D) where
  carrier := {T | ∃ f : D.G → ℂ, SmoothTest D f ∧
    ∀ σ v, T σ v = ∫ g, f g • D.ρ σ g v ∂D.μ}
  zero_mem' := ⟨0,⟨IsLocallyConstant.zero,HasCompactSupport.zero⟩,by simp⟩
  add_mem' := by
    rintro T U ⟨f,hf,ht⟩ ⟨b,hb,hu⟩
    refine ⟨f+b,⟨hf.1.add hb.1,hf.2.add hb.2⟩,fun σ v => ?_⟩
    simp only [Pi.add_apply,LinearMap.add_apply,ht,hu,add_smul]
    exact (integral_add (smooth_integrable D hf σ v) (smooth_integrable D hb σ v)).symm
  smul_mem' := by
    rintro z T ⟨f,hf,ht⟩
    refine ⟨fun g => z * f g,⟨hf.1.comp (z * ·),hf.2.comp_left (g:= (z * ·)) (mul_zero _)⟩,?_⟩
    intro σ v
    simp only [Pi.smul_apply,LinearMap.smul_apply,ht,mul_smul,integral_smul]

theorem test_bound {T : FamilyOp D} (ht : T ∈ testSpace D) (σ : D.Ω) :
    ∃ C : ℝ, ∀ v, ‖T σ v‖ ≤ C * ‖v‖ := by
  obtain ⟨f,hf,he⟩ := ht
  have hi : Integrable f D.μ := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  refine ⟨∫ g, ‖f g‖ ∂D.μ,fun v => ?_⟩
  rw [he,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.norm.mul_const _) (Filter.Eventually.of_forall fun g => by
    simp [norm_smul,D.norm])

end QuadraticTwists.Hilbert.Hecke
