import HilbertHarmonicCanonicalPatternsArea
import HilbertHarmonicCoherentConductor
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Polynomial

/-! §29, lines 6880–6889. Recover the trace-free determinant from the
same full inertia and Frobenius data as the finite conductor. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology
open scoped Classical
local notation "P" => FinitePlace ℚ

theorem harmonic_cancel_scalar {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (A : Module.End ℂ W) (f : ℂ → ℂ)
    (hf : Continuous f)
    (eq : ∀ z : ℂ, (1-z)*f z = (1-z)*LinearMap.det (LinearMap.id - z • A)) :
    ∀ z : ℂ, f z = LinearMap.det (LinearMap.id - z • A) := by
  let B := Module.finBasis ℂ W
  have hc : Continuous (fun z : ℂ => LinearMap.det (LinearMap.id - z • A)) := by
    simp_rw [← LinearMap.det_toMatrix B, map_sub, map_smul]
    exact (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  have away (z : ℂ) (hz : z ≠ 1) := mul_left_cancel₀ (sub_ne_zero.mpr hz.symm) (eq z)
  intro z
  by_cases h : z = 1
  · subst z
    refine tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousWithinAt (s := ({1}ᶜ : Set ℂ)) (x := 1))
      (hc.continuousWithinAt (s := ({1}ᶜ : Set ℂ)) (x := 1))
      ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact away z hz
  exact away z h

theorem harmonic_reverse_continuous (N : ℕ) (D : ℤ) (Q : ℝ) (D₀ : P → ℂ → ℂ)
    (cont : ∀ w ∈ harmonicRatSupport N D, Continuous (D₀ w))
    (models : harmonicConductorModels N D Q (harmonicScalarExtension D₀)) :
    ∀ w ∈ harmonicRatSupport N D, harmonicTwistDetModel w (D₀ w) := by
  obtain ⟨_,_,data⟩ := models
  intro w hw
  obtain ⟨I,ρ,U,g,hi,back,_,nil,_,_,diag,pol⟩ := data w hw
  have hg := adjoint_frobenius_trace_free ρ U g hi ⟨_,back⟩
  refine ⟨I,ρ,ρ,U,g,g,hg,hi,back,fun i => ⟨1,by simp⟩,⟨1,by simp⟩,nil,diag,?_⟩
  refine harmonic_cancel_scalar _ _ (cont w hw) fun z => (pol z).trans ?_
  exact adjoint_invariant_det (adjointInertialKernel ρ U) (adjointInertialTraceFree ρ U)
    ⟨fun _ => by simp,by simp⟩ (fun _ => Iff.rfl) g
    (adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ U g hi ⟨_,back⟩))
    (adjointFrobeniusOn g _ hg) (fun _ => rfl) (fun _ => rfl) z

theorem harmonic_reverse_scalar (N : ℕ) (D : ℤ) (Q : ℝ) (β : P × Fin 3 → ℂ)
    (models : harmonicConductorModels N D Q (harmonicScalarExtension (fun w z =>
      Polynomial.eval z (Matrix.diagonal (fun j => β (w,j))).charpoly.reverse))) :
    ∀ w ∈ harmonicRatSupport N D, harmonicTwistDetModel w
      (fun z => Polynomial.eval z (Matrix.diagonal (fun j => β (w,j))).charpoly.reverse) := by
  exact harmonic_reverse_continuous N D Q _ (fun w _ =>
    (Matrix.diagonal (fun j => β (w,j))).charpoly.reverse.continuous) models

end QuadraticTwists.Hilbert.Hecke
