import HilbertAdjointNilpotent
import HilbertAdjointTemperedRoots

/-! §29, lines 6736–6739. A single table for the exceptional Rankin
determinants and the good reciprocal pairs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
open scoped Classical Topology
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_bounded_local (w : P) {I : Type} (ρ : I → M) (N : M) (g : Mˣ)
    (hi : ∀ i, ∃ j, (↑g⁻¹ : M) * ρ i * (g : M) = ρ j)
    (nil : IsNilpotent N)
    (back : (↑g⁻¹ : M) * N * (g : M) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N)
    (temp : N = 0 → ∃ (S : Mˣ) (d : Fin 2 → ℂ),
      (S : M) * (g : M) * (↑S⁻¹ : M) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) :
    ∃ b : Fin 3 → ℂ, (∀ i, ‖b i‖ ≤ 1) ∧
      ∀ β : P × Fin 3 → ℂ, (∀ i, β (w,i) = b i) → ∀ s : ℂ,
        (LinearMap.det (LinearMap.id - adjointPrimePower w s •
          adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩)))⁻¹ =
          (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
  let U := adjointInertialKernel ρ N
  let V := adjointInertialTraceFree ρ N
  let A := adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩)
  let B := adjointFrobeniusOn g _ (adjoint_frobenius_trace_free ρ N g hi ⟨_,back⟩)
  obtain ⟨b,roots,fac⟩ := adjoint_invariant_roots w ρ N U V
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) g A B (fun _ => rfl) (fun _ => rfl)
  refine ⟨b, adjoint_root_bound B roots ?_, fac⟩
  intro z hz
  by_cases h : N = 0
  · obtain ⟨S,d,diag,unit⟩ := temp h
    exact (adjoint_diagonal_eigen g S d diag unit B (fun _ => rfl) z hz).2.le
  · have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    exact (adjoint_nilpotent_bound N nil h V (fun _ hx => ⟨hx.1.2,hx.2⟩) g B
      (fun _ => rfl) hq (by simpa using back) hz).2.le

theorem adjoint_combined_table (E : Finset P) (a : P → ℂˣ)
    (T : P → ℂ → ℂ)
    (models : ∀ w ∈ E, ∃ (I : Type) (ρ : I → M) (N : M) (g : Mˣ)
      (hi : ∀ i, ∃ j, (↑g⁻¹ : M) * ρ i * (g : M) = ρ j)
      (back : (↑g⁻¹ : M) * N * (g : M) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
      IsNilpotent N ∧
      (N = 0 → ∃ (S : Mˣ) (d : Fin 2 → ℂ),
        (S : M) * (g : M) * (↑S⁻¹ : M) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
      ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1, T w s =
        (LinearMap.det (LinearMap.id - adjointPrimePower w s •
          adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩)))⁻¹) :
    ∃ β : P × Fin 3 → ℂ, (∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) ∧
      adjointTripleMatch E a β ∧
      ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1, ∀ w ∈ E,
        T w s = (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
  have loc (w : P) (hw : w ∈ E) :
      ∃ b : Fin 3 → ℂ, (∀ i, ‖b i‖ ≤ 1) ∧
        ∀ β : P × Fin 3 → ℂ, (∀ i, β (w,i) = b i) →
          ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1,
            T w s = (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
    obtain ⟨I,ρ,N,g,hi,back,nil,temp,det⟩ := models w hw
    obtain ⟨b,bound,fac⟩ := adjoint_bounded_local w ρ N g hi nil back temp
    refine ⟨b,bound,fun β eq => ?_⟩
    filter_upwards [det] with s hs using hs.trans (fac β eq s)
  choose b bound fac using loc
  let β : P × Fin 3 → ℂ := fun j => if h : j.1 ∈ E then b j.1 h j.2
    else ![(a j.1 : ℂ)^2, ((a j.1 : ℂ)^2)⁻¹, 1] j.2
  have eq (w : P) (hw : w ∈ E) (i : Fin 3) : β (w,i) = b w hw i := by
    simp [β,hw]
  refine ⟨β,?_,?_,?_⟩
  · rintro ⟨w,i⟩ hw
    rw [eq w hw]
    exact bound w hw i
  · intro w hw
    exact ⟨Equiv.refl _, by simp [β,hw]⟩
  · exact (eventually_all_finset E).mpr fun w hw => fac w hw β (eq w hw)

end QuadraticTwists.Hilbert.Hecke
