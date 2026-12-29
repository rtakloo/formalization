import HilbertAdjointInvariantSplit

/-! §29, lines 6736–6739. Construct the two Frobenius restrictions
from inertia normalization and scaling of monodromy. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1000000
variable {I : Type} (ρ : I → M) (N : M)

def adjointInertialKernel : Submodule ℂ M where
  carrier := {x | (∀ i, ρ i * x = x * ρ i) ∧ N * x = x * N}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨fun i => by rw [mul_add, add_mul, ha.1 i, hb.1 i],
      by rw [mul_add, add_mul, ha.2, hb.2]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨fun i => by rw [mul_smul_comm, smul_mul_assoc, ha.1 i],
      by rw [mul_smul_comm, smul_mul_assoc, ha.2]⟩

def adjointInertialTraceFree : Submodule ℂ M :=
  adjointInertialKernel ρ N ⊓ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)

variable (g : Mˣ)
theorem adjoint_conjugate_commutes (x y : M)
    (h : ((↑g⁻¹ : M) * y * (g : M)) * x = x * ((↑g⁻¹ : M) * y * (g : M))) :
    y * ((g : M) * x * (↑g⁻¹ : M)) = (g : M) * x * (↑g⁻¹ : M) * y := by
  have e := congrArg (fun z : M => (g : M) * z * (↑g⁻¹ : M)) h
  dsimp only at e
  simp only [mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, mul_one] at e
  simpa only [mul_assoc] using e

variable (hi : ∀ i, ∃ j, (↑g⁻¹ : M) * ρ i * (g : M) = ρ j)
    (hn : ∃ c : ℂ, (↑g⁻¹ : M) * N * (g : M) = c • N)

include hi hn in
theorem adjoint_frobenius_kernel (x : M) (hx : x ∈ adjointInertialKernel ρ N) :
    (g : M) * x * (↑g⁻¹ : M) ∈ adjointInertialKernel ρ N := by
  constructor
  · intro i
    apply adjoint_conjugate_commutes
    obtain ⟨j,e⟩ := hi i
    rw [e, hx.1 j]
  · apply adjoint_conjugate_commutes
    obtain ⟨c,e⟩ := hn
    rw [e, smul_mul_assoc, mul_smul_comm, hx.2]

include hi hn in
theorem adjoint_frobenius_trace_free (x : M) (hx : x ∈ adjointInertialTraceFree ρ N) :
    (g : M) * x * (↑g⁻¹ : M) ∈ adjointInertialTraceFree ρ N := by
  refine ⟨adjoint_frobenius_kernel ρ N g hi hn x hx.1, ?_⟩
  change Matrix.trace ((g : M) * x * (↑g⁻¹ : M)) = 0
  rw [Matrix.trace_units_conj]
  exact hx.2

def adjointFrobeniusOn (U : Submodule ℂ M)
    (stable : ∀ x ∈ U, (g : M) * x * (↑g⁻¹ : M) ∈ U) : Module.End ℂ U where
  toFun x := ⟨_,stable x x.property⟩
  map_add' a b := by
    apply Subtype.ext
    change (g : M) * ((a : M)+(b : M)) * (↑g⁻¹ : M) = _ + _
    rw [mul_add, add_mul]
  map_smul' c a := by
    apply Subtype.ext
    change (g : M) * (c • (a : M)) * (↑g⁻¹ : M) = c • _
    rw [mul_smul_comm, smul_mul_assoc]

theorem adjoint_frobenius_factor {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (s : ℂ) (β : FinitePlace F × Fin 3 → ℂ)
    (roots : LinearMap.det (LinearMap.id - adjointPrimePower w s •
      adjointFrobeniusOn g _ (adjoint_frobenius_trace_free ρ N g hi hn)) =
      ∏ i : Fin 3, (1 - β (w,i) * adjointPrimePower w s)) :
    (LinearMap.det (LinearMap.id - adjointPrimePower w s •
      adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi hn)))⁻¹ =
      (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
  exact adjoint_invariant_bad w s β ρ N (adjointInertialKernel ρ N)
    (adjointInertialTraceFree ρ N) (fun _ => Iff.rfl) (fun _ => Iff.rfl) g
    (adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi hn))
    (adjointFrobeniusOn g _ (adjoint_frobenius_trace_free ρ N g hi hn))
    (fun _ => rfl) (fun _ => rfl) roots

end QuadraticTwists.Hilbert.Hecke
