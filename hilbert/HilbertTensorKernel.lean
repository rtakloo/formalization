import HilbertTraceKernel

/-! §24. Contract the kernel at arbitrary pairs for a tensor model
obtained directly from the ambient integrated action. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped ComplexConjugate Classical
variable {β X Y : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X) (evalAt : Y → X →ₗ[ℂ] ℂ)

variable {F ι : Type} [Field F] [NumberField F]
    (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (l : Finset ι) (lam : ι → ℝ)
    (P : TraceTensor E τ L component l lam op)

theorem traceTensor_kernel (x y : Y) :
    let vec := P.line
    let A := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    finiteBasisKernel basis op evalAt (x,y) =
      ∑ i ∈ l, (↑(A i * lam i):ℂ) * (evalAt x (vec i) * conj (evalAt y (vec i))) := by
  intro vec A
  have hu := fun (w : ↥E) => (L w.val w.property).H.unit
  have act := basis_action l vec op A lam (P.orthonormal hu) P.range_on_lines
    (fun i hi v => by
      unfold A
      rw [trace_tensor_product E τ L component i]
      exact P.adjoint hu i hi v) basis evalAt
  trans ∑ j, ∑ i ∈ l, (↑(A i * lam i):ℂ) * evalAt x (vec i) *
    conj (basis.repr (vec i) j) * conj (evalAt y (basis j))
  · change (∑ j, evalAt x (op (basis j)) * conj (evalAt y (basis j))) = _
    exact sum_congr rfl fun j _ => by rw [act j x,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [basis_line (vec i) basis evalAt y,map_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul]; simp only [mul_assoc]

end QuadraticTwists.Hilbert.Hecke
