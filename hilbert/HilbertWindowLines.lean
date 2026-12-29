import HilbertKernelExpansion

/-! §24, Hexagon v1, equation (kernel). On the spectral side contract
the full invariant basis to the distinguished lines, pointwise and
without requiring the lines to span the whole invariant space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace Classical

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {W ι : Type} [Fintype W] {D : W → TestDual} {h : ∀ w σ, (D w).X σ}
    {B : ∀ w, SpectralTest (D w) (h w)} {σ : ι → ∀ w, (D w).Ω}
    {l : Finset ι} {lam : ι → ℝ} {op : X →ₗ[ℂ] X}

theorem window_lines (T : FixedTensor D h B σ l lam op) (hu : ∀ w s, ‖h w s‖ = 1)
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 ν) (basis : OrthonormalBasis β ℂ X)
    (R : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : Y → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂ν, emb v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (kernel : Y × Y → ℂ) (cont : Continuous kernel)
    (conv : ∀ (s : Set Y) (hs : IsCompact s), ∀ᵐ x ∂ν,
      R (indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ)) x =
        ∫ y in s, kernel (x,y) ∂ν)
    (x y : Y) :
    kernel (x,y) = ∑ i ∈ l, (↑((∏ w, (B w).A (σ i w)) * lam i) : ℂ) *
        (evalAt x (T.line i) * conj (evalAt y (T.line i))) := by
  let A := fun i => ∏ w, (B w).A (σ i w)
  have act := basis_action l T.line op A lam (T.orthonormal hu) T.range_on_lines
    (T.adjoint hu) basis evalAt
  rw [kernel_expansion emb basis R op action kill evalAt rep evalCont kernel cont conv]
  trans ∑ j, ∑ i ∈ l, (↑(A i * lam i):ℂ) * evalAt x (T.line i) *
    conj (basis.repr (T.line i) j) * conj (evalAt y (basis j))
  · exact sum_congr rfl fun j _ => by rw [act j x, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [basis_line (T.line i) basis evalAt y, map_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul]; simp only [A, mul_assoc]

end QuadraticTwists.Hilbert.Hecke
