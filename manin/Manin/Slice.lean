import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear
import Mathlib.Tactic.Linarith

/-!
# The slice of the dual effective cone

In arXiv:2612.37749v1, pp. 1–2, take `E` to be the real Picard space,
`C` the effective cone and `a` the anticanonical class. The geometric input
from Lemma 1.2, expressed as interior membership, remains a hypothesis.
The compactness argument does not require convexity of `C`.
-/

namespace Manin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Functionals nonnegative on `C` and normalized at `a`, the slice Σ in (2). -/
def dualSlice (C : Set E) (a : E) : Set (E →L[ℝ] ℝ) :=
  {t | ∀ x ∈ C, 0 ≤ t x} ∩ {t | t a = 1}

theorem isClosed_dualSlice (C : Set E) (a : E) : IsClosed (dualSlice C a) := by
  refine IsClosed.inter ?_ (isClosed_eq (ContinuousLinearMap.apply ℝ ℝ a).continuous
    continuous_const)
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ x).continuous

/-- Evaluating on opposite points of an inner ball bounds the dual norm. -/
theorem norm_le_of_mem_dualSlice {C : Set E} {a : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall a r ⊆ C) {t : E →L[ℝ] ℝ} (ht : t ∈ dualSlice C a) :
    ‖t‖ ≤ 1 / r := by
  rcases ht with ⟨hpos, hnorm⟩
  change t a = 1 at hnorm
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg zero_le_one hr.le) ?_
  intro x hx
  have hplus := hpos (a + r • x) (hball (by
    simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, hx, abs_of_pos hr]))
  have hminus := hpos (a - r • x) (hball (by
    simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, hx, abs_of_pos hr]))
  rw [map_add, map_smul, smul_eq_mul, hnorm] at hplus
  rw [map_sub, map_smul, smul_eq_mul, hnorm] at hminus
  rw [Real.norm_eq_abs, abs_le, neg_le, le_div_iff₀ hr, le_div_iff₀ hr]
  constructor <;> linarith

/-- Compactness of the slice used to define α(X) in (2). -/
theorem isCompact_dualSlice [FiniteDimensional ℝ E] {C : Set E} {a : E}
    (ha : a ∈ interior C) : IsCompact (dualSlice C a) := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  refine (isCompact_closedBall (0 : E →L[ℝ] ℝ) (1 / r)).of_isClosed_subset
    (isClosed_dualSlice C a) ?_
  intro t ht
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_dualSlice hr hball ht

end Manin
