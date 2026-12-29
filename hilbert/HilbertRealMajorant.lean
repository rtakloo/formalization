import HilbertRealRadial
import HilbertDisjointWindows

/-! §24, Hexagon v1 lines 5522–5529. For a compact set of pairs,
g = x (x⁻¹ g y) y⁻¹ bounds the reciprocal height of a translate
in the direction required for decay. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Topology

theorem frob_mul (A B : RealMat) : frobSq (A * B) ≤ frobSq A * frobSq B := by
  simp only [frobSq, Matrix.mul_apply, Fin.sum_univ_two]
  linarith only [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0),
    sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0),
    sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]

theorem height_mul (x y : RealPGL) :
    realHeight (x * y) ≤ realHeight x * realHeight y := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  change matHeight (a.val * b.val) ≤ matHeight a.val * matHeight b.val
  have h : 0 ≤ frobSq a.val := by unfold frobSq; positivity
  rw [matHeight,matHeight,matHeight,Matrix.det_mul,abs_mul,Real.sqrt_mul (abs_nonneg _),
    div_mul_div_comm, ← Real.sqrt_mul h]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (frob_mul _ _)) (by positivity)

theorem height_translate (x y g : RealPGL) :
    (realHeight (x⁻¹ * (g*y)))⁻¹ ≤ (realHeight x * realHeight y⁻¹) * (realHeight g)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (height_pos g), inv_mul_le_iff₀ (height_pos _)]
  calc
    _ = realHeight (x * (x⁻¹ * (g*y)) * y⁻¹) := by simp
    _ ≤ realHeight (x * (x⁻¹ * (g*y))) * realHeight y⁻¹ := height_mul _ _
    _ ≤ realHeight x * realHeight (x⁻¹ * (g*y)) * realHeight y⁻¹ :=
      mul_le_mul_of_nonneg_right (height_mul _ _) (height_pos _).le
    _ = _ := by ring

attribute [local instance] realPGLMeas realPGLBorel

theorem real_majorant {μ : Measure RealPGL} [μ.IsMulLeftInvariant]
    {n : ℕ} (hn : 3 ≤ n) (even : Even (n+1))
    (kl : Integrable (realTestPGL n even) μ) :
    PairMajorant μ (realTestPGL n even) := by
  intro C hc
  have ht : Continuous (fun z : RealPGL × RealPGL => realHeight z.1 * realHeight z.2⁻¹) :=
    (realHeight_cont.comp continuous_fst).mul (realHeight_cont.comp continuous_snd.inv)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn ht.continuousOn
  refine ⟨_,(radial_integrable hn even kl).const_mul (realDegree n * 2^(n+1) * |B|^(n+1)),?_⟩
  intro z hz g
  have hb : realHeight z.1 * realHeight z.2⁻¹ ≤ |B| :=
    (le_abs_self _).trans ((hB z hz).trans (le_abs_self B))
  have hi := (height_translate z.1 z.2 g).trans
    (mul_le_mul_of_nonneg_right hb (inv_pos.mpr (height_pos g)).le)
  refine (real_decay_upper n even _).trans ?_
  rw [mul_assoc (realDegree n * _), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr (height_pos _)).le hi _)
    (by unfold realDegree; positivity)

end QuadraticTwists.Hilbert.Hecke
