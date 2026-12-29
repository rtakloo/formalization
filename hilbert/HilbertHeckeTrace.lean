import HilbertMollified

/-! §28. Compare arbitrary finite Hecke expansions at the level of
individual indices. The trace is required only inside the norm cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real QuadraticTwists.Hilbert.Primes QuadraticTwists.Typical
variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type*}

omit [DecidableEq P] in
theorem order_exists (F : Form P) : ∃ N : ℕ, ∀ i j, F.deg i j ≤ N := by
  refine ⟨univ.sup (fun i => univ.sup (F.deg i)), fun i j => ?_⟩
  exact (le_sup (f := F.deg i) (mem_univ j)).trans
    (le_sup (f := fun i => univ.sup (F.deg i)) (mem_univ i))

omit [DecidableEq P] in
theorem distribute (F : Form P) (s : Finset ι) (w : ι → ℝ) (t : ι → P → ℝ) :
    ∑ i ∈ s, w i * value F (t i) = ∑ j, F.coef j * ∑ i ∈ s, w i * basis (F.deg j) (t i) := by
  simp only [value,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem compare {p : P → ℝ} (hp : ∀ j, 2 ≤ p j) (F : Form P)
    {Z B ε : ℝ} (hs : Supported p F Z)
    (s : Finset ι) (w : ι → ℝ) (t : ι → P → ℝ)
    (trace : ∀ k : P → ℕ, size p k ≤ Z →
      |(∑ i ∈ s, w i * basis k (t i)) - B * (if k = 0 then 1 else 0)| ≤ ε) :
    ∃ (m : ℕ) (M : Model P m), M.p = p ∧ M.a = (fun j => 1/√(p j)) ∧
      |(∑ i ∈ s, w i * value F (t i)) -
        B * M.μ.avg (fun i => value F (fun j => M.T j i))| ≤
        (∑ j, |F.coef j|) * ε := by
  obtain ⟨N,hN⟩ := order_exists F
  obtain ⟨m,M,hp',ha,hq⟩ := quadrature_exists p hp N
  refine ⟨m,M,hp',ha,?_⟩
  unfold Law.avg
  rw [distribute,distribute F univ M.μ.w (fun i j => M.T j i),mul_sum,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases h : F.coef j = 0
  · simp [h]
  rw [mul_left_comm B,← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hdiag := hq (F.deg j) (hN j)
  unfold Law.avg at hdiag
  unfold basis
  rw [hdiag]
  exact trace _ (hs j h)

omit [DecidableEq P] in
theorem smooth_supported {p : P → ℝ} {X : ℝ} (hx : 1 < X)
    {w : ℝ → ℝ} (hw : ∀ x, 1 ≤ x → w x = 0) (d : Squarefree.Divisor P)
    (h : X < Squarefree.index p d) :
    w (log (Squarefree.index p d)/log X) = 0 :=
  hw _ ((one_le_div (log_pos hx)).mpr (log_le_log (zero_lt_one.trans hx) h.le))

end QuadraticTwists.Hilbert.Hecke
