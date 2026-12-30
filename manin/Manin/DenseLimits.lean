import Manin.ApproxLimit

/-! §3, Proposition 3.1. Uniformly bounded linear functionals that
converge on product tests converge on their closed linear span. -/

namespace Manin
open Filter Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l : Filter ι} {L : ι → E →L[ℂ] ℂ} {P : E →L[ℂ] ℂ} {S : Set E}

theorem tendsto_on_test_span (ht : ∀ f ∈ S, Tendsto (fun i => L i f) l (𝓝 (P f)))
    {f : E} (hf : f ∈ Submodule.span ℂ S) : Tendsto (fun i => L i f) l (𝓝 (P f)) := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact ht x hx
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul c x _ hx => simpa only [map_smul,smul_eq_mul] using hx.const_mul c

theorem tendsto_of_dense_test_span {M : ℝ} (hM : ∀ i, ‖L i‖ ≤ M)
    (hd : Dense (Submodule.span ℂ S : Set E))
    (ht : ∀ f ∈ S, Tendsto (fun i => L i f) l (𝓝 (P f))) (f : E) :
    Tendsto (fun i => L i f) l (𝓝 (P f)) := by
  refine tendsto_of_uniform_approximation (abs_nonneg M) (norm_nonneg P) fun δ hδ => ?_
  obtain ⟨g,hdist,hg⟩ := Metric.dense_iff.mp hd f δ hδ
  rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hdist
  refine ⟨fun i => L i g,P g,tendsto_on_test_span ht hg,fun i => ?_,?_⟩
  · rw [← map_sub,mul_comm δ]
    exact ((L i).le_opNorm _).trans
      (mul_le_mul ((hM i).trans (le_abs_self _)) hdist.le (norm_nonneg _) (abs_nonneg _))
  · rw [← map_sub,mul_comm δ]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _))

end Manin
