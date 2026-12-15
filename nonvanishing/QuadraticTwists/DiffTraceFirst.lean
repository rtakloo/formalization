import QuadraticTwists.DiffTraceAction

/-! First residue applied to the signed Taylor tests of (21.4).
The coefficient pairing is kept finite until after summation. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Filter Topology Finset Residue Rank
open scoped ContDiff

def single (j : ℕ) (f w : JetSeq) : ℝ :=
  ∑ m ∈ range (j+1), (j.factorial:ℝ) * f (j-m) * ec (-1) m * w m

theorem single_eq (j : ℕ) (f : JetSeq) (u : ℝ) :
    single j f (fun m => u^m) = residue j f u := by
  rw [single,residue,convolution,← Finset.sum_range_reflect,Finset.mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have := mem_range.mp hm
  rw [show j+1-1-m = j-m by omega,show j-(j-m) = m by omega,show -u = -1*u by ring]
  simp only [ec,mul_pow]; ring

def sourceTest (a : ℝ) (g : ℝ → ℝ) (m : ℕ) :=
  ∫ x in (0:ℝ)..a, (0:ℝ)^m * g x - (m:ℝ)*0^(m-1)*J a g x

theorem single_deriv (j : ℕ) (u : ℝ) :
    single j (ec 1) (fun m => (m:ℝ)*u^(m-1)) = -((j:ℝ)*(1-u)^(j-1)) := by
  have h : HasDerivAt (fun x => single j (ec 1) (fun m => x^m))
      (single j (ec 1) (fun m => (m:ℝ)*u^(m-1))) u := by
    unfold single
    apply HasDerivAt.sum
    intro m _
    simpa using (((hasDerivAt_id' u).pow m).const_mul
      ((j.factorial:ℝ)*ec 1 (j-m)*ec (-1) m))
  simp_rw [single_eq,residue_mono] at h
  have h' := (((hasDerivAt_id' u).const_sub 1).pow j)
  simpa using h.unique h'

theorem single_limit_eq (j : ℕ) (a : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    single j (ec 1) (sourceTest a g) = ∫ x in (0:ℝ)..a, g x + j * J a g x := by
  have hg' := hg.continuous
  have hh := (j_smooth hg a).continuous
  let F (m : ℕ) (x : ℝ) := (j.factorial:ℝ)*ec 1 (j-m)*ec (-1) m*
      ((0:ℝ)^m * g x - (m:ℝ)*0^(m-1)*J a g x)
  have hc (m : ℕ) : Continuous (F m) := by unfold F; fun_prop
  have he (x : ℝ) : ∑ m ∈ range (j+1), F m x = g x + j * J a g x := by
    have h : ∑ m ∈ range (j+1), F m x = single j (ec 1) (fun m => (0:ℝ)^m)*g x -
        single j (ec 1) (fun m => (m:ℝ)*0^(m-1))*J a g x := by
      rw [single,single,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
      exact sum_congr rfl fun m _ => by unfold F; ring
    rw [h,single_eq,residue_mono,single_deriv]
    simp [sub_eq_add_neg]
  simp_rw [← he]
  rw [intervalIntegral.integral_finset_sum (fun m _ => (hc m).intervalIntegrable _ _)]
  exact sum_congr rfl fun m _ => (intervalIntegral.integral_const_mul _ _).symm

theorem first_limit {T K : ℕ → ℝ} {q : ℕ → ℕ}
    (st : StirlingRatio) (hk : Tendsto K atTop atTop)
    (he : ∀ᶠ r in atTop, 0 < q r ∧ T r = Real.log (K r * q r))
    (j : ℕ) {g : ℝ → ℝ} (a : ℝ) (hg : ContDiff ℝ ∞ g)
    {W : ℕ → JetSeq}
    (hw : converges W (sourceTest a g)) :
    Tendsto (fun r => single j (jet (arch (K r) (q r) (T r))) (W r)) atTop
      (𝓝 (∫ x in (0:ℝ)..a, g x + j * J a g x)) := by
  obtain ⟨_,hF,_⟩ := factors_limit st hk he
  rw [← single_limit_eq j a hg]
  exact tendsto_finset_sum _ fun m _ => (((hF _).const_mul _).mul_const _).mul (hw m)

end QuadraticTwists.DiffTrace
