import QuadraticTwists.RankQuadratureMeasures
import QuadraticTwists.DiffTraceVolterra

/-! # Uniform approximation on the positive half-line, including the cutoff -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Real Filter Topology Squarefree Finset DiffTrace Rank
open scoped Classical ContDiff

def Approx (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x : ℝ, 0 ≤ x → |F k x - g x| ≤ ε

namespace Approx
variable {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem same (f : ℝ → ℝ) : Approx (fun _ => f) f := fun ε hε =>
  Eventually.of_forall fun _ _ _ => by simpa using hε.le

theorem add (hf : Approx F f) (hg : Approx G g) :
    Approx (fun k x => F k x + G k x) (fun x => f x + g x) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with k h₁ h₂ x hx
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (h₁ x hx) (h₂ x hx)).trans_eq (add_halves ε))

theorem mul_const (hf : Approx F f) (c : ℝ) :
    Approx (fun k x => F k x * c) (fun x => f x * c) := by
  intro ε hε
  have hc : 0 < |c|+1 := by positivity
  filter_upwards [hf _ (div_pos hε hc)] with k h x hx
  rw [← sub_mul,abs_mul]
  exact (mul_le_mul (h x hx) (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    (by positivity)).trans_eq (div_mul_cancel₀ _ hc.ne')

theorem sum {ι : Type} {U : ι → ℕ → ℝ → ℝ} {v : ι → ℝ → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, Approx (U i) (v i)) :
    Approx (fun k x => ∑ i ∈ S, U i k x) (fun x => ∑ i ∈ S, v i x) := by
  induction S using Finset.induction_on with
  | empty => simpa using same (fun _ => 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Approx

namespace Atoms
variable {A : ℕ → Atoms} {a : ℝ}

theorem Regular.discrepancy (h : Regular A a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc 0 a, |(A k).cdf t - t| ≤ ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.2 ε hε] with k hk t ht
  simpa only [id_eq,Real.dist_eq,abs_sub_comm] using (hk t ht).le

theorem Regular.mass (h : Regular A a) (ha : 0 < a) :
    ∀ᶠ k in atTop, ∑ i, (A k).w i ≤ a+1 := by
  filter_upwards [h.discrepancy zero_lt_one] with k hk
  have he := (abs_le.mp (hk a ⟨ha.le,le_rfl⟩)).2
  rw [Atoms.mass (h.1 k)] at he
  linarith

theorem perturb {B : Atoms} (h : B.On a) (hm : ∑ i, B.w i ≤ a+1) {e : ℝ}
    (he : 0 ≤ e) {u v : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc 0 a, |u t - v t| ≤ e) :
    |B.eval u - B.eval v| ≤ (a+1)*e := by
  rw [eval,eval,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hm he)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (h i).1]
  by_cases hw : B.w i = 0
  · simp [hw]
  exact mul_le_mul_of_nonneg_left (hu _ ((h i).2 hw)) (h i).1

theorem Regular.uniform (h : Regular A a) (ha : 0 < a)
    {f g : ℝ → ℝ → ℝ} (hf : ∀ x t, HasDerivAt (f x) (g x t) t)
    (hc : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ Set.Icc 0 a,
      |(A k).eval (f x) - ∫ t in (0:ℝ)..a, f x t| ≤ ε := by
  have hi := (isCompact_Icc (a := 0) (b := a)).prod (isCompact_Icc (a := 0) (b := a))
  obtain ⟨C,hC⟩ := hi.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨D,hD⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
  let W := |C| + |D| + 1
  have hp : 0 < W := by unfold W; positivity
  intro ε hε
  have he : 0 < ε/(W*(1+a)) := by positivity
  filter_upwards [h.discrepancy he] with k hk x hx
  have hcg : Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
  have hd : |f x a| ≤ W := by
    have hh := hD (x,a) ⟨hx,ha.le,le_rfl⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by unfold W; linarith [le_abs_self D,abs_nonneg C])
  have hu (t : ℝ) (ht : t ∈ Set.Icc 0 a) : |g x t| ≤ W := by
    have hh := hC (x,t) ⟨hx,ht⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by unfold W; linarith [le_abs_self C,abs_nonneg D])
  apply (bound ha (h.1 k) (hf x) hcg hp.le hd hu hk).trans_eq
  rw [mul_comm W,mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem Regular.fixed (h : Regular A a) (ha : 0 < a) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Tendsto (fun k => (A k).eval f) atTop (𝓝 (∫ t in (0:ℝ)..a, f t)) := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hf
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := h.uniform ha (f := fun _ => f) (g := fun _ => deriv f)
    (fun _ t => (hd t).hasDerivAt) (hf.continuous.comp continuous_snd)
    (hc.continuous.comp continuous_snd) _ (half_pos hε)
  filter_upwards [he] with k hk
  rw [Real.dist_eq]
  exact (hk 0 ⟨le_rfl,ha.le⟩).trans_lt (half_lt_self hε)

end Atoms
end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
