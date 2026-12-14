import QuadraticTwists.CubeBasis
import QuadraticTwists.VerticalTrace

/-! # Extending fixed-index trace formulas to continuous local tests -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Sieve TraceError Finset Real Filter Topology MeasureTheory

/-- Uniform approximation passes to signed averages of eventually bounded
total variation. The limiting density may also have either sign. -/
theorem trace_of_approx {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ) (hg : Continuous g) {d : ℕ → ℕ}
    (w : ∀ k, Fin (d k) → ℝ) (z : ∀ k, Fin (d k) → X)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᶠ k in atTop, ∑ i, |w k i| ≤ C)
    (G : X → ℝ) (hG : Continuous G)
    (hap : ∀ δ : ℝ, 0 < δ → ∃ f : X → ℝ, Continuous f ∧ (∀ x, |G x - f x| ≤ δ) ∧
      Tendsto (fun k => ∑ i, w k i * f (z k i)) atTop (𝓝 (∫ x, f x * g x ∂μ))) :
    Tendsto (fun k => ∑ i, w k i * G (z k i)) atTop (𝓝 (∫ x, G x * g x ∂μ)) := by
  have hInt (f : X → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A := ∫ x, |g x| ∂μ
  have hA : 0 ≤ A := integral_nonneg (fun _ => abs_nonneg _)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := ε / (C+A+1)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (C+A+1) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨f,hf,he',ht⟩ := hap δ hd
  have hi : dist (∫ x, f x * g x ∂μ) (∫ x, G x * g x ∂μ) ≤ δ * A := by
    rw [dist_comm,dist_eq_norm,← integral_sub (hInt _ (hG.mul hg)) (hInt _ (hf.mul hg))]
    refine (norm_integral_le_of_norm_le ((hInt g hg).abs.const_mul δ) ?_).trans_eq
      (integral_const_mul _ _)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (he' x) (abs_nonneg _)
  filter_upwards [hb,Metric.tendsto_nhds.mp ht δ hd] with k hk ht'
  have hs : dist (∑ i, w k i * G (z k i)) (∑ i, w k i * f (z k i)) ≤ C * δ := by
    rw [Real.dist_eq,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hk hd.le))
    rw [Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (he' _) (abs_nonneg _)
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hs
    ((dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le ht' hi))).trans_eq ?_)
  linarith only [he]

/-- Signed weights with a uniform eventual bound on their total variation. -/
theorem continuous_trace_bounded (J : ℕ → Instance) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (D : Ramanujan) (H : SecondStart.Hecke)
    (μ : Measure (Cube P)) [IsFiniteMeasure μ] (g : Cube P → ℝ) (hg : Continuous g)
    (w : ∀ k, Fin (J k).F.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ k in atTop, ∑ i, |w k i| ≤ C)
    (h : ∀ r : ℕ, LocalIndex P r → Tendsto (fun k => ∑ i, w k i * eigen (J k).F i r)
      atTop (𝓝 (∫ x, basis r x * g x ∂μ))) (G : Cube P → ℝ) (hG : Continuous G) :
    Tendsto (fun k => ∑ i, w k i * G (coords P hp D (J k).F i)) atTop
      (𝓝 (∫ x, G x * g x ∂μ)) := by
  apply trace_of_approx μ g hg w (fun k => coords P hp D (J k).F) hC hb G hG
  intro δ hδ
  obtain ⟨S,c,hS,hf⟩ := basis_approx P hp G hG hδ
  refine ⟨fun x => ∑ s ∈ S, c s * basis s x,?_,hf,?_⟩
  · exact continuous_finset_sum _ fun s _ => continuous_const.mul (basis_continuous P s)
  have hi (s : ℕ) : Integrable (fun x => c s * (basis s x * g x)) μ :=
    (continuous_const.mul ((basis_continuous P s).mul hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht := tendsto_finset_sum S fun s hs => (h s (hS s hs)).const_mul (c s)
  simp only [Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum S (fun s _ => hi s)]
  simp only [integral_const_mul]
  apply ht.congr
  intro k
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun s hs => ?_
  rw [basis_coords P hp D H (hS s hs),mul_left_comm]

/-- For nonnegative weights the trace at index one controls their total mass. -/
theorem continuous_trace (J : ℕ → Instance) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (D : Ramanujan) (H : SecondStart.Hecke)
    (μ : Measure (Cube P)) [IsFiniteMeasure μ] (g : Cube P → ℝ) (hg : Continuous g)
    (w : ∀ k, Fin (J k).F.d → ℝ) (hw : ∀ k i, 0 ≤ w k i)
    (h : ∀ r : ℕ, LocalIndex P r → Tendsto (fun k => ∑ i, w k i * eigen (J k).F i r)
      atTop (𝓝 (∫ x, basis r x * g x ∂μ))) (G : Cube P → ℝ) (hG : Continuous G) :
    Tendsto (fun k => ∑ i, w k i * G (coords P hp D (J k).F i)) atTop
      (𝓝 (∫ x, G x * g x ∂μ)) := by
  have ht := h 1 ⟨Nat.one_pos,fun _ hp' hd => (hp'.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩
  simp only [basis_one,eigen_one,mul_one,one_mul] at ht
  refine continuous_trace_bounded J P hp D H μ g hg w
    (C := |∫ x, g x ∂μ|+1) (by positivity) ?_ h G hG
  filter_upwards [ht.eventually (ge_mem_nhds ((le_abs_self _).trans_lt (lt_add_one _)))]
    with k hk
  simpa only [abs_of_nonneg (hw k _)] using hk

end QuadraticTwists.Arithmetic.Transfer
