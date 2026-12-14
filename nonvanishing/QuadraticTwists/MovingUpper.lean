import QuadraticTwists.MovingExclusions

/-! # Upper comparison along arbitrary admissible sequences in §18 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError Transfer MeasureTheory Finset Real ShortGaussian Filter Topology Typical Gaussian
open scoped Classical

variable (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {δ M a : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)

include hd' hw hq in
theorem half_range : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ K (J k)^(1/2:ℝ) := by
  filter_upwards [hq,((tendsto_rpow_atTop (sub_pos.mpr hd')).comp hw).eventually
    (eventually_ge_atTop M)] with k hk ht
  have h := zero_lt_one.trans (weight_gt (J k))
  refine hk.trans ((mul_le_mul_of_nonneg_right ht (rpow_nonneg h.le δ)).trans_eq ?_)
  change K (J k)^(1/2-δ) * K (J k)^δ = _
  rw [← rpow_add h,sub_add_cancel]

include E hp hd hm hw hq in
theorem moving_cost (ha : 0 < a) (ha' : a < 1/3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, let I := J k
      let S := small (box I P a) (Y (K I))
      B (K I)-2*root (K I)-C ≤ ∑ p ∈ S, 1/(p:ℝ) ∧
      (∑ p ∈ S, 1/(p:ℝ)) ≤ B (K I)+C := by
  obtain ⟨C,hC,ht⟩ := prime_cost ∅ E
  refine ⟨C,hC,?_⟩
  filter_upwards [hw.eventually ht,excluded_reciprocals J P E hp hd hm hw hq,
    hw.eventually (lengths ha ha')] with k hk he hl
  intro I S
  let R := primes (Y (K I))
  let Q := forbidden I P
  have hs : S = R \ Q := by
    change ((primes (K I^a) \ Q).filter fun p : ℕ => (p:ℝ) ≤ Y (K I)) = _
    ext p
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      exact mem_sdiff.mpr ⟨ProductRule.prime_mem (mem_filter.mp h₃).2 h₂,h₄⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨primes_subset hl.2.2.2.1 h₁,h₂⟩,
        (PrimeSum.prime_bounds h₁).2⟩
  simp only [supportSet,sdiff_empty] at hk
  rw [hs]
  have hu : (∑ p ∈ R ∩ Q, 1/(p:ℝ)) ≤ root (K I) :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)).trans he
  have hv : (∑ p ∈ R \ Q, 1/(p:ℝ)) + ∑ p ∈ R ∩ Q, 1/(p:ℝ) =
      ∑ p ∈ R, 1/(p:ℝ) := by
    rw [← sum_union (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2)]
    congr 1
    ext p; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  have hb : B (K I)-root (K I)-C ≤ ∑ p ∈ R, 1/(p:ℝ) := hk.1
  exact ⟨by linarith only [hb,hv,hu],
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)).trans hk.2⟩

variable (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hω : ∀ k i, 0 < weight (J k).F i) (D : Ramanujan) (hn : CentralNonnegative J)
include E hp hd hd' hm hw hq H hh hs hω D hn

theorem moving_upper (ha : 0 < a) (ha' : a < 1/3) : (coord J P a).Upper (law J hω) := by
  have ht := control J P E H.petersson hh ha ha' hw hω
  refine ⟨ht.growth,ht.degree,ht.variance,?_⟩
  intro ε he
  obtain ⟨C,hC,h⟩ := moving_cost J P E hp hd hm hw hq ha ha'
  have hu := first_error_range J P H hh D ha ha' hw (half_range J hd' hw hq) hs
  filter_upwards [h,hu,hw.eventually (lengths ha ha'),hn,
    (mass_limit J H.petersson hw).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    hw.eventually (absorb (by positivity : 0 < 10*exp (2*C+|errorConst|)) he)]
    with k hb herr hl hpos hm hab
  let I := J k
  let S := small (box I P a) (Y (K I))
  have hj := degree_bounds (K I) hl.2.1
  have ht' (i : Fin I.F.d) : (coord J P a).weightedL k i =
      Gaussian.F (degree (K I)) (-sumAt I P a i) * central I i := by
    change |central I i| * _ = _
    rw [abs_of_nonneg (hpos i),mul_comm]; rfl
  have ho (i : Fin I.F.d) : 0 ≤ (coord J P a).weightedL k i := by
    rw [ht']
    exact mul_nonneg (F_nonneg hj.2.1 _) (hpos i)
  apply (harmonic_average_le _ _ (hω k) hm.le ho).trans
  rw [funext ht']
  have hp (p : ℕ) (h : p ∈ S) : Nat.Prime p := (Compare.small_mem h).1
  have hα (p : ℕ) (h : p ∈ S) : alpha I.D p ^ 2 = 1/(p:ℝ) :=
    support_alpha (box I P a) (mem_filter.mp h).1
  have ht₁ := tilt_polynomial I.D S hp hα _ hj.1
  have hr : 0 ≤ root (K I) := rpow_nonneg (by linarith [show 2 ≤ B (K I) from hl.2.1]) _
  apply combine_range (k := K I) (C := C) (by linarith only [hr,hC]) (weight_gt I) hl.2.1 hb.1 hb.2 _ hab
  exact (sub_le_iff_le_add.mp (abs_le.mp herr).2).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht₁ (by norm_num)))

def movingHigh (J : ℕ → Instance) (P : Finset ℕ) (a ξ : ℝ) (k : ℕ) :=
  univ.filter fun i => (J k).X.central i ≠ 0 ∧
    (coord J P a).Z k i + ξ < centralLog (J k) i

theorem moving_loghi (ha : 0 < a) (hb : a < 1/3) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun k => ∑ i ∈ movingHigh J P a ξ k, weight (J k).F i) atTop (𝓝 0) := by
  have ht := moving_upper J P E hp hd hd' hm hw hq H hh hs hω D hn ha hb
  apply raw_of_rare J H.petersson hw hω
  apply (Coordinate.high_rare ht hξ).sub
  filter_upwards [hs] with k hk
  intro i hi
  obtain ⟨h₀,h₁⟩ := (mem_filter.mp hi).2
  have e := FirstMoment.center_real H (J k) hk i
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · change central (J k) i ≠ 0
    exact fun hz => h₀ (by rw [← e,hz,Complex.ofReal_zero])
  · rw [centralLog,← e,Complex.norm_real,Real.norm_eq_abs] at h₁
    exact h₁

end QuadraticTwists.Arithmetic.Joint.LogTilt
