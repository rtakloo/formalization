import QuadraticTwists.TestedLinear
import QuadraticTwists.QuadraticTilt

/-! # Centered local tests in the passage to counting measure

The square is centered at the actual conductor-dependent main term.
No convergence of the conductor exponent is required. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Finset Real Filter Topology TraceError

def expectationTwo (B : Box) := B.sizeRatio * (B.C / log (K B.J)) + B.logRatio

def LocalSquareMeans (J : ℕ → Instance) (P : Finset ℕ) (a : ℝ) : Prop :=
  ∀ r : ℕ, LocalIndex P r → Tendsto (fun k => let B := box (J k) P a
    mean (J k).F (fun i => eigen (J k).F i r * (B.value i)^2) -
    (if r = 1 then expectationTwo B else 0)) atTop (𝓝 0)

theorem center_trace (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun k => mean (J k).F fun i => eigen (J k).F i r) atTop
      (𝓝 (if r = 1 then 1 else 0)) := by
  simpa only [trace,eigen_one,one_mul] using Transfer.fixed_trace J H hw 1 r one_pos hr

theorem center_linear (J : ℕ → Instance) (P : Finset ℕ)
    (F : FirstMoment.External) (hh : SecondStart.Hecke) (hp : ∀ p ∈ P, Nat.Prime p)
    {a δ M : ℝ} (hm : 0 < M) (ha : 0 < a) (hd' : δ+a < 1)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (had : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) →
      Tendsto (fun k => mean (J k).F (fun i =>
        (∑ s ∈ S, c s * eigen (J k).F i s) * ((box (J k) P a).value i - 1))) atTop (𝓝 0) := by
  intro S c hs
  have ht := tendsto_finset_sum S (fun s h =>
    (center_trace J F.petersson hw (hs s h).1).const_mul (c s))
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq'] at ht
  have hl := (polynomial_limit F hh P hp S hs c J hm ha hd' hw had hq).sub ht
  rw [sub_self] at hl
  apply hl.congr
  intro k
  unfold mean
  simp only [mul_sub,mul_one,sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring

theorem center_square_index (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M)
    (H : Petersson.Inputs) (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (h2 : LocalSquareMeans J P a) {r : ℕ} (hr : LocalIndex P r) :
    Tendsto (fun k => let B := box (J k) P a
      mean (J k).F (fun i => eigen (J k).F i r * ((B.value i)^2 - expectationTwo B)))
      atTop (𝓝 0) := by
  have hg := (center_trace J H hw hr.1).sub_const (if r = 1 then 1 else 0)
  rw [sub_self] at hg
  have ht := (h2 r hr).sub (quadratic_main_vanish J P ha hd hm E hp hw hq hg)
  rw [sub_self] at ht
  apply ht.congr
  intro k
  dsimp only
  unfold mean expectationTwo
  simp only [mul_sub,sum_sub_distrib,sub_mul,Finset.sum_mul]
  simp only [mul_assoc,box]
  split <;> ring

theorem center_square (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M)
    (H : Petersson.Inputs) (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (h2 : LocalSquareMeans J P a) :
    ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) →
      Tendsto (fun k => mean (J k).F (fun i =>
        (∑ s ∈ S, c s * eigen (J k).F i s) *
          (((box (J k) P a).value i)^2 - expectationTwo (box (J k) P a)))) atTop (𝓝 0) := by
  intro S c hs
  have ht := tendsto_finset_sum S (fun s h =>
    (center_square_index J P ha hd hm H E hp hw hq h2 (hs s h)).const_mul (c s))
  simp only [mul_zero,sum_const_zero] at ht
  apply ht.congr
  intro k
  unfold mean
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring

theorem expectationTwo_bound (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M)
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, 0 ≤ expectationTwo (box (J k) P a) ∧
      expectationTwo (box (J k) P a) ≤ C := by
  obtain ⟨hs,hl⟩ := normalizers J P E hp hd hm ha hw hq
  obtain ⟨U,hU,hu⟩ := conductor J hm hw hq
  have ht := (hs.mul hU).add hl
  refine ⟨1/a * (1+δ) + 1 + 1,by positivity,?_⟩
  filter_upwards [hu,hs.eventually_const_lt (by positivity : (0:ℝ) < 1/a),
    hl.eventually_const_lt zero_lt_one,ht.eventually (ge_mem_nhds (lt_add_one _))]
    with k hk hs' hl' ht'
  let B := box (J k) P a
  have hC : 0 ≤ B.C / log (K (J k)) :=
    div_nonneg (log_nonneg (one_le_mul_of_one_le_of_one_le (weight_gt _).le
      (conductor_ge _))) (log_pos (weight_gt _)).le
  exact ⟨add_nonneg (mul_nonneg hs'.le hC) hl'.le,
    le_trans (add_le_add (mul_le_mul_of_nonneg_left hk hs'.le) le_rfl) ht'⟩

theorem center_majorant (F : Population) (v f : Fin F.d → ℝ)
    (hp : ∀ i, 0 < weight F i) {C : ℝ} (hc : 0 ≤ C)
    (hm : mean F (fun _ => 1) ≤ 2) (hf : ∀ i, |f i| ≤ (v i)^2 + C) :
    mean F (fun i => |f i|) ≤ mean F (fun i => (v i)^2) + 2*C := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm hc))
  unfold mean
  rw [Finset.sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left (hf i) (hp i).le

theorem center_bounds (J : ℕ → Instance) (P : Finset ℕ) {a δ M : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M)
    (H : Petersson.Inputs) (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hpos : ∀ k i, 0 < weight (J k).F i) (h2 : LocalSquareMeans J P a) :
    (∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F
      (fun i => |(box (J k) P a).value i - 1|) ≤ A) ∧
    (∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F
      (fun i => |((box (J k) P a).value i)^2 - expectationTwo (box (J k) P a)|) ≤ A) := by
  obtain ⟨C,hC,hc⟩ := expectationTwo_bound J P ha hd hm E hp hw hq
  have hm₁ := center_trace J H hw (show 0 < (1:ℕ) by decide)
  simp only [eigen_one,if_pos rfl] at hm₁
  have hp₁ : LocalIndex P 1 :=
    ⟨one_pos,fun p h h' => (h.ne_one (Nat.eq_one_of_dvd_one h')).elim⟩
  have hm₂ := h2 1 hp₁
  simp only [eigen_one,if_pos rfl,one_mul] at hm₂
  have hh : ∀ᶠ k in atTop, mean (J k).F (fun _ => 1) ≤ 2 ∧
      0 ≤ expectationTwo (box (J k) P a) ∧ expectationTwo (box (J k) P a) ≤ C ∧
      mean (J k).F (fun i => ((box (J k) P a).value i)^2) ≤ C+1 := by
    filter_upwards [hm₁.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),hc,
      hm₂.eventually (ge_mem_nhds zero_lt_one)] with k h₁ h₂ h₃
    exact ⟨h₁,h₂.1,h₂.2,(sub_le_iff_le_add'.mp h₃).trans (add_le_add_right h₂.2 _)⟩
  constructor
  · refine ⟨C+1+2*2,?_⟩
    filter_upwards [hh] with k hk
    apply le_trans _ (add_le_add hk.2.2.2 le_rfl)
    apply center_majorant _ _ _ (hpos k) (by norm_num) hk.1
    intro i
    have h (x : ℝ) : |x-1| ≤ x^2 + 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]
    exact h _
  · refine ⟨C+1+2*C,?_⟩
    filter_upwards [hh] with k hk
    apply le_trans _ (add_le_add hk.2.2.2 le_rfl)
    apply center_majorant _ _ _ (hpos k) hC.le hk.1
    intro i
    exact (abs_sub _ _).trans (add_le_add (abs_of_nonneg (sq_nonneg _)).le
      ((abs_of_nonneg hk.2.1).le.trans hk.2.2.1))

end QuadraticTwists.Arithmetic.Sieve
