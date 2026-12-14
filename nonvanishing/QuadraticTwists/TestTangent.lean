import QuadraticTwists.CenterTest
import QuadraticTwists.HarmonicSmoothing

/-! # Weighted threshold events with no limit for the test mean

Apply a fixed tangent to the centered moments. The test is bounded and
nonnegative, but may vanish identically on some rows. The limiting
argument only needs an upper bound for its full harmonic mass. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Finset Real Filter Topology TraceError Moments

theorem tangent_term {r f x E C : ℝ} (hr : 0 < r) (hf : 0 ≤ f) (hC : f ≤ C)
    (hE : r*E ≤ 1) (good : Prop) [Decidable good] :
    2*r*(f*(x-1)) - r^2*(f*(x^2-E)) - 2*r*C*(if good then 0 else |x|) + r*f ≤
      if good then f else 0 := by
  have he := mul_nonneg (mul_nonneg hr.le hf) (sub_nonneg.mpr hE)
  split
  · nlinarith only [he,mul_nonneg hf (sq_nonneg (1-r*x))]
  · have ht : f*x ≤ C*|x| :=
      (mul_le_mul_of_nonneg_left (le_abs_self x) hf).trans
        (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
    nlinarith only [he,mul_le_mul_of_nonneg_left ht hr.le,mul_nonneg hf (sq_nonneg (r*x))]

theorem tangent_sum (F : Population) (A : Finset (Fin F.d)) (f v : Fin F.d → ℝ)
    (hω : ∀ i, 0 < weight F i) {r E C : ℝ} (hr : 0 < r)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ C) (hE : r*E ≤ 1) :
    2*r*mean F (fun i => f i*(v i-1)) - r^2*mean F (fun i => f i*((v i)^2-E)) -
      2*r*C*mean F (fun i => if i ∈ A then 0 else |v i|) + r*mean F f ≤
        ∑ i ∈ A, weight F i * f i := by
  have H (i : Fin F.d) : 2*r*(weight F i * (f i*(v i-1))) -
      r^2*(weight F i * (f i*((v i)^2-E))) -
      2*r*C*(weight F i * if i ∈ A then 0 else |v i|) + r*(weight F i*f i) ≤
      if i ∈ A then weight F i * f i else 0 := by
    have h := mul_le_mul_of_nonneg_left
      (tangent_term (x := v i) hr (hf i).1 (hf i).2 hE (i ∈ A)) (hω i).le
    split_ifs at * <;> linarith only [h]
  have ht := sum_le_sum (s := univ) (fun i _ => H i)
  simpa only [mean,Finset.mul_sum,sum_add_distrib,sum_sub_distrib,← sum_filter,
    filter_mem_eq_inter,univ_inter] using ht

theorem centered_upper (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {a a' δ M : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < a')
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    ∀ᶠ k in atTop, (a/(a+(1+δ))) * expectationTwo (box (J k) P a') ≤ 1 := by
  obtain ⟨hs,hl⟩ := normalizers J P E hp hd hm (ha.trans ha') hw hq
  obtain ⟨U,hU,hu⟩ := conductor J hm hw hq
  have hlt : 1/a' * (1+δ) + 1 < 1/a * (1+δ) + 1 :=
    add_lt_add_right (mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt ha ha')
      (by positivity : 0 < 1+δ)) 1
  have ht := ((hs.mul hU).add hl).eventually_lt_const hlt
  have hpos := ha.trans ha'
  filter_upwards [hu,hs.eventually_const_lt (by positivity : (0:ℝ) < 1/a'),ht]
    with k hck hsk htk
  have h : expectationTwo (box (J k) P a') ≤ 1/a * (1+δ) + 1 :=
    le_trans (add_le_add (mul_le_mul_of_nonneg_left hck hsk.le) le_rfl) htk.le
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a/(a+(1+δ)))).trans_eq
  field_simp
  ring

theorem test_mass_bound (J : ℕ → Instance) (f : ∀ k, Fin (J k).F.d → ℝ)
    (H : Petersson.Inputs) (hω : ∀ k i, 0 < weight (J k).F i)
    {C : ℝ} (hf : ∀ k i, 0 ≤ f k i ∧ f k i ≤ C)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) :
    ∀ᶠ k in atTop, |mean (J k).F (f k)| ≤ 2*|C| := by
  have h := center_trace J H hw (show 0 < (1:ℕ) by decide)
  simp only [eigen_one,if_pos rfl] at h
  filter_upwards [h.eventually_lt_const (show (1:ℝ) < 2 by norm_num)] with k hk
  have hm : 0 ≤ mean (J k).F (f k) :=
    sum_nonneg fun i _ => mul_nonneg (hω k i).le (hf k i).1
  rw [abs_of_nonneg hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk.le (abs_nonneg C))
  unfold mean
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left ((hf k i).2.trans (le_abs_self C)) (hω k i).le


/-- A tested lower bound uniform along the given sequence. Both
the test and its total mass may vary with the sequence index. -/
theorem test_tangent (J : ℕ → Instance) (P : Finset ℕ)
    (f : ∀ k, Fin (J k).F.d → ℝ) (b : ℕ → ℝ)
    (E : PrimeEstimates) (H : Petersson.Inputs) (hp : ∀ p ∈ P, Nat.Prime p)
    (hω : ∀ k i, 0 < weight (J k).F i)
    {δ M C : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M * K (J k)^δ)
    (hf : ∀ k i, 0 ≤ f k i ∧ f k i ≤ C)
    (hmiss : ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 → Tendsto (fun k =>
      mean (J k).F (fun i => if i ∈ Transfer.thresholdSet (J k) (b k) then 0 else
        |(box (J k) P a).value i|)) atTop (𝓝 0))
    (h1 : ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 → Tendsto (fun k =>
      mean (J k).F (fun i => f k i * ((box (J k) P a).value i - 1))) atTop (𝓝 0))
    (h2 : ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 → Tendsto (fun k =>
      mean (J k).F (fun i => f k i * (((box (J k) P a).value i)^2 -
        expectationTwo (box (J k) P a)))) atTop (𝓝 0)) :
    Moments.Lower (fun k => (∑ i ∈ Transfer.thresholdSet (J k) (b k), weight (J k).F i * f k i) -
      ((1-2*δ)/(4+δ)) * mean (J k).F (f k)) 0 := by
  let A := (1-2*δ)/3
  let ρ := (1-2*δ)/(4+δ)
  have hA : 0 < A := by unfold A; linarith
  have hi : Tendsto (fun a : ℝ => a) (𝓝[<] A) (𝓝 A) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun a : ℝ => a/(a+(1+δ))) (𝓝[<] A) (𝓝 ρ) := by
    have heq : ρ = A/(A+(1+δ)) := by
      unfold ρ
      rw [div_eq_div_iff (by positivity) (by positivity)]
      unfold A
      ring
    rw [heq]
    exact hi.div (hi.add_const _) (by positivity)
  have ht := ((hlim.sub_const ρ).abs.mul_const (2*|C|)).neg
  rw [sub_self,abs_zero,zero_mul,neg_zero] at ht
  apply lower_of_limit ht
  filter_upwards [Ioo_mem_nhdsLT hA] with a ha
  obtain ⟨a',haa',ha'⟩ := exists_between ha.2
  have ha'p := ha.1.trans haa'
  let r := a/(a+(1+δ))
  have hr : 0 < r := div_pos ha.1 (by linarith [ha.1])
  have he := (((h1 a' ha'p ha').const_mul (2*r)).sub
    ((h2 a' ha'p ha').const_mul (r^2))).sub ((hmiss a' ha'p ha').const_mul (2*r*C))
  simp only [mul_zero,sub_zero] at he
  intro p hlt
  change p < -(|r - ρ| * (2*|C|)) at hlt
  filter_upwards [he.eventually_const_lt (show p + |r-ρ| * (2*|C|) < 0 by linarith),
    centered_upper J P E hp hd hm ha.1 haa' hw hq, test_mass_bound J f H hω hf hw]
    with k hk hck hfk
  have hineq := tangent_sum (J k).F (Transfer.thresholdSet (J k) (b k)) (f k)
    (box (J k) P a').value (hω k) hr (hf k) hck
  have hdiff : -( |r-ρ| * (2*|C|)) ≤ (r-ρ) * mean (J k).F (f k) :=
    (abs_le.mp ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left hfk (abs_nonneg (r-ρ))))).1
  linarith only [hk,hineq,hdiff]

end QuadraticTwists.Arithmetic.Sieve
