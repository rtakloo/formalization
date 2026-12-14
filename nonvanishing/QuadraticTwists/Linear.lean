import QuadraticTwists.BothMeasures
import QuadraticTwists.Cost
import QuadraticTwists.SecondStart
import QuadraticTwists.SharpCost
import QuadraticTwists.Mono
import QuadraticTwists.LocalFirst
/-! # The first moment of the sharp mollifier in §10 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset Filter Topology Real
open QuadraticTwists.Squarefree

theorem raw_expansion (B : Box) :
    mean B.J.F B.value =
      (∑ m, sharp B.p B.X m * mean B.J.F (B.atom m))/(2*B.normalizer) := by
  unfold mean
  simp_rw [B.raw,mix,← mul_div_assoc,mul_sum]
  rw [← Finset.sum_div,sum_comm]
  refine congrArg (fun v : ℝ => v/(2*B.normalizer)) ?_
  refine sum_congr rfl fun m _ => ?_
  exact sum_congr rfl fun i _ => by ring

theorem finite_mollified (B : Box) (hn : 1 ≤ B.normalizer)
    (cost : (∑ m, |sharp B.p B.X m|) ≤ B.X^3)
    {E : ℝ} (he : 0 ≤ E) (h : ∀ m, sharp B.p B.X m ≠ 0 →
      |mean B.J.F (B.atom m) - 2 / index B.p m| ≤ E) :
    |mean B.J.F B.value - 1| ≤ B.X^3 * E := by
  have hh : 0 < B.normalizer := zero_lt_one.trans_le hn
  have hi : ∑ m, sharp B.p B.X m * (2 / index B.p m) = 2 * B.normalizer := by
    unfold Box.normalizer
    rw [← Squarefree.first B.p B.prime_gt,Finset.mul_sum]
    exact sum_congr rfl fun m _ => by unfold sharp; ring
  rw [raw_expansion,div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : 0 < 2*B.normalizer)]
  apply le_trans (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2*B.normalizer))
  rw [← hi,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cost he)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro m _
  rw [← mul_sub,abs_mul]
  by_cases hz : sharp B.p B.X m = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h m hz) (abs_nonneg _)

theorem saving (k a A E : ℝ) (hk : 0 < k) :
    (k^a)^3 * (E * k^(-(A+3*a))) = E * k^(-A) := by
  rw [← Real.rpow_mul_natCast hk.le]
  push_cast
  rw [mul_left_comm,← Real.rpow_add hk]
  ring_nf


theorem linear_limit (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ} (ha : 0 < a)
    (H : Petersson.Inputs) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hp : ∀ k i, 0 < weight (J k).F i)
    (ht : Tendsto (fun k => mean (J k).F (box (J k) P a).value) atTop (𝓝 1)) :
    Tendsto (fun k => (box (J k) P a).errorOne (Transfer.tilted (J k).F 1 (hp k)))
      atTop (𝓝 0) := by
  have hg := Transfer.fixed_gram J H hw 0 0
  have hm : Tendsto (fun k => Transfer.total (J k).F 1) atTop (𝓝 1) := by
    simpa only [Transfer.total,Transfer.raw_one,Transfer.index_zero,mean,mul_one,if_pos rfl] using hg
  have hu := (ht.div hm one_ne_zero).sub_const 1
  rw [div_one,sub_self] at hu
  apply hu.congr'
  filter_upwards [hm.eventually_const_lt zero_lt_one] with k hk
  let B := box (J k) P a
  let ν := Transfer.tilted (J k).F 1 (hp k)
  have h : mean (J k).F B.value = Transfer.total (J k).F 1 * ν.avg B.value := by
    unfold mean Law.avg ν
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,Transfer.scaled,Transfer.raw_one]
  change mean (J k).F B.value / Transfer.total (J k).F 1 - 1 = B.errorOne ν
  rw [h,mul_div_cancel_left₀ _ hk.ne',B.first_identity ν (valid _ _ ha)]
  ring


theorem local_atom (B : Box) (hp : ∀ p ∈ B.P, Nat.Prime p) (H : SecondStart.Hecke)
    {E : ℝ} (he : 0 ≤ E)
    (h : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ B.X * ((∏ p ∈ B.P, p : ℕ):ℝ) →
      |firstError B.J n| ≤ E) (m : Divisor B.Place) (hs : sharp B.p B.X m ≠ 0) :
    |mean B.J.F (B.atom m) - 2 / index B.p m| ≤ (3:ℝ)^B.P.card * E := by
  let r := HarmonicBox.ix B m
  have hr : 0 < r := HarmonicBox.ix_pos B m
  have hl := local_first B.J H B.P hp r hr (fun p h => ix_coprime B m p h (hp p h)) he
    (fun n hn hd => h n hn (le_trans (Nat.cast_le.mpr hd) (by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (sharp_support B m hs) (by positivity))))
  rw [mono_discrepancy B m H,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (FirstMoment.character _ _)).trans hl

theorem first_mollified (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ a M A : ℝ} (hm : 0 < M) (ha : 0 < a) (hd : δ + a < 1) (hA : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      sign J.F J.D = 1 → (J.D.q:ℝ) ≤ M * K J ^ δ →
      |mean J.F (box J P a).value - 1| ≤ C * K J ^ (-A) := by
  have heta : 0 < (1-δ-a)/2 := by linarith
  obtain ⟨C,K₁,hC,ht⟩ := FirstMoment.uniform heta (show 0 < A+3*a by positivity) H
  let Q : ℕ := ∏ p ∈ P, p
  have hQ : 1 ≤ Q := prod_pos (fun p h => (hp p h).pos)
  have hfit := Cost.fit (δ := δ) (θ := a/2) (z := 1-(1-δ-a)/2)
    hm (show 1 ≤ (Q:ℝ) by exact_mod_cast hQ) (show (0:ℝ) < 1 by norm_num) (by linarith)
  obtain ⟨K₂,h₂⟩ := eventually_atTop.mp hfit
  refine ⟨3^P.card*C,max K₁ K₂,by positivity,?_⟩
  intro J hk hs hq
  have hk' : 0 < K J := zero_lt_one.trans (weight_gt _)
  have hf := h₂ (K J) ((le_max_right _ _).trans hk) J.D.q (by exact_mod_cast J.D.positive) hq
  unfold Cost.radius at hf
  rw [Real.rpow_one,← Real.rpow_two,← Real.rpow_mul hk'.le,div_mul_cancel₀ a (by norm_num),
    mul_comm (Q:ℝ)] at hf
  let B := box J P a
  have hx : 1 ≤ B.X := valid _ _ ha
  have HE : 0 ≤ C*K J ^ (-(A+3*a)) := by positivity
  have hu := local_atom B hp hh HE (fun n hn hd' => ht J ((le_max_left _ _).trans hk) n
    ⟨hs,hn,(mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (J.D.q:ℝ))).trans hf⟩)
  have hv := finite_mollified B (h_one B hx) (sharp_cost B hx)
    (mul_nonneg (by positivity) HE) hu
  rw [← mul_assoc ((3:ℝ)^B.P.card) C] at hv
  exact hv.trans_eq (saving (K J) a A _ hk')


variable (J : ℕ → Instance) (P : Finset ℕ)

theorem linear (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (hp : ∀ p ∈ P, Nat.Prime p) (hω : ∀ k i, 0 < weight (J k).F i)
    {δ a M : ℝ} (hm : 0 < M) (ha : 0 < a) (hd : δ + a < 1)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M * K (J k) ^ δ) :
    Tendsto (fun k => (box (J k) P a).errorOne (Transfer.tilted (J k).F 1 (hω k)))
      atTop (𝓝 0) := by
  refine linear_limit J P ha H.petersson hw hω ?_
  obtain ⟨C,K₀,_,h⟩ := first_mollified H hh P hp hm ha hd (show (0:ℝ) < 1 by norm_num)
  have ht := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1 by norm_num)).comp hw).const_mul C
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),hs,hq] with k hk hsk hqk
  rw [Real.norm_eq_abs]
  exact h (J k) hk hsk hqk


/-- The nonzero event for normalized harmonic weights requires only
the quadratic trace discrepancy in addition to the external results. -/
theorem harmonic_nonzero (E : PrimeEstimates) (H : FirstMoment.External)
    (hh : SecondStart.Hecke) (hp : ∀ p ∈ P, Nat.Prime p)
    (hω : ∀ k i, 0 < weight (J k).F i)
    {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M * K (J k) ^ δ)
    (h : ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 → Tendsto
      (fun k => (box (J k) P a).errorTwo (Transfer.tilted (J k).F 1 (hω k))) atTop (𝓝 0)) :
    (1-2*δ)/(4+δ) ≤ liminf (fun k =>
      (Transfer.tilted (J k).F 1 (hω k)).mass
        (univ.filter (fun i => (J k).X.central i ≠ 0))) atTop := by
  let ν := fun k => Transfer.tilted (J k).F 1 (hω k)
  have hr (a : ℝ) (ha : 0 < a) (hb : a < (1-2*δ)/3) : Remainder J ν P a :=
    ⟨linear J P H hh hp hω hm ha (by linarith) hw hs hq,h a ha hb⟩
  have hl := weighted J ν P E hp hd hd' hm hw hq hr
  unfold Moments.Family.mass Moments.Family.mean at hl
  simpa [Law.mass,Finset.sum_filter,nonzero,Instance.family,mul_ite,ν] using hl

end QuadraticTwists.Arithmetic.Sieve
