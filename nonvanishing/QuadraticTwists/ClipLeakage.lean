import QuadraticTwists.SharpLeakage
import QuadraticTwists.ObservableBound

/-! # The sharp detection estimate for fixed clipped harmonic laws

The local test and the positive part of the fixed square-index polynomial
are bounded independently of the weight and conductor, for fixed N.
This group of bounds is used only for the norm of the mollifier alone.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Instance TraceError Real Filter Topology Finset
open Squarefree (mix sharp)

/-- Cost of a bounded positive part and a bounded local factor under
normalization by the actual total of the reweighted law. -/
theorem clip_mollifier_bound (B : Box) (N : ℕ) (hω : ∀ i, 0 < weight B.J.F i)
    (ht : 1/2 ≤ Transfer.total B.J.F N)
    {A R : ℝ} (hA : 0 ≤ A)
    (ho : ∀ i, |Transfer.observable B.J.F N i| ≤ A)
    (hf : ∀ i, |test B.J B.P i| ≤ R) :
    (Transfer.tilted B.J.F N hω).sq univ B.moll ≤
      2 * (A * R^2 * mean B.J.F (fun i => (mix (sharp B.p B.X) B.monomial i)^2)) := by
  let ν := Transfer.tilted B.J.F N hω
  have h₁ : ν.sq univ B.moll ≤ 2 * (Transfer.total B.J.F N * ν.sq univ B.moll) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (ν.sq_nonneg' univ B.moll) (by linarith)
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold Law.sq ν mean
  rw [Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  dsimp only
  rw [← mul_assoc,Transfer.scaled,Transfer.raw,Box.moll,mul_pow]
  have hi := max_le ((le_abs_self _).trans (ho i)) hA
  have hj : test B.J B.P i ^ 2 ≤ R^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf i) _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hi (hω i).le)
    (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) (by positivity) (by
      exact mul_nonneg (hω i).le hA)).trans_eq ?_
  ring

/-- For any family of probability laws, an eventual fifth-power norm
bound for the sharp mollifier suffices for the weaker threshold. -/
theorem leakage_of_norm (J : ℕ → Instance) (μ : Weights J) (P : Finset ℕ)
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p) {a δ M ε C : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (h : ∀ᶠ k in atTop, (μ k).sq univ (box (J k) P a).moll ≤ 2 * (C*(log (K (J k)))^5)) :
    Tendsto ((family J μ).leakage (event J μ (fun k => log (K (J k)) ^ (-(3/2:ℝ)-ε)))
      (stat J μ P a)) atTop (𝓝 0) := by
  have hl := lower_normalizer_excluding J P E hp ha hd hm (t := ε/2) (by positivity) hw hq
  have hr := (((tendsto_rpow_neg_atTop he).comp (Real.tendsto_log_atTop.comp hw)).const_mul
    (2*C)).sqrt
  rw [mul_zero,Real.sqrt_zero] at hr
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hr
  filter_upwards [h,hl] with k hn hlk
  let b := fun k => log (K (J k)) ^ (-(3/2:ℝ)-ε)
  have hx := Real.log_pos (weight_gt (J k))
  apply Real.abs_le_sqrt
  apply (sharp_leakage_bound J μ P a b k (Real.rpow_pos_of_pos hx _) (by
    unfold b; positivity) hlk).trans
  exact (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans_eq (leakage_powers hx ε C)


/-- The norm estimate for the full local test factor, at any fixed
positive truncation and any fixed set of local primes. -/
theorem clip_mollifier_norm (J : ℕ → Instance) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, (Transfer.tilted (J k).F N (T.pos k)).sq univ
      (box (J k) P a).moll ≤ 2 * (C*(log (K (J k)))^5) := by
  obtain ⟨A,hA,ho⟩ := Transfer.observable_bound hh D N
  obtain ⟨C,K₀,hC,hc⟩ := sharp_mix_norm ha ha' H E hh
  refine ⟨A * ((4:ℝ)^P.card)^2 * C,by positivity,?_⟩
  filter_upwards [Transfer.total_adequate T hN,hw.eventually (eventually_ge_atTop K₀)]
    with k ht hk
  let B := box (J k) P a
  apply (clip_mollifier_bound B N (T.pos k) ht.le hA.le (ho (J k).F)
    (Transfer.test_bound D (J k) P hp)).trans
  rw [mul_assoc (A * _ ^ 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hc (J k) hk P) (by positivity)) (by norm_num)

/-- No uniformity in N is needed. The lower bound for the normalizer
is applied with the prime set of the fixed square-index truncation. -/
theorem clip_leakage (J : ℕ → Instance) (E : PrimeEstimates) (H : Petersson.Inputs)
    (hh : SecondStart.Hecke) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    {N : ℕ} (hN : 0 < N) {a δ M ε : ℝ} (ha : 0 < a) (ha' : a < 1/3)
    (hd : 0 ≤ δ) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    let μ := fun k => Transfer.tilted (J k).F N (T.pos k)
    Tendsto ((family J μ).leakage (event J μ (fun k => log (K (J k)) ^ (-(3/2:ℝ)-ε)))
      (stat J μ (Transfer.places N) a)) atTop (𝓝 0) := by
  intro μ
  obtain ⟨C,_,hc⟩ := clip_mollifier_norm J _ (Transfer.places_prime N)
    E H hh T D hN ha (by linarith) hw
  exact leakage_of_norm J μ _ E (Transfer.places_prime N) ha hd hm he hw hq hc

end QuadraticTwists.Arithmetic.Sieve
