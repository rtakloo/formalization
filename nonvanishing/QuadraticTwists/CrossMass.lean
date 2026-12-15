import QuadraticTwists.MixedCharacter
import QuadraticTwists.CrossMain
import QuadraticTwists.BoundaryMass

/-! The actual normalizing masses in §20.3, using the moving harmonic-box estimates. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Filter Topology Finset
open QuadraticTwists.Exceptions.PairEuler

theorem cross_mass (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Tendsto (fun k => ((box (J k) P a).normalizer : ℂ) /
      (cQ ((J k).D.q.primeFactors ∪ P) * (a * log (K (J k)) : ℝ))) atTop (𝓝 1) := by
  obtain ⟨A,hA,hP⟩ := E
  obtain ⟨T,hT,hb⟩ := budget_growth J P hd hm hw hq
  let B := fun k => box (J k) P a
  let u := fun k => budget (J k) P
  let D := Harmonic.K (HarmonicBox.budget A)
  let C := HarmonicBox.budget A * exp 4
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (HarmonicBox.budget_ge hA)) (exp_pos _)
  have hx (k) : 1 < (B k).X := Real.one_lt_rpow (weight_gt (J k)) ha
  have h (k) : PrimeSum.Harmonic (B k) (D*(1+log (u k))^2) ∧
      1/(C*(1+log (u k))) ≤ (B k).c := by
    have hm' := HarmonicBox.mertens_of_standard (B k) hp hA hP (budget_one (J k) P)
    exact HarmonicBox.estimate (B k) hp hm' (budget_bound _ _)
  have hc (k) := Growth.compare (J k) P (budget_one _ _) hC ha (h k).2
  have ht := Growth.moving_log (u := u) hT (Real.tendsto_log_atTop.comp hw)
    (hb.mono fun k hk => ⟨budget_one _ _,hk⟩)
  have he : Tendsto (fun k => (1+log (u k))^2 / ((B k).c * log (B k).X)) atTop (𝓝 0) := by
    have h₀ := ht.const_mul (C/a)
    rw [mul_zero] at h₀
    apply squeeze_zero_norm' _ h₀
    refine Eventually.of_forall fun k => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (hc k).1.le)]
    exact (hc k).2
  have h₁ : Tendsto (fun k => (B k).normalizer / ((B k).c * log (B k).X) - 1)
      atTop (𝓝 0) := by
    have h₀ := he.const_mul D
    rw [mul_zero] at h₀
    apply squeeze_zero_norm' _ h₀
    refine Eventually.of_forall fun k => ?_
    have hn := (hc k).1
    rw [Real.norm_eq_abs, div_sub_one hn.ne',abs_div,abs_of_pos hn,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((h k).1 _ (hx k).le le_rfl) hn.le
  have h₂ : Tendsto (fun k => (B k).normalizer / ((B k).c * log (B k).X)) atTop (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using h₁.add_const 1
  have h₃ := (Complex.continuous_ofReal.tendsto _).comp h₂
  rw [Complex.ofReal_one] at h₃
  apply h₃.congr
  intro k
  have hX : log (B k).X = a * log (K (J k)) := Real.log_rpow (zero_lt_one.trans (weight_gt _)) _
  have hq' : ((B k).c : ℂ) = cQ ((J k).D.q.primeFactors ∪ P) := by
    change ((factor (J k) P : ℝ) : ℂ) = _
    rw [factor, forbidden_eq, Finset.union_comm]
    simp [cQ]
  simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_mul, hq', hX]
  rfl


open QuadraticTwists.Exceptions DirichletCharacter MeasureTheory
open scoped ContDiff

def twistPair (A B : Instance) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) : MovingPair where
  i := A.D.q
  j := B.D.q
  nz := ⟨(Nat.mul_pos A.D.positive B.D.positive).ne'⟩
  ψ := pairChar A.D.χ B.D.χ
  P := P
  primes := hp

theorem twist_nonprincipal (A B : Instance) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : A.D.value ≠ B.D.value) : (twistPair A B P hp).ψ ≠ 1 := by
  intro ht
  have he := mul_eq_one_iff_eq_inv.mp (show
    changeLevel (dvd_mul_right A.D.q B.D.q) A.D.χ *
    changeLevel (dvd_mul_left B.D.q A.D.q) B.D.χ = 1 from ht)
  rw [← map_inv, Gauss.involution B.D.χ B.D.quadratic] at he
  apply hd
  apply MixedCharacter.primitive_unique
  intro z hi hj
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hi.mul_right hj)
  unfold Twist.value
  rw [← MixedCharacter.unit_cast A.D.χ (dvd_mul_right _ _) hu, he,
    MixedCharacter.unit_cast B.D.χ (dvd_mul_left _ _) hu]

theorem twist_main_limit (A B : ℕ → Instance) (hAB : ∀ k, K (B k) = K (A k))
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) {C : ℝ} (hh : Ratio.Hadamard C)
    {δ M θ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (hθ : 0 < θ)
    (hw : Tendsto (fun k => K (A k)) atTop atTop)
    (ha : ∀ᶠ k in atTop, ((A k).D.q:ℝ) ≤ M*K (A k)^δ)
    (hb : ∀ᶠ k in atTop, ((B k).D.q:ℝ) ≤ M*K (A k)^δ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K (A k))
    (hne : ∀ᶠ k in atTop, (A k).D.value ≠ (B k).D.value)
    (hz : ∀ᶠ k in atTop, ∀ s : ℂ, ‖s-1‖ ≤ radius θ (K (A k)) (t k) →
      LFunction (twistPair (A k) (B k) P hp).ψ.primitiveCharacter s ≠ 0)
    {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hsup : ∀ u, 1 ≤ u → h u = 0) (mean : ℂ) :
    Tendsto (fun k => (twistPair (A k) (B k) P hp).mainTerm (θ * log (K (A k))) h mean
      (box (A k) P θ).normalizer (box (B k) P θ).normalizer) atTop
      (𝓝 (mean * (((∫ y in Set.Ioc (0:ℝ) 1, h y : ℝ) : ℂ)^2))) := by
  have hw' : Tendsto (fun k => K (B k)) atTop atTop := by simpa only [hAB] using hw
  have hb' : ∀ᶠ k in atTop, ((B k).D.q:ℝ) ≤ M*K (B k)^δ := by simpa only [hAB] using hb
  have hj := cross_mass B P E hp hd hm hθ hw' hb'
  simp only [hAB] at hj
  refine MovingPair.main_limit (fun k => twistPair (A k) (B k) P hp) hh hθ hw ht htK ?_
    (P := P) (Eventually.of_forall fun _ => rfl) hs hc hsup mean
    (cross_mass A P E hp hd hm hθ hw ha) hj
  filter_upwards [hne,hz,ha,hb,product_range hw hd' M] with k hn hzero hi hj' hk
  refine ⟨twist_nonprincipal _ _ P hp hn,?_,hzero⟩
  change (((A k).D.q * (B k).D.q : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  rw [sq] at hk
  exact (mul_le_mul hi hj' (by positivity) ((Nat.cast_nonneg _).trans hi)).trans hk

end QuadraticTwists.Arithmetic.Sieve
