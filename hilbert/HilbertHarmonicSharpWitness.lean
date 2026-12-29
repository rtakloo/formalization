import HilbertMollifierFullEvent
import HilbertHarmonicApproximation

/-! §28 lines 6670–6710. The normalized observable is built from
the incomplete central value, but the event uses the full central value.
The latter stays fixed when the local approximant and length vary. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology
open scoped Classical
set_option maxHeartbeats 1600000
variable {F ι : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)

theorem sharp_small_transfer (U : Finset (FinitePlace F)) {K h : ℕ → ℝ}
    (hk : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (s : ℕ → Finset ι) (v L x : ℕ → ι → ℝ) (Z : ℕ → ι → ℂ)
    (hv : ∀ n, ∀ i ∈ s n, 0 ≤ v n i)
    (law : ∀ᶠ n in atTop, ∀ i ∈ s n, v n i ≠ 0 → omittedEulerLaw U (L n i) (Z n i))
    (small : Tendsto (fun n => ∑ i ∈ s n, v n i *
      (if centralThreshold (K n) (h n/2) < |L n i| then 0 else |x n i|)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s n, v n i *
      (if centralThreshold (K n) (h n) < ‖Z n i‖ then 0 else |x n i|)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun i hi =>
    mul_nonneg (hv n i hi) (by split <;> positivity)) ?_ small
  filter_upwards [law,central_threshold_gap (4^U.card) hk hh] with n he ht
  refine sum_le_sum fun i hi => ?_
  by_cases hw : v n i = 0
  · simp [hw]
  apply mul_le_mul_of_nonneg_left _ (hv n i hi)
  by_cases hz : centralThreshold (K n) (h n) < ‖Z n i‖
  · rw [if_pos hz]
    split <;> positivity
  obtain ⟨a,b,hab,eq⟩ := he i hi hw
  obtain ⟨hne,hb,_⟩ := central_tempered_product U a b hab
  have hu : |L n i| ≤ 4^U.card * ‖Z n i‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [← norm_mul,eq,mul_left_comm,inv_mul_cancel₀ hne,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hle := hu.trans ((mul_le_mul_of_nonneg_left (le_of_not_gt hz) (by positivity)).trans ht)
  rw [if_neg hz,if_neg (not_lt.mpr hle)]

theorem sharp_residue_pos (U : Finset (FinitePlace F)) {κ : ℝ} (h : 0 < κ) :
    0 < excludedResidue (removedPrimeIdeals U) κ := by
  refine mul_pos h (prod_pos fun p hp => sub_pos.mpr ?_)
  obtain ⟨w,_,rfl⟩ := mem_image.mp hp
  rw [one_div]
  apply inv_lt_one_of_one_lt₀
  exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

def sharpObservable (T : Finset (Ideal (𝓞 F))) (K θ : ℝ) (f : ι → I → ℝ) (L : ι → ℝ) (i : ι) :=
  sharpValue T (K^θ) f L i / idealHarmonic (T : Set I) (K^θ)

theorem sharp_observable_limits (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ A δ M D ε θ B W J : ℝ} (hκ : 0 ≤ κ) (hk : 0 < excludedResidue T κ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (he : 0 < ε) (ht : 0 < θ) (hl : θ + ε < 1/3) (hD : 0 ≤ D)
    (K C : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (s : ℕ → Finset ι) (w L : ℕ → ι → ℝ) (f : ℕ → ι → I → ℝ) (E : ℕ → I → ℝ)
    (hw : 0 ≤ W)
    (wt : ∀ᶠ n in atTop, firstWtHyp T (K n) W B (s n) (w n) (fun _ => 1) (L n) (f n))
    (laws : ∀ᶠ n in atTop, |C n| ≤ J ∧
      (∀ i ∈ s n, ∀ u : Places (T : Set (Ideal (𝓞 F))) (K n^θ) → ℕ,
        f n i (idealIndex u) = Primes.basis u (fun q => f n i q.val)) ∧
      sharpTTHyp T (K n^θ) (K n) (excludedResidue T κ) B (C n) (s n) (w n) (L n) (f n) (E n) ∧
      quarterBlocks T (K n) D (ε/2) (E n)) :
    let x := fun n => sharpObservable T (K n) θ (f n) (L n)
    Tendsto (fun n => ∑ i ∈ s n, w n i * x n i) atTop (𝓝 B) ∧
    Tendsto (fun n => ∑ i ∈ s n, w n i * x n i ^ 2) atTop (𝓝 (2*B*(1+θ)/θ)) := by
  intro x
  let S : Set I := T
  let H := fun n => idealHarmonic S (K n^θ)
  let Y := fun n => sharpValue S (K n^θ) (f n) (L n)
  let k := excludedResidue T κ
  let U := (2:ℝ)^T.card * (A + |κ|)
  let P := max M (log 2) + T.card
  let V := exp (14 * (P + 1)) * (|k| + U + U / δ)
  let A' := |2*k| * |B| * (8*V*(P+1) + 2*V*P)
  let C' := |2*k| * |B| * (8*k*(P+1) + 2*V + k*(2*P) + V)
  let D' := 4*squareErrorCost S T.finite_toSet κ A δ M (ε/2)*D
  let Q := fun n => sharpSecond S (K n^θ) (s n) (w n) (L n) (f n)
  have hv := ((tendsto_rpow_atTop ht).comp hK).eventually (eventually_ge_atTop 2)
  have hh : ∀ᶠ n in atTop, |H n - k*log (K n^θ)| ≤ V := by
    filter_upwards [hv] with n hn
    exact harmonic_estimate T hT hd hd' ha count hp _ (one_le_two.trans hn)
  have hq : ∀ᶠ n in atTop, |Q n - 2*k*B*H n*(log (K n)+log (K n^θ))| ≤
      A' + C'*log (K n^θ) + |2*k| *J*H n + D'*K n^(-1/3+ε)*K n^θ := by
    filter_upwards [hv,laws,hK.eventually (eventually_ge_atTop 1)] with n hn law hk'
    change 2 ≤ K n^θ at hn
    obtain ⟨hc,law',tt,quarter⟩ := law
    have hu : (K n^θ)^2 ≤ K n^(2/3:ℝ) := by
      rw [← rpow_mul_natCast (zero_le_one.trans hk')]
      apply rpow_le_rpow_of_exponent_le hk'
      norm_num
      linarith
    refine (sharp_second_remainder T hT hκ hd hd' ha count hp he hk' hn hu hD hc
      (s n) (w n) (L n) (f n) B (E n) law' tt quarter).trans_eq ?_
    unfold A' C' D' H V P U k S
    ring
  let W' := (|κ|+A)*coefficientConstant S T.finite_toSet M (1/10)*W
  have first : ∀ᶠ n in atTop, |(∑ i ∈ s n, w n i * Y n i) - B * H n| ≤ W'*K n^((-4:ℝ)/15) := by
    filter_upwards [hv,wt,hK.eventually (eventually_ge_atTop 1)] with n hn tr hk'
    change 2 ≤ K n^θ at hn
    simpa only [mul_one] using sharp_first_power (S:=S) T.finite_toSet hT (s n)
      (w n) (fun _ => 1) (L n) (f n) hw hk' (by linarith : θ ≤ 1/3) hn hd ha count hp tr
  obtain ⟨h1,h2⟩ := sharp_ratio_limits hK ht hk hl V W' A' C' (|2*k| *J) D' hh first hq
  unfold x sharpObservable
  constructor
  · exact h1.congr' (Eventually.of_forall fun n => by simp only [sum_div,mul_div_assoc,Y,H,S])
  · apply h2.congr'
    refine Eventually.of_forall fun n => ?_
    unfold Q sharpSecond
    simp only [sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold sharpValue idealMollifier sharpIdealX
    ring

theorem harmonic_sharp_witness (U : Finset (FinitePlace F))
    {κ A δ M : ℝ} (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (s : ℕ → Finset ι) (d L : ℕ → ι → ℝ) (Z : ℕ → ι → ℂ)
    (f : ℕ → ι → I → ℝ) (test : ℕ → ℕ → ι → FinitePlace F → ℝ)
    (hd0 : ∀ k, ∀ i ∈ s k, 0 ≤ d k i)
    (ht0 : ∀ n k, ∀ i ∈ s k, ∀ v ∈ U, 0 ≤ test n k i v)
    (m z : ℕ → FinitePlace F → ℝ) (sign : ℝ) :
    let T := removedPrimeIdeals U
    let w := fun n k i => d k i * ∏ v ∈ U, test n k i v
    let plus := fun n => (∏ v ∈ U, m n v) + sign * (∏ v ∈ U, z n v)
    let hit := fun k i => centralThreshold (K k) (h k) < ‖Z k i‖
    (∀ n, ∀ᶠ k in atTop, ∀ i ∈ s k, w n k i ≠ 0 → omittedEulerLaw U (L k i) (Z k i)) →
    (∀ n, ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ k in atTop,
      firstWtHyp T (K k) W (plus n) (s k) (w n k) (fun _ => 1) (L k) (f k)) →
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n, ∃ (D J ε : ℝ) (C : ℕ → ℝ) (E : ℕ → I → ℝ),
      0 ≤ D ∧ 0 < ε ∧ θ + ε < 1/3 ∧ ∀ᶠ k in atTop, |C k| ≤ J ∧
      (∀ i ∈ s k, ∀ u : Places (T : Set (Ideal (𝓞 F))) (K k^θ) → ℕ,
        f k i (idealIndex u) = Primes.basis u (fun q => f k i q.val)) ∧
      sharpTTHyp T (K k^θ) (K k) (excludedResidue T κ) (plus n) (C k) (s k) (w n k) (L k) (f k) (E k) ∧
      quarterBlocks T (K k) D (ε/2) (E k)) →
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n,
      Tendsto (fun k => ∑ i ∈ s k, w n k i * (if centralThreshold (K k) (h k/2) < |L k i|
        then 0 else |sharpObservable T (K k) θ (f k) (L k) i|)) atTop (𝓝 0)) →
    ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ n, ∃ x : ℕ → ι → ℝ,
      Tendsto (fun k => ∑ i ∈ s k, w n k i * x k i) atTop (𝓝 (plus n)) ∧
      Tendsto (fun k => ∑ i ∈ s k, w n k i * x k i ^ 2) atTop (𝓝 (2*plus n*(1+θ)/θ)) ∧
      Tendsto (fun k => ∑ i ∈ s k, w n k i * (if hit k i then 0 else |x k i|)) atTop (𝓝 0) := by
  intro T w plus hit euler first second small θ hθ hθ' n
  have hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime := by
    intro p hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    exact ⟨v.maximalIdeal.ne_bot,v.maximalIdeal.isPrime⟩
  obtain ⟨W,hW,wt⟩ := first n
  obtain ⟨D,J,ε,C,E,hD,he,hl,tt⟩ := second θ hθ hθ' n
  let x := fun k => sharpObservable T (K k) θ (f k) (L k)
  obtain ⟨h1,h2⟩ := sharp_observable_limits T hT hκ.le (sharp_residue_pos U hκ)
    hd hd' ha count hp he hθ hl hD K C hK s (w n) L f E hW wt tt
  refine ⟨x,h1,h2,?_⟩
  exact sharp_small_transfer U hK hh s (w n) L x Z
    (fun k i hi => mul_nonneg (hd0 k i hi) (prod_nonneg (ht0 n k i hi)))
    (euler n) (small θ hθ hθ' n)

end QuadraticTwists.Hilbert.Hecke
