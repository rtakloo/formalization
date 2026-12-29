import HilbertHarmonicSmallValue

/-! §28 lines 6595–6622 and 6652. Compare the second moment of the
actual short prime sum with the reciprocal prime mass. The weight
threshold can depend on θ. The final constant does not. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))}
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 700000

theorem prime_typical_discrepancy (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {K B D θ : ℝ} (hk : 1 < K) (ht : 0 < θ) (ht' : θ < 1/3)
    (hr : 240 ≤ log (log K)) (hu : 148 ≤ θ * log (log K)^2)
    (hm : (∑ j : Places S (K^θ), 1/normP j) ≤ 2*log (log K))
    (s : Finset ι) (w : ι → ℝ) (f : ι → I → ℝ)
    (ww : WW S K B D s w f)
    (law : ∀ i ∈ s, ∀ u : Places S (K^θ) → ℕ, f i (idealIndex u) =
      Primes.basis u (fun q => f i q.val)) :
    let Y := K^(1/(log (log K))^4:ℝ)
    |(∑ i ∈ s, w i * (sharpPrimeSum S K θ (f i))^2) -
      B * ∑ q ∈ below S (K^θ) Y, 1/normP q| ≤ 4*|D|/K^θ := by
  intro Y
  have hk' : 0 < K := zero_lt_one.trans hk
  have tr : WW S K B |D| s w f := by
    intro m hl hmk hc
    refine (ww m hl hmk hc).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D)
      (by positivity)) (by positivity)
  rw [two_mul] at hm
  exact short_bound normP_lower (below S (K^θ) Y) hk rfl hr ht ht' hu
    (show 0 ≤ log (log K) by linarith) le_rfl (below_bound S (K^θ) Y) hm (abs_nonneg D)
    s w (fun i q => f i q.val) (ideal_trace hs tr law)

theorem prime_typical_second (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {M B D θ : ℝ} (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (ht : 0 < θ) (ht' : θ < 1/3) {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (s : ℕ → Finset ι) (w : ℕ → ι → ℝ) (f : ℕ → ι → I → ℝ)
    (ww : ∀ᶠ k in atTop, WW S (K k) B D (s k) (w k) (f k))
    (law : ∀ᶠ k in atTop, ∀ i ∈ s k, ∀ u : Places S (K k^θ) → ℕ,
      f k i (idealIndex u) = Primes.basis u (fun q => f k i q.val)) :
    ∀ᶠ k in atTop, ∑ i ∈ s k, w k i * (sharpPrimeSum S (K k) θ (f k i))^2 ≤
      (2*|B|+4*|D|) * log (log (K k)) := by
  let A := (max M (log 2) + hS.toFinset.card) / log 2 + |1 - log (log 2)|
  have hR := tendsto_log_atTop.comp (tendsto_log_atTop.comp hK)
  filter_upwards [ww,law,hK.eventually (eventually_gt_atTop 1),
    ((tendsto_rpow_atTop ht).comp hK).eventually (eventually_ge_atTop 2),
    hR.eventually (eventually_ge_atTop 240), hR.eventually (eventually_ge_atTop A),
    hR.eventually (eventually_ge_atTop (148/θ))] with k hww hl hk hx hr ha hu
  let X := K k^θ
  let R := log (log (K k))
  let Y := K k^(1/R^4:ℝ)
  change 2 ≤ X at hx
  change 240 ≤ R at hr
  change A ≤ R at ha
  change 148/θ ≤ R at hu
  have h1 : 1 ≤ R := by linarith
  have hθ : 148 ≤ θ * R^2 := by
    rw [mul_comm]
    exact ((div_le_iff₀ ht).mp hu).trans (mul_le_mul_of_nonneg_right
      (by nlinarith : R ≤ R^2) ht.le)
  have hX : X ≤ K k := rpow_le_self_of_one_le hk.le (by linarith)
  have hm' : (∑ q : Places S X, 1/normP q) ≤ 2*R := by
    have he := (abs_le.mp (second_mertens_excluded hS hm hx)).2
    have hg : log (log X) ≤ R := log_le_log (log_pos (by linarith))
      (log_le_log (by linarith) hX)
    exact (sub_le_iff_le_add.mp he).trans (by rw [two_mul]; exact add_le_add ha hg)
  have hd := (abs_le.mp (prime_typical_discrepancy hs hk ht ht' hr hθ hm'
    (s k) (w k) (f k) hww hl)).2
  have hsub : (∑ q ∈ below S X Y, 1/normP q) ≤ 2*R :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ =>
      one_div_nonneg.mpr (by linarith [normP_lower q]))).trans hm'
  have hmain := mul_le_mul (le_abs_self B) hsub
    (sum_nonneg fun q _ => one_div_nonneg.mpr (by linarith [normP_lower q])) (abs_nonneg _)
  have herr := (div_le_self (show 0 ≤ 4*|D| by positivity) (show 1 ≤ X by linarith)).trans
    (le_mul_of_one_le_right (by positivity) h1)
  exact (sub_le_iff_le_add.mp hd).trans ((add_le_add herr hmain).trans_eq (by unfold R; ring))

end QuadraticTwists.Hilbert.Hecke
