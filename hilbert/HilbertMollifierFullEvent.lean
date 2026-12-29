import HilbertMixedPrimeSet
import HilbertMollifierSharpRatio
import HilbertEuler
import HilbertMellinGood

/-! §28 lines 6682–6686. Zero parameters encode missing Euler roots.
Only the fixed omitted set enters the threshold comparison. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology
open scoped Classical
set_option maxHeartbeats 800000
variable {F ι : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
local notation "P" => FinitePlace F

def centralThreshold (K h : ℝ) := exp (-h * √(log (log K))) / √(log K)

theorem central_threshold_gap {K h : ℕ → ℝ} (C : ℝ) (hk : Tendsto K atTop atTop)
    (hh : Tendsto h atTop atTop) :
    ∀ᶠ n in atTop, C * centralThreshold (K n) (h n) ≤ centralThreshold (K n) (h n/2) := by
  have hl := tendsto_log_atTop.comp hk
  have hz : Tendsto (fun n => √(log (log (K n)))) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp (tendsto_log_atTop.comp hl)
  exact Density.threshold_gap (t:=fun n => √(log (K n))) C hh hz
    ((hl.eventually (eventually_gt_atTop 0)).mono fun _ hn => Real.sqrt_pos.mpr hn)

theorem central_tempered_root (w : P) (a : ℂ) (ha : ‖a‖ ≤ 1) :
    let q := (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
    let d := 1 - a * (Ideal.absNorm w.maximalIdeal.asIdeal:ℂ)^(-(1/2:ℂ))
    d ≠ 0 ∧ ‖d‖ ≤ 2 ∧ ‖d⁻¹‖ ≤ (1 - q^(-(1/2:ℝ)))⁻¹ := by
  intro q d
  have hq : 1 < q := by
    unfold q
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp : 0 < q := zero_lt_one.trans hq
  have hr := rpow_lt_one_of_one_lt_of_neg hq (by norm_num : -(1/2:ℝ) < 0)
  let z := a * (Ideal.absNorm w.maximalIdeal.asIdeal:ℂ)^(-(1/2:ℂ))
  have hz : ‖z‖ ≤ q^(-(1/2:ℝ)) := by
    unfold z
    rw [norm_mul,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp]
    simp only [Complex.neg_re,Complex.div_ofNat_re,Complex.one_re]
    exact mul_le_of_le_one_left (by positivity) ha
  have hl : 1 - q^(-(1/2:ℝ)) ≤ ‖d‖ := by
    have h := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at h
    exact (sub_le_sub_left hz _).trans h
  refine ⟨norm_pos_iff.mp ((sub_pos.mpr hr).trans_le hl),?_,?_⟩
  · refine (norm_sub_le (1:ℂ) z).trans ?_
    rw [norm_one]
    linarith
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hr) hl

theorem central_tempered_factor (w : P) (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    goodEuler w a b (1/2) ≠ 0 ∧ ‖(goodEuler w a b (1/2))⁻¹‖ ≤ 4 ∧
    ‖goodEuler w a b (1/2)‖ ≤ ((1-(Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(1/2:ℝ)))⁻¹)^2 := by
  obtain ⟨na,ua,va⟩ := central_tempered_root w a ha
  obtain ⟨nb,ub,vb⟩ := central_tempered_root w b hb
  unfold goodEuler
  refine ⟨mul_ne_zero (inv_ne_zero na) (inv_ne_zero nb),?_,?_⟩
  · rw [mul_inv,inv_inv,inv_inv,norm_mul]
    exact (mul_le_mul ua ub (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [norm_mul,sq]
  exact mul_le_mul va vb (norm_nonneg _) ((norm_nonneg _).trans va)

theorem central_tempered_product (U : Finset (FinitePlace F)) (a b : P → ℂ)
    (ht : ∀ w ∈ U, ‖a w‖ ≤ 1 ∧ ‖b w‖ ≤ 1) :
    let z := ∏ w ∈ U, goodEuler w (a w) (b w) (1/2)
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ 4^U.card ∧
      ‖z‖ ≤ ∏ w ∈ U, ((1-(Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(1/2:ℝ)))⁻¹)^2 := by
  intro z
  have h (w) (hw : w ∈ U) := central_tempered_factor w _ _ (ht w hw).1 (ht w hw).2
  refine ⟨prod_ne_zero_iff.mpr (fun w hw => (h w hw).1),?_,?_⟩
  · unfold z
    rw [← prod_inv_distrib,norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun w hw => (h w hw).2.1
  unfold z
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun w hw => (h w hw).2.2

def omittedEulerLaw (U : Finset (FinitePlace F)) (L : ℝ) (Z : ℂ) :=
  ∃ a b : FinitePlace F → ℂ, (∀ w ∈ U, ‖a w‖ ≤ 1 ∧ ‖b w‖ ≤ 1) ∧
    Z = (L:ℂ) * ∏ w ∈ U, goodEuler w (a w) (b w) (1/2)

theorem full_event_transfer (U : Finset (FinitePlace F)) {K h : ℕ → ℝ}
    (hk : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (s : ℕ → Finset ι) (v L : ℕ → ι → ℝ) (Z : ℕ → ι → ℂ)
    (hv : ∀ n, ∀ i ∈ s n, 0 ≤ v n i)
    (law : ∀ᶠ n in atTop, ∀ i ∈ s n, v n i ≠ 0 → omittedEulerLaw U (L n i) (Z n i))
    {r : ℝ} (lower : Moments.Lower (fun n => ∑ i ∈ s n, v n i *
      (if centralThreshold (K n) (h n/2) < |L n i| then 1 else 0)) r) :
    Moments.Lower (fun n => ∑ i ∈ s n, v n i *
      (if centralThreshold (K n) (h n) < ‖Z n i‖ then 1 else 0)) r := by
  intro p hp
  filter_upwards [lower p hp,law,central_threshold_gap (4^U.card) hk hh] with n hn he ht
  refine hn.trans_le (sum_le_sum fun i hi => ?_)
  by_cases hw : v n i = 0
  · simp [hw]
  obtain ⟨a,b,hab,hz⟩ := he i hi hw
  obtain ⟨hne,hb,_⟩ := central_tempered_product U a b hab
  have hu : |L n i| ≤ 4^U.card * ‖Z n i‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [← norm_mul,hz,mul_left_comm,inv_mul_cancel₀ hne,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (hv n i hi)
  split
  next h =>
    rw [if_pos]
    by_contra! h'
    exact (not_lt_of_ge (hu.trans ((mul_le_mul_of_nonneg_left h' (by positivity)).trans ht))) h
  next => split <;> norm_num


def removedPrimeIdeals (U : Finset (FinitePlace F)) :=
  U.image fun w => w.maximalIdeal.asIdeal

theorem removed_prime_set (U : Finset (FinitePlace F)) :
    (removedPrimeIdeals U : Set (Ideal (𝓞 F))) = mixedPrimeSet U := by
  ext p
  simp [removedPrimeIdeals,mixedPrimeSet]

theorem sharp_full_event (U : Finset (FinitePlace F))
    (T : Finset (Ideal (𝓞 F))) (hU : T = removedPrimeIdeals U)
    {κ A δ M D ε θ B W J : ℝ} (hκ : 0 ≤ κ) (hk : 0 < excludedResidue T κ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (he : 0 < ε) (ht : 0 < θ) (hl : θ + ε < 1/3) (hD : 0 ≤ D)
    (K C h : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (hh : Tendsto h atTop atTop) (Z : ℕ → ι → ℂ)
    (s : ℕ → Finset ι) (w L : ℕ → ι → ℝ) (f : ℕ → ι → I → ℝ) (E : ℕ → I → ℝ)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i)
    (law : ∀ᶠ n in atTop, ∀ i ∈ s n, w n i ≠ 0 → omittedEulerLaw U (L n i) (Z n i))
    (laws : ∀ᶠ n in atTop, |C n| ≤ J ∧
      (∀ i ∈ s n, ∀ u : Places (T : Set (Ideal (𝓞 F))) (K n^θ) → ℕ,
        f n i (idealIndex u) = Primes.basis u (fun q => f n i q.val)) ∧
      sharpTTHyp T (K n^θ) (K n) (excludedResidue T κ) B (C n) (s n) (w n) (L n) (f n) (E n) ∧
      quarterBlocks T (K n) D (ε/2) (E n)) :
    let S : Set I := T
    let H := fun n => idealHarmonic S (K n^θ)
    let Y := fun n => sharpValue S (K n^θ) (f n) (L n)
    (∀ᶠ n in atTop, |(∑ i ∈ s n, w n i * Y n i) - B * H n| ≤ W*K n^((-4:ℝ)/15)) →
    Tendsto (fun n => ∑ i ∈ s n, w n i * (if centralThreshold (K n) (h n/2) < |L n i| then 0 else |Y n i / H n|))
      atTop (𝓝 0) →
    Moments.Lower (fun n => ∑ i ∈ s n, w n i * (if centralThreshold (K n) (h n) < ‖Z n i‖ then 1 else 0))
      (B/2*θ/(1+θ)) := by
  intro S H Y first small
  have hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime := by
    rw [hU]
    intro p hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact ⟨u.maximalIdeal.ne_bot,u.maximalIdeal.isPrime⟩
  apply full_event_transfer U hK hh s w L Z hw law
  exact sharp_event_lower T hT hκ hk hd hd' ha count hp he ht hl hD K C
    (fun n => centralThreshold (K n) (h n/2)) hK s w L f E hw laws first small

end QuadraticTwists.Hilbert.Hecke
