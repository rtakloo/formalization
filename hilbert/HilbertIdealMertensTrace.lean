import HilbertIdealChebyshev
import HilbertIdealLogEstimate
import HilbertIdealPrimeWeights
import HilbertHarmonicTraceQuarter

/-! §§28–29. Obtain the first Mertens bound and the sieve supply from
one ideal counting error. The prime interval is (X/C,X], with C fixed
before the weight tends to infinity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology QuadraticTwists.Moments Real
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem ideal_mertens_of_count {κ A δ : ℝ} (hκ : 0 < κ) (hd : 0 < δ)
    (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ*Y| ≤ A*Y^(1-δ)) :
    ∃ M : ℝ, ∀ X : ℝ, 2 ≤ X → |idealPrimePrefix (F:=F) ∅ X - log X| ≤ M := by
  obtain ⟨D,hD,h⟩ := ideal_chebyshev F
  refine ⟨(mangoldtLinearCost κ A D δ + (κ+A+A/δ))/κ,fun X hx => ?_⟩
  exact prime_prefix_of_log_sum hκ ha hD.le hd hd' count
    (fun Y hy => h Y (one_le_two.trans hy)) (one_le_two.trans hx)
    (ideal_log_estimate hκ ha hd count (one_le_two.trans hx))

def sieveIdealSet (S : Set I) (X : ℝ) := (awayIdeals S X).filter (fun p => p.IsPrime)

theorem sieve_prefix_sum {S : Set I} (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) (X : ℝ) :
    idealPrimePrefix S X =
      ∑ p ∈ sieveIdealSet S X, log (Ideal.absNorm p:ℝ) / (Ideal.absNorm p:ℝ) := by
  refine sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_
  · intro p _
    refine mem_filter.mpr ⟨(awayIdeals_mem _).mpr
      ⟨p.property.1,p.property.2.2.2,?_⟩,p.property.2.1⟩
    intro q hq hd
    have he := (p.property.2.1.isMaximal p.property.1).eq_of_le
      (hs q hq).2.ne_top (Ideal.dvd_iff_le.mp hd)
    exact p.property.2.2.1 (he.symm ▸ hq)
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro p hp
    obtain ⟨ha,hp⟩ := mem_filter.mp hp
    obtain ⟨hn,hu,hc⟩ := (awayIdeals_mem _).mp ha
    exact ⟨⟨p,hn,hp,fun h => hc p h dvd_rfl,hu⟩,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

theorem sieve_interval_card {S : Set I} (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {M C X : ℝ} (pref : ∀ Y : ℝ, 1 ≤ Y → |idealPrimePrefix S Y - log Y| ≤ M)
    (hc : 1 ≤ C) (gap : 2*M+1 ≤ log C) (hx : C ≤ X) :
    X/C ≤ ((sieveIdealSet S X \ sieveIdealSet S (X/C)).card:ℝ) * log X := by
  let Y := X/C
  have cp := zero_lt_one.trans_le hc
  have hy : 1 ≤ Y := (one_le_div cp).mpr hx
  have hY := zero_lt_one.trans_le hy
  have hX := hc.trans hx
  have hu : Y ≤ X := div_le_self (zero_le_one.trans hX) hc
  have lo : 1 ≤ idealPrimePrefix S X - idealPrimePrefix S Y := by
    have h := (abs_le.mp (pref Y hy)).2
    unfold Y at h ⊢
    rw [log_div (by linarith : X ≠ 0) cp.ne'] at h
    linarith only [h,(abs_le.mp (pref X hX)).1,gap]
  have sub : sieveIdealSet S Y ⊆ sieveIdealSet S X := by
    intro p hp
    obtain ⟨ha,hp⟩ := mem_filter.mp hp
    obtain ⟨hn,hb,hc⟩ := (awayIdeals_mem _).mp ha
    exact mem_filter.mpr ⟨(awayIdeals_mem _).mpr ⟨hn,hb.trans hu,hc⟩,hp⟩
  rw [sieve_prefix_sum hs,sieve_prefix_sum hs,← sum_sdiff_eq_sub sub] at lo
  have bound : (∑ p ∈ sieveIdealSet S X \ sieveIdealSet S Y,
      log (Ideal.absNorm p:ℝ)/(Ideal.absNorm p:ℝ)) ≤
      ∑ _p ∈ sieveIdealSet S X \ sieveIdealSet S Y, log X/Y := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpx,hpy⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hp⟩ := mem_filter.mp hpx
    obtain ⟨hn,hb,hs'⟩ := (awayIdeals_mem _).mp ha
    have hq : Y < (Ideal.absNorm p:ℝ) := lt_of_not_ge fun h =>
      hpy (mem_filter.mpr ⟨(awayIdeals_mem _).mpr ⟨hn,h,hs'⟩,hp⟩)
    exact (div_le_div_of_nonneg_right (log_le_log (hY.trans hq) hb) (hY.trans hq).le).trans
      (div_le_div_of_nonneg_left (log_nonneg hX) hY hq.le)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at bound
  exact (one_le_div hY).mp (lo.trans bound)

theorem adjoint_sieve_primes_of_prefix (E : Finset (FinitePlace F)) {N : ℝ}
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ N) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ K : ℝ in atTop,
      q * K^(1/8:ℝ) ≤ (adjointSievePrimes E K).card * log K := by
  have hs : (mixedPrimeSet E).Finite := by rw [← removed_prime_set]; exact finite_toSet _
  let M := max N (log 2) + hs.toFinset.card
  have hm : 0 ≤ M := add_nonneg ((log_nonneg one_le_two).trans (le_max_right _ _)) (by positivity)
  let C := exp (2*M+2)
  have hc : 1 ≤ C := one_le_exp_iff.mpr (by positivity)
  have gap : 2*M+1 ≤ log C := by unfold C; rw [log_exp]; linarith
  refine ⟨C⁻¹,inv_pos.mpr (zero_lt_one.trans_le hc),?_⟩
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).eventually
    (eventually_ge_atTop C),eventually_ge_atTop (1:ℝ)] with K hx hk
  have h := sieve_interval_card (adjoint_base_primes E) (prime_prefix_uniform hs hp) hc gap hx
  rw [mul_comm,← div_eq_mul_inv]
  exact h.trans (mul_le_mul (Nat.cast_le.mpr (card_le_card sdiff_subset))
    (log_le_log (zero_lt_one.trans_le (hc.trans hx))
      (rpow_le_self_of_one_le hk (by norm_num))) (log_nonneg (hc.trans hx)) (by positivity))

theorem harmonic_count_ordinary_quarter (E : Finset P) (c H J C A₀ M B₀ G : ℝ) (d₀ : ℕ)
    (hA : 0 ≤ A₀) (hm : 0 ≤ M) (hB : 0 ≤ B₀) (hG : 0 < G)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    {κ A δ : ℝ} (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (K h : ℕ → ℝ) (hK : Tendsto K atTop atTop) (hh : Tendsto h atTop atTop)
    (k : ℕ → InfinitePlace F → ℕ) (Ω ρ : ℕ → Finset ι)
    (b : ℕ → ι → Finset P → ℝ) (D : ℕ → ℝ)
    (μ : P → ℝ) (pos : ∀ v ∈ E, 0 < μ v) (spherical : ∀ v ∉ E, μ v = 1)
    (Z W : ℕ → ι → ℂ) (tw : ℕ → ι → ι)
    (htw : ∀ n, Function.Involutive (tw n))
    (packet : ∀ n i, i ∈ ρ n ↔ tw n i ∈ Ω n)
    (central : ∀ n, ∀ i ∈ ρ n, Z n (tw n i) = W n i)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointAnalyticRow E c C H J A₀ M B₀ G R (K n) d₀ (k n) (Ω n) (b n) (D n))
    (tests : ∀ᶠ R in atTop, harmonicTraceData (adjointCutoff E R) κ K Ω
      (fun n i => adjointMass (b n i) (D n) (adjointCutoff E R)) μ Z) :
    let m := fun R n i => adjointMass (b n i) (D n) (adjointCutoff E R)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    let bΩ := ∏ v ∈ E, μ v
    let T := harmonicFullEvent K h Ω Z
    let U := harmonicFullEvent K h ρ W
    0 < bΩ ∧
    (∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 bΩ) ∧
      Lower (fun n => ∑ i ∈ T n, m R n i) (bΩ/4)) ∧
    Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 bΩ) ∧
    Lower (fun n => r n * (T n).card) (bΩ/4) ∧
    1/4 ≤ liminf (fun n => ((T n).card : ℝ) / (Ω n).card) atTop ∧
    Tendsto (fun n => r n * (ρ n).card) atTop (𝓝 bΩ) ∧
    Lower (fun n => r n * (U n).card) (bΩ/4) ∧
    1/4 ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop := by
  obtain ⟨N,hp⟩ := ideal_mertens_of_count hκ hd hd' ha count
  obtain ⟨q,hq,primes⟩ := adjoint_sieve_primes_of_prefix E hp
  exact harmonic_trace_ordinary_quarter E c H J C q A₀ M B₀ G d₀ hA hm hB hG hc hC hq
    primes hκ hd hd' ha count hp K h hK hh k Ω ρ b D μ pos spherical Z W tw htw packet central rows tests

end QuadraticTwists.Hilbert.Hecke
