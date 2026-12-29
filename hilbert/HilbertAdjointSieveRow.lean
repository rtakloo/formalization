import HilbertAdjointQuarterTransfer
import HilbertAdjointIndividual

/-! §29, lines 6810–6834 and 6960–6987. The same short sieve
controls the total mass and every individual weight. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology MeasureTheory QuadraticTwists.Moments
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 1400000

theorem adjoint_sieve_mass (E : Finset P) (K C : ℝ) (hk : 1 ≤ K)
    (Ω : Finset ι) (d : ι → ℝ) (a : ι → P → ℂˣ) :
    let l := fun i => wwEulerCoeff E (fun w => (a i w:ℂ))
    (∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
      ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * l i m‖^2 ≤
        C * ∑ m ∈ U, ‖y m‖^2) →
    ∑ i ∈ Ω, d i ≤ C := by
  intro l sieve
  have ht : (1:I) ∈ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) := by
    refine (awayIdeals_mem _).mpr ⟨one_ne_zero,?_,?_⟩
    · rw [map_one,Nat.cast_one]
      exact Real.one_le_rpow hk (by norm_num)
    intro p u h
    rw [Ideal.one_eq_top,Ideal.dvd_iff_le] at h
    exact (adjoint_base_primes E p u).2.ne_top (top_unique h)
  simpa only [l,sum_singleton,wwEulerCoeff_one,one_mul,norm_one,one_pow,mul_one] using sieve {1} (singleton_subset_iff.mpr ht) (fun _ => 1)

theorem adjoint_sieve_amplify (E : Finset P) (K C q : ℝ) (hk : 1 < K) (hq : 0 < q)
    (Ω : Finset ι) (d : ι → ℝ) (hd : ∀ i ∈ Ω, 0 ≤ d i) (a : ι → P → ℂˣ)
    (ha : ∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1)
    (T : Finset I) (hp : ∀ p ∈ T, p.IsPrime ∧ p ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)))
    (hcount : q * K^(1/8:ℝ) ≤ T.card * log K) :
    let l := fun i => wwEulerCoeff E (fun w => (a i w:ℂ))
    (∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
      ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * l i m‖^2 ≤
        C * ∑ m ∈ U, ‖y m‖^2) →
    ∀ j ∈ Ω, d j ≤ (4*C/(3*q)) * log K / K^(1/8:ℝ) := by
  intro l sieve j hj
  have hk' := zero_lt_one.trans hk
  have hlog := Real.log_pos hk
  have hcard : 0 < T.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at hcount
    exact (not_lt.mpr hcount) (by positivity)
  let U := T ∪ T.image (fun p => p^2)
  have hT : T ⊆ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)) := fun p h => (hp p h).2
  have hU : U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) := by
    refine union_subset ?_ (adjoint_square_support (adjoint_base_primes E) hk'.le hT)
    intro m hm
    obtain ⟨h,v,e⟩ := (awayIdeals_mem _).mp (hT hm)
    exact (awayIdeals_mem _).mpr ⟨h,v.trans (Real.rpow_le_rpow_of_exponent_le hk.le (by norm_num)),e⟩
  have hP (p) (u : p ∈ T) : p ≠ 0 ∧ p.IsPrime :=
    ⟨((awayIdeals_mem _).mp (hT u)).1,(hp p u).1⟩
  let f := fun m => (l j m).re
  have he (p) (u : p ∈ T) : (f p : ℂ) = l j p ∧
      (f (p^2):ℂ) = l j (p^2) ∧ f (p^2) = (f p)^2 - 1 := by
    let w := goodPlace (S:=mixedPrimeSet E) (K:=K^(1/8:ℝ))
      ⟨p,(hP p u).1,(hP p u).2,fun h => ((awayIdeals_mem _).mp (hT u)).2.2 p h dvd_rfl,
        ((awayIdeals_mem _).mp (hT u)).2.1⟩
    have eq : w.maximalIdeal.asIdeal = p :=
      congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk _)
    have hw : w ∉ E := fun h => ((awayIdeals_mem _).mp (hT u)).2.2 p
      ⟨w,h,eq⟩ dvd_rfl
    have h (r : ℕ) : l j (p^r) = (Typical.U r (2 * (a j w : ℂ).re) : ℂ) := by
      rw [← eq]
      exact ww_real_prime_power E (a j) w hw (ha j hj w hw) r
    have h1 := h 1
    have h2 := h 2
    rw [pow_one,Typical.U] at h1
    rw [Typical.U,Typical.U,Typical.U] at h2
    unfold f
    rw [h1,h2,Complex.ofReal_re,Complex.ofReal_re]
    exact ⟨rfl,rfl,by ring⟩
  have hr (m) (hm : m ∈ U) : (f m : ℂ) = l j m := by
    rcases mem_union.mp hm with h|h
    · exact (he m h).1
    obtain ⟨p,u,rfl⟩ := mem_image.mp h
    exact (he p u).2.1
  let x := fun m => (f m : ℂ)
  have H := (single_le_sum (f := fun i => d i * ‖∑ m ∈ U, x m * l i m‖^2)
    (fun i hi => mul_nonneg (hd i hi) (sq_nonneg _)) hj).trans (sieve U hU x)
  have e : (∑ m ∈ U, x m * l j m) = (↑(∑ m ∈ U, (f m)^2) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [← hr m hm,Complex.ofReal_pow,sq]
  rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs] at H
  simp only [x,Complex.norm_real,Real.norm_eq_abs,sq_abs] at H
  rw [show (∑ m ∈ U, (f m)^2) = ∑ p ∈ T, ((f p)^2 + ((f p)^2-1)^2) from
    (adjoint_prime_sum T hP (fun m => (f m)^2)).trans
      (sum_congr rfl fun p u => by rw [(he p u).2.2])] at H
  have bound := amplifier T f hcard (hd j hj) H
  rw [le_div_iff₀ (by positivity)] at bound
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hcount (hd j hj),
    mul_le_mul_of_nonneg_right bound hlog.le]

def adjointSieveRow (E : Finset P) (c H C R K : ℝ) (e : ℝ → ℝ)
    (k : V → ℕ) (Ω : Finset ι) (b : ι → Finset P → ℝ) (Z : ℝ) : Prop :=
    (∀ v, 4 ≤ k v) ∧ (∏ v, (k v:ℝ)) = K ∧ Z ≠ 0 ∧
    ∃ (X : Finset ι) (a : ι → P → ℂˣ) (W : ι → ℝ),
    X ⊆ Ω ∧ (X.card:ℝ) ≤ H * K^(1/16:ℝ) ∧
    (∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1) ∧
    let d := fun i => adjointMass (b i) Z E
    let l := fun i => wwEulerCoeff E (fun w => (a i w:ℂ))
    let r := c / (∏ v, ((k v:ℝ)-1))
    (∀ i ∈ Ω, 0 ≤ d i) ∧ (∀ i ∈ Ω, d i * W i = r) ∧
    (∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
      ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * l i m‖^2 ≤
        C * ∑ m ∈ U, ‖y m‖^2) ∧
    (∀ i ∈ Ω \ X, ‖(W i:ℂ) - ∑ m ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)),
      adjointSmoothCoeff K m * l i (m^2)‖ ≤ e K) ∧
    ∃ (g : ∀ i ∈ Ω, ∀ w ∈ adjointCutoff E R \ E, AdjointGoodData w) (A : ι → P → ℝ),
    (∀ i hi w hw, a i w = (g i hi w hw).α) ∧
    (∀ i ∈ Ω, ∀ w ∈ adjointCutoff E R \ E, let t := (↑(adjointQ w) : ℂ)⁻¹
                                           let z := (a i w:ℂ)
                                           (A i w : ℂ) = ((1-z^2*t)*(1-t)*(1-(z⁻¹)^2*t))⁻¹) ∧
    (∀ i (hi : i ∈ Ω), ∀ T, E ⊆ T → T ⊆ adjointCutoff E R →
      ∀ w (h : w ∈ adjointCutoff E R \ E), w ∉ T →
      ∃ (U : ℝ) (τ : fieldAt w → ℂ) (n : ℕ) (L : TracePlace w τ n) (σ : L.D.Ω),
      (1 = U * b i T * (∫ y, ‖adjointNewvector w (g i hi w h).T (g i hi w h).u y‖^2
        ∂(g i hi w h).ν)) ∧
      (1 = U * b i (insert w T) * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν)))


def adjointSievePrimes (E : Finset P) (K : ℝ) :=
  (awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ))).filter (fun p => p.IsPrime)

theorem adjoint_sieve_row (E : Finset P) (c H C R K q : ℝ) (e : ℝ → ℝ)
    (k : V → ℕ) (Ω : Finset ι) (b : ι → Finset P → ℝ) (Z : ℝ)
    (hk : 1 < K) (hq : 0 < q)
    (hcount : q * K^(1/8:ℝ) ≤ (adjointSievePrimes E K).card * log K)
    (h : adjointSieveRow E c H C R K e k Ω b Z) :
    adjointQuarterRow E c H (4*C/(3*q)) C C R K e k Ω b Z := by
  obtain ⟨hmin,hprod,hZ,X,a,W,hsub,hX,ha,hd,hw,sieve,smooth,loc⟩ := h
  let d := fun i => adjointMass (b i) Z E
  have hi := adjoint_sieve_amplify E K C q hk hq Ω d hd a ha (adjointSievePrimes E K)
    (fun p h => ⟨(mem_filter.mp h).2,(mem_filter.mp h).1⟩) hcount sieve
  exact ⟨hmin,hprod,hZ,X,a,W,hsub,hX,ha,hd,adjoint_sieve_mass E K C hk.le Ω d a sieve,
    hw,(fun i h => hi i (hsub h)),sieve,smooth,loc⟩

theorem adjoint_sieve_quarter (E : Finset P) (c H C B q : ℝ)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hq : 0 < q)
    (primes : ∀ᶠ K : ℝ in atTop, q * K^(1/8:ℝ) ≤ (adjointSievePrimes E K).card * log K)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ B * Y)
    (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (k : ℕ → V → ℕ)
    (Ω T : ℕ → Finset ι) (sub : ∀ n, T n ⊆ Ω n)
    (b : ℕ → ι → Finset P → ℝ) (Z : ℕ → ℝ) {bΩ : ℝ} (hb : 0 < bΩ)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointSieveRow E c H C R (K n) e (k n) (Ω n) (b n) (Z n)) :
    let m := fun R n i => adjointMass (b n i) (Z n) (adjointCutoff E R)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    (∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 bΩ)) →
    (∀ᶠ R in atTop, Lower (fun n => ∑ i ∈ T n, m R n i) (bΩ/4)) →
    Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 bΩ) ∧
    Lower (fun n => r n * (T n).card) (bΩ/4) ∧
    1/4 ≤ liminf (fun n => ((T n).card : ℝ) / (Ω n).card) atTop := by
  refine adjoint_quarter_transfer E c H (4*C/(3*q)) C C B hc (by positivity)
    count e he K hK k Ω T sub b Z hb ?_
  filter_upwards [rows] with R hR
  filter_upwards [hR,hK.eventually (eventually_gt_atTop 1),hK.eventually primes] with n hn hk hp
  exact adjoint_sieve_row E c H C R (K n) q e (k n) (Ω n) (b n) (Z n) hk hq hp hn

end QuadraticTwists.Hilbert.Hecke
