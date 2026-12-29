import HilbertAdjointCoefficientLimit
import HilbertAdjointSquareSieve

/-! §29, lines 6960–6974. Uniform mean comparison over the good
part of a packet. The two truncation errors may depend on R.
The family and the good subset may vary after choosing R and K. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology
open scoped Classical Real
variable {F : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
variable (S : Set (Ideal (𝓞 F)))

def adjointMeanBound (M C R K e f : ℝ) :=
  M * (|e| + |f|) + √(M * (|C| * ∑ m ∈ awayIdeals S (K^(1/8:ℝ)),
    ‖adjointSmoothCoeff K m - adjointPrimeCoeff R m‖^2))

theorem adjoint_good_bound (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {K : ℝ} (hk : 0 ≤ K) (M C R e f : ℝ)
    {ι : Type} (Ω G : Finset ι) (sub : G ⊆ Ω) (d : ι → ℝ)
    (hd : ∀ i ∈ Ω, 0 ≤ d i) (mass : ∑ i ∈ Ω, d i ≤ M)
    (a : ι → I → ℂ)
    (sieve : ∀ U : Finset I, U ⊆ awayIdeals S (K^(1/4:ℝ)) →
      ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * a i m‖^2 ≤
        C * ∑ m ∈ U, ‖y m‖^2)
    (W P : ι → ℂ)
    (hw : ∀ i ∈ G, ‖W i - ∑ m ∈ awayIdeals S (K^(1/8:ℝ)),
      adjointSmoothCoeff K m * a i (m^2)‖ ≤ e)
    (hp : ∀ i ∈ G, ‖P i - ∑ m ∈ awayIdeals S (K^(1/8:ℝ)),
      adjointPrimeCoeff R m * a i (m^2)‖ ≤ f) :
    ∑ i ∈ G, d i * ‖W i - P i‖ ≤ adjointMeanBound S M C R K e f := by
  have hsG : 0 ≤ ∑ i ∈ G, d i := sum_nonneg fun i hi => hd i (sub hi)
  have hmG : ∑ i ∈ G, d i ≤ M :=
    (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => hd i hi)).trans mass
  refine (adjoint_square_difference sieve hs hk (Subset.refl _) (adjointSmoothCoeff K)
    (adjointPrimeCoeff R) sub hd W P e f hw hp).trans ?_
  unfold adjointMeanBound
  refine add_le_add ?_ (Real.sqrt_le_sqrt ?_)
  · exact (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self e) (le_abs_self f)) hsG).trans
      (mul_le_mul_of_nonneg_right hmG (by positivity))
  · exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (sum_nonneg hd)).trans
      (mul_le_mul_of_nonneg_right mass (by positivity))

variable {β : Type*} {L : Filter β} (K : β → ℝ) (hK : Tendsto K L atTop)
    (M C D : ℝ) (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ D * Y)
include hK count

theorem adjoint_good_fixed_limit (R : ℝ) (e f : β → ℝ)
    (he : Tendsto e L (𝓝 0)) (hf : Tendsto f L (𝓝 0)) :
    Tendsto (fun n => adjointMeanBound S M C R (K n) (e n) (f n)) L
      (𝓝 (√(M * (|C| * ∑' a, adjointLargePrime S R a)))) := by
  have H := (((adjoint_coeff_limit S D count R).comp hK).const_mul |C|).const_mul M
  simpa only [adjointMeanBound, Function.comp_apply, abs_zero, add_zero, mul_zero, zero_add]
    using (((he.abs.add hf.abs).const_mul M).add H.sqrt)

theorem adjoint_good_mean (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (e f : ℝ → β → ℝ)
    (he : ∀ᶠ R in atTop, Tendsto (e R) L (𝓝 0))
    (hf : ∀ᶠ R in atTop, Tendsto (f R) L (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ n in L,
    ∀ (ι : Type) (Ω G : Finset ι), G ⊆ Ω → ∀ d : ι → ℝ,
    (∀ i ∈ Ω, 0 ≤ d i) → (∑ i ∈ Ω, d i) ≤ M → ∀ a : ι → I → ℂ,
    (∀ U : Finset I, U ⊆ awayIdeals S ((K n)^(1/4:ℝ)) →
      ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * a i m‖^2 ≤
        C * ∑ m ∈ U, ‖y m‖^2) →
    ∀ W P : ι → ℂ,
    (∀ i ∈ G, ‖W i - ∑ m ∈ awayIdeals S ((K n)^(1/8:ℝ)),
      adjointSmoothCoeff (K n) m * a i (m^2)‖ ≤ e R n) →
    (∀ i ∈ G, ‖P i - ∑ m ∈ awayIdeals S ((K n)^(1/8:ℝ)),
      adjointPrimeCoeff R m * a i (m^2)‖ ≤ f R n) →
    ∑ i ∈ G, d i * ‖W i - P i‖ < ε := by
  have ht := (((adjoint_large_prime_limit S D count).const_mul |C|).const_mul M).sqrt
  rw [mul_zero,mul_zero,Real.sqrt_zero] at ht
  filter_upwards [he,hf,ht.eventually_lt_const hε] with R her hfr hr
  have hb := adjoint_good_fixed_limit S K hK M C D count R (e R) (f R) her hfr
  filter_upwards [hK.eventually (eventually_ge_atTop 0), hb.eventually_lt_const hr] with n hn hu
  intro ι Ω G sub d hd mass a sieve W P hw hp
  exact lt_of_le_of_lt (adjoint_good_bound S hs hn M C R (e R n) (f R n)
    Ω G sub d hd mass a sieve W P hw hp) hu

end QuadraticTwists.Hilbert.Hecke
