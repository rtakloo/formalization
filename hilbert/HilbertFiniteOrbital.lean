import HilbertGlobalUnfold
import HilbertWWFactors

/-! §25. A cover by translates of the integral plane suffices for the
absolute integral. Overlaps and ramified self-dual mass ≤ 1 are allowed. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset Real
open scoped ENNReal
variable {A P : Type*} [MeasurableSpace A] {μ : Measure A}

theorem cover_mass (s : Finset P) (U : P → Set A)
    (hm : ∀ p ∈ s, MeasurableSet (U p)) (hv : ∀ p ∈ s, μ (U p) ≤ 1)
    (f : A → ℂ) (hf : AEStronglyMeasurable f μ) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hs : ∀ x, f x ≠ 0 → ∃ p ∈ s, x ∈ U p) :
    Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ (s.card : ℝ) := by
  classical
  let g := fun p => (U p).indicator (fun _ => (1:ℝ))
  have hi : ∀ p ∈ s, Integrable (g p) μ := fun p hp =>
    ((integrableOn_const (C := (1:ℝ)) (s := U p) (μ := μ)).mpr (Or.inr ((hv p hp).trans_lt ENNReal.one_lt_top))).integrable_indicator (hm p hp)
  have ht := integrable_finset_sum s hi
  have hn (p x) : 0 ≤ g p x := by simp [g,Set.indicator]; split <;> simp
  have he (x) : ‖f x‖ ≤ ∑ p ∈ s, g p x := by
    by_cases hx : f x = 0
    · rw [hx,norm_zero]; exact sum_nonneg fun p _ => hn p x
    obtain ⟨p,hp,hx⟩ := hs x hx
    refine (hb x).trans ?_
    simpa only [g,Set.indicator_of_mem hx] using
      (single_le_sum (f := fun p => g p x) (fun p _ => hn p x) hp)
  refine ⟨ht.mono' hf (Filter.Eventually.of_forall he),?_⟩
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ht (Filter.Eventually.of_forall he)).trans ?_
  rw [integral_finset_sum s hi]
  have h (p) (hp : p ∈ s) : (∫ x, g p x ∂μ) ≤ 1 := by
    unfold g
    rw [integral_indicator (hm p hp),setIntegral_const,smul_eq_mul,mul_one]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hv p hp)).trans_eq ENNReal.toReal_one
  simpa using sum_le_sum h

theorem finite_orbital {R : Type*} [CommRing R] [Fintype R]
    (u c : R) (r j q : ℕ) (hq : 1 < q) (card : Fintype.card R = q^j)
    (ord : R → ℕ) (val : ∀ x, x ∣ c → ord x ≤ min r j)
    (gen : ∀ x, Associated x (u ^ ord x))
    (U : R × R → Set A) (hm : ∀ p, MeasurableSet (U p)) (hv : ∀ p, μ (U p) ≤ 1)
    (f : A → ℂ) (hf : AEStronglyMeasurable f μ) (hb : ∀ x, ‖f x‖ ≤ 1)
    (hs : ∀ x, f x ≠ 0 → ∃ p : R × R, p.1*p.2 = c ∧ x ∈ U p) :
    Integrable f μ ∧ (q:ℝ)^(-(r:ℝ)/2) * (∫ x, ‖f x‖ ∂μ) ≤
      ((r:ℝ)+1)*(q:ℝ)^((j:ℝ)-r/2) := by
  classical
  let s := univ.filter (fun p : R × R => p.1*p.2 = c)
  obtain ⟨hi,ht⟩ := cover_mass (μ := μ) s U (fun p _ => hm p) (fun p _ => hv p)
    f hf hb (by simpa [s] using hs)
  have he : (s.card:ℝ) ≤ ((r:ℝ)+1)*(q:ℝ)^j := by
    exact_mod_cast dvr_pairs u c s r j q card (fun p h => (mem_filter.mp h).2) ord val gen
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine ⟨hi,(mul_le_mul_of_nonneg_left (ht.trans he) (by positivity :
    0 ≤ (q:ℝ)^(-(r:ℝ)/2))).trans_eq ?_⟩
  rw [sub_eq_add_neg,rpow_add hp,rpow_natCast,neg_div]
  ring

end QuadraticTwists.Hilbert.Hecke
