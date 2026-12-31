import Manin.UnitaryEuler
import Manin.UnitaryNestedWeight
import Manin.UnitaryConjugate

/-! A08. Delete or restore finitely many unramified factors. Keep the
same global integral and track the direction of the comparison factor. -/

namespace Manin

open NumberField Filter Topology
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q Q : (Ideal (𝓞 K))⁰}
    {χ : NarrowIdele K →* ℂ}

noncomputable def unitarySeries (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (s : ℂ) : ℂ :=
  ∑' I : PrimeToIdeal q, narrowIdealWeight χ I * (idealNorm I : ℂ) ^ (-s)

theorem unitary_series_sum (q : (Ideal (𝓞 K))⁰) (hz : UnitaryFullZeta K)
    (hn : ∀ x, ‖χ x‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : PrimeToIdeal q => narrowIdealWeight χ I * (idealNorm I : ℂ) ^ (-s))
      (unitarySeries q χ s) := by
  obtain ⟨_, _, _, _, _, _, hsum⟩ := unitary_deleted_zeta q hz
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_mul, unitary_weight_norm hn, one_mul] using (hsum s hs).summable.norm

theorem unitary_series_delete (h : UnitaryNested q Q) (hu : NarrowUnramified q χ)
    (hz : UnitaryFullZeta K) (hn : ∀ x, ‖χ x‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    unitarySeries Q χ s = unitaryEuler q Q χ s * unitarySeries q χ s := by
  let f := fun I : PrimeToIdeal q => narrowIdealWeight χ I * (idealNorm I : ℂ) ^ (-s)
  have hm : IdealMultiplicative f := by
    have hw := unitary_weight_multiplicative (q := q) χ
    have hp := unitary_norm_term_mul (q := q) s
    constructor
    · intro I hi
      exact (congrArg₂ (· * ·) (hw.1 I hi) (hp.1 I hi)).trans (one_mul _)
    · intro I J L hl
      exact (congrArg₂ (· * ·) (hw.2 I J L hl) (hp.2 I J L hl)).trans (mul_mul_mul_comm _ _ _ _)
  have H := unitaryRestrict_sum h f (unitary_delete f hm
    (unitary_series_sum q hz hn hs) (unitaryExtra q Q))
  apply (unitary_series_sum Q hz hn hs).unique
  refine H.congr_fun fun I => ?_
  simp only [f, unitary_nested_weight h hu, idealNorm, unitaryRestrict_val]

theorem unitary_series_restore (h : UnitaryNested q Q) (hu : NarrowUnramified q χ)
    (hz : UnitaryFullZeta K) (hn : ∀ x, ‖χ x‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    unitarySeries q χ s = unitarySeries Q χ s / unitaryEuler q Q χ s := by
  rw [unitary_series_delete h hu hz hn hs, mul_div_cancel_left₀ _
    (unitaryEuler_ne q Q hn (zero_lt_one.trans hs))]

/-- Keep the functions visible when changing omissions. -/
def UnitaryComparisonOn (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (V : Set ℂ) (J F : ℂ → ℂ) : Prop :=
  IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
    (∀ s ∈ V, (fun x => χ x * (unitaryNorm x : ℂ) ^ s) ≠ (fun _ => 1) →
      (fun x => χ x * (unitaryNorm x : ℂ) ^ s) ≠ (fun x => (unitaryNorm x : ℂ)) →
      DifferentiableAt ℂ J s) ∧
    DifferentiableOn ℂ F V ∧ (∀ s ∈ V, F s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → J s = F s * unitarySeries q χ s

theorem unitary_tate_iff_on : UnitaryTate q χ ↔ ∃ V J F, UnitaryComparisonOn q χ V J F := by
  simp only [UnitaryTate, UnitaryComparisonOn, unitarySeries, unitary_tate_term]

variable {V : Set ℂ} {J F : ℂ → ℂ}

theorem unitary_comparison_delete (h : UnitaryNested q Q) (hu : NarrowUnramified q χ)
    (hz : UnitaryFullZeta K) (hn : ∀ x, ‖χ x‖ = 1) (ht : UnitaryComparisonOn q χ V J F) :
    UnitaryComparisonOn Q χ (V ∩ {s : ℂ | 0 < s.re}) J (fun s => F s / unitaryEuler q Q χ s) ∧
      ∀ s : ℂ, 0 < s.re → F s = unitaryEuler q Q χ s * (F s / unitaryEuler q Q χ s) := by
  obtain ⟨ho, hv, hj, hf, hF, he⟩ := ht
  have hd (s : ℂ) (hs : 0 < s.re) := unitaryEuler_ne q Q hn hs
  refine ⟨⟨ho.inter (isOpen_lt continuous_const Complex.continuous_re),
    fun s hs => ⟨hv hs, show 0 < s.re from zero_lt_one.trans_le hs⟩, fun s hs => hj s hs.1,
    (hf.mono Set.inter_subset_left).div (unitaryEuler_diff q Q χ).differentiableOn
      (fun s hs => hd s hs.2), fun s hs => div_ne_zero (hF s hs.1) (hd s hs.2), ?_⟩,
    fun s hs => (mul_div_cancel₀ _ (hd s hs)).symm⟩
  intro s hs
  dsimp only
  rw [he s hs, unitary_series_delete h hu hz hn hs, ← mul_assoc, div_mul_cancel₀ _ (hd s (zero_lt_one.trans hs))]

theorem unitary_comparison_restore (h : UnitaryNested q Q) (hu : NarrowUnramified q χ)
    (hz : UnitaryFullZeta K) (hn : ∀ x, ‖χ x‖ = 1) (ht : UnitaryComparisonOn Q χ V J F) :
    UnitaryComparisonOn q χ (V ∩ {s : ℂ | 0 < s.re}) J (fun s => unitaryEuler q Q χ s * F s) := by
  obtain ⟨ho, hv, hj, hf, hF, he⟩ := ht
  refine ⟨ho.inter (isOpen_lt continuous_const Complex.continuous_re),
    fun s hs => ⟨hv hs, show 0 < s.re from zero_lt_one.trans_le hs⟩, fun s hs => hj s hs.1,
    (unitaryEuler_diff q Q χ).differentiableOn.mul (hf.mono Set.inter_subset_left),
    fun s hs => mul_ne_zero (unitaryEuler_ne q Q hn hs.2) (hF s hs.1), ?_⟩
  intro s hs
  dsimp only
  rw [he s hs, unitary_series_delete h hu hz hn hs, mul_left_comm, mul_assoc]

theorem unitary_nested_tate_iff (h : UnitaryNested q Q) (hu : NarrowUnramified q χ)
    (hz : UnitaryFullZeta K) (hn : ∀ x, ‖χ x‖ = 1) :
    UnitaryTate q χ ↔ UnitaryTate Q χ := by
  rw [unitary_tate_iff_on, unitary_tate_iff_on]
  constructor
  · rintro ⟨V, J, F, ht⟩
    exact ⟨_, J, _, (unitary_comparison_delete h hu hz hn ht).1⟩
  · rintro ⟨V, J, F, ht⟩
    exact ⟨_, J, _, unitary_comparison_restore h hu hz hn ht⟩

theorem unitary_restored_cancellation (hQ : UnitaryNested q Q)
    (h : UnitaryCharacter q χ) (hz : UnitaryFullZeta K)
    (ht : UnitaryTate Q χ) (hk : SimplePoleTauberian) :
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, star (narrowIdealWeight χ I)) / (X : ℂ))
      atTop (𝓝 0) :=
  unitary_single_cancellation h hz
    ((unitary_nested_tate_iff hQ h.2.2.2.2.1 hz h.2.1).mpr ht) hk

end Manin
