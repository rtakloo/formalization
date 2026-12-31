import Manin.UnitarySplitClass
import Manin.UnitaryDecay
import Manin.UnitaryLi

/-! §19. Thorner–Zaman (1.2) for rational base field and the
fixed-field estimate needed for partial summation. -/

namespace Manin
open NumberField Filter Real
open scoped Classical

noncomputable def unitaryCount (P : Set ℕ) (x : ℝ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ P)).card

def UnitaryPrimeEstimate (P : Set ℕ) (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    |unitaryCount P x - δ * (x / log x)| ≤ C * (x / (log x)^2)

noncomputable def unitaryChebRange (E : Type) [Field E] [NumberField E] : ℝ :=
  let n := (Module.finrank ℚ E : ℝ)
  (log |(NumberField.discr E : ℝ)|)^2 / n + n * (log n)^2

/-- Thorner–Zaman (1.1)–(1.2) over ℚ with the usual Frobenius order
law. Absolute constants precede the field and class. A dummy β can
be used with θ identically zero when there is no exceptional zero. -/
def UnitaryChebotarev : Prop :=
  ∃ c B A : ℝ, 0 < c ∧ 0 < B ∧ 0 < A ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    ∃ (σ : ℕ → (E ≃ₐ[ℚ] E)) (β : ℝ), UnitaryFrobOrders E σ ∧ 0 < β ∧ β < 1 ∧
    ∀ g : E ≃ₐ[ℚ] E, ∃ θ : ℝ, θ ∈ ({-1,0,1} : Set ℝ) ∧
    ∀ x : ℝ, 3 ≤ x → B * unitaryChebRange E ≤ log x →
      |unitaryCount (unitaryClassPrimes E σ g) x -
        unitaryClassDensity E g * (unitaryLi x - θ * unitaryLi (x ^ β))| ≤
        unitaryClassDensity E g * A *
          (x * exp (-c * Real.sqrt (log x / (Module.finrank ℚ E : ℝ))))

theorem unitary_split_estimate (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    UnitaryPrimeEstimate (unitarySplit E) (Module.finrank ℚ E : ℝ)⁻¹ := by
  obtain ⟨c, B, A, hc, _, hA, ht⟩ := ht
  obtain ⟨σ, β, hf, hb, hb', ht⟩ := ht E
  obtain ⟨θ, hθ, h⟩ := ht 1
  rw [unitary_identity_primes E hf, unitary_identity_density] at h
  let n := (Module.finrank ℚ E : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have hp := inv_pos.mpr hn
  obtain ⟨C, hC, hC'⟩ := unitary_li_bound
  obtain ⟨D, hD, hD'⟩ := unitary_li_linear
  refine ⟨n⁻¹ * A + n⁻¹ * (C + D), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (B * unitaryChebRange E)),
    unitary_exceptional_decay β hb', unitary_cheb_decay c n hc hn, hC',
    (tendsto_rpow_atTop hb).eventually hD'] with x hx hr he hd hxC hxD
  let Y := x / (log x)^2
  have ht' : |θ| ≤ 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
    rcases hθ with rfl | rfl | rfl <;> simp
  have hE : |θ * unitaryLi (x ^ β)| ≤ D * Y := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans
      (hxD.trans (mul_le_mul_of_nonneg_left he hD.le))
  have hmain := (h x hx hr).trans (mul_le_mul_of_nonneg_left hd (mul_pos hp hA).le)
  change |unitaryCount _ x - n⁻¹ * _| ≤ _ at hmain
  rw [add_mul, mul_assoc n⁻¹ (C + D), add_mul]
  apply le_trans _ (add_le_add hmain
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hxC hE)) hp.le))
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
  convert abs_add_le (unitaryCount (unitarySplit E) x -
    n⁻¹ * (unitaryLi x - θ * unitaryLi (x ^ β)))
    (n⁻¹ * ((unitaryLi x - x / log x) - θ * unitaryLi (x ^ β))) using 1
  congr 1
  ring

theorem unitary_exclude_estimate {P : Set ℕ} {δ : ℝ}
    (h : UnitaryPrimeEstimate P δ) (F : Finset ℕ) :
    UnitaryPrimeEstimate (P \ (F : Set ℕ)) δ := by
  obtain ⟨C, hc, he⟩ := h
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [he, unitary_scale_top.eventually (eventually_ge_atTop (F.card : ℝ))]
    with x hx hf
  have hd : |unitaryCount (P \ (F : Set ℕ)) x - unitaryCount P x| ≤ (F.card : ℝ) := by
    let S := (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ P)
    let T := (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ P \ (F : Set ℕ))
    have ht : T ⊆ S := by
      intro i hi
      obtain ⟨hi,hp,_⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi,hp⟩
    have hu : S ⊆ T ∪ F := by
      intro i hi
      obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
      by_cases hF : i ∈ F
      · exact Finset.mem_union_right _ hF
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hp,hF⟩)
    have h₁ : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card ht
    have h₂ : (S.card : ℝ) ≤ T.card + (F.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hT : unitaryCount (P \ (F : Set ℕ)) x = (T.card : ℝ) := by
      unfold unitaryCount T
      congr 2
      ext
      simp
    rw [hT]
    change |(T.card : ℝ) - S.card| ≤ _
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith
  rw [add_mul, one_mul, add_comm (C * _)]
  exact (abs_sub_le _ (unitaryCount P x) _).trans (add_le_add (hd.trans hf) hx)

end Manin
