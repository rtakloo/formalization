import HilbertMixedDenominator
import HilbertMixedUnit

/-! §25. Local absolute integrals detect the denominator of the rational orbit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)

def mixedPower (r : Places S K → ℕ) (w : P) : ℕ :=
  if h : ∃ j : Places S K, goodPlace j = w then r h.choose else 0

def mixedGoodAbs (r : Places S K → ℕ) (t : Fˣ) (w : P) : ℝ :=
  ∫ p, ‖mixedRegularGood w (τ w) (FinitePlace.embedding w.maximalIdeal (t:F))
    (mixedPower r w) p‖ ∂(ν w).prod (localHaar w.maximalIdeal)

theorem mixed_power_index (r : Places S K → ℕ) (j : Places S K) :
    mixedPower r (goodPlace j) = r j := by
  have h : ∃ i : Places S K, goodPlace i = goodPlace j := ⟨j,rfl⟩
  rw [mixedPower,dif_pos h,good_inj h.choose_spec]

theorem mixed_good_support (r : Places S K → ℕ) (t : Fˣ) (w : P)
    (h : mixedGoodAbs ν τ r t w ≠ 0) :
    w (t:F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ^ mixedPower r w := by
  by_contra! ht
  rw [← FinitePlace.norm_embedding_eq] at ht
  apply h
  simp [mixedGoodAbs,mixed_regular_vanish w (τ w) _ _ ht]

theorem mixed_ideal_support (E : Finset P) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (L : Ideal (𝓞 F)) (hL : L ≠ ⊥) (I : Ideal (𝓞 F))
    (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I)
    (t : Fˣ)
    (good : ∀ w ∉ E, mixedGoodAbs ν τ (heckeExponents (S:=S) (K:=K) I) t w ≠ 0)
    (fixed : ∀ w ∈ E, ∃ n : ℕ, L ≤ w.maximalIdeal.asIdeal ^ n ∧
      w (t:F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^n) :
    (t:F) ∈ (1:J)/((L * I : Ideal (𝓞 F)):J) := by
  let r := heckeExponents (S:=S) (K:=K) I
  have he : idealIndex r = I := full_index hl hu cop
  rw [← he]
  apply mixed_denominator L hL r t
  · intro j
    have hj : goodPlace j ∉ E := fun h => disjoint_left.mp (good_disjoint E bad K)
      h (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    have h := mixed_good_support ν τ r t _ (good _ hj)
    rw [mixed_power_index,goodPlace,FinitePlace.maximalIdeal_mk] at h
    exact h
  intro v hv
  by_cases h : FinitePlace.mk v ∈ E
  · simpa only [FinitePlace.maximalIdeal_mk] using fixed _ h
  have hn : ¬ ∃ i : Places S K, goodPlace i = FinitePlace.mk v :=
    fun ⟨i,hi⟩ => hv i (FinitePlace.mk_eq_iff.mp hi)
  have hh := mixed_good_support ν τ r t _ (good _ h)
  rw [mixedPower,dif_neg hn,pow_zero] at hh
  exact ⟨0,by simp,by simpa only [pow_zero] using hh⟩

end QuadraticTwists.Hilbert.Hecke
