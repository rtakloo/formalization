import Manin.UnitaryNorm
import Manin.HeckeApplication

/-! Lemma 8.1. State the global integral and deleted zeta inputs on
the actual idèles. Recover convergence and the two ideal comparisons. -/

namespace Manin

open NumberField Set
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- The hypotheses on one idèle class character, pulled back to idèles. -/
def UnitaryCharacter (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) : Prop :=
  Continuous χ ∧ (∀ x, ‖χ x‖ = 1) ∧ (∀ a : Kˣ, χ (narrowDiagonal K a) = 1) ∧
    (∀ t, χ (unitaryArch K t) = 1) ∧ NarrowUnramified q χ ∧ χ ≠ 1

theorem unitary_conj_character {χ : NarrowIdele K →* ℂ} (h : UnitaryCharacter q χ) :
    UnitaryCharacter q (unitaryConj χ) := by
  obtain ⟨hc, hn, hd, ha, hu, hne⟩ := h
  have he (x : NarrowIdele K) : unitaryConj χ x = star (χ x) := rfl
  refine ⟨hc.star, fun x => ?_, fun a => ?_, fun t => ?_, ?_, ?_⟩
  · rw [he, Complex.star_def, Complex.norm_conj, hn]
  · rw [he, hd, star_one]
  · rw [he, ha, star_one]
  · intro v hv x hx hval hw
    rw [he, hu v hv x hx hval hw, star_one]
  · intro hh
    apply hne
    ext x
    have hx : star (χ x) = 1 := DFunLike.congr_fun hh x
    simpa only [star_star, star_one, MonoidHom.one_apply] using congrArg star hx

/-- Untwisted analytic input. The pole coefficient is the ordinary full
residue with the factors at the distinct prime divisors of q removed. -/
def UnitaryDeletedZeta (q : (Ideal (𝓞 K))⁰) : Prop :=
  let A := rayResidue q (fullZetaResidue K)
  0 < A ∧ ∃ (U : Set ℂ) (Z : ℂ → ℂ), IsOpen U ∧ {s : ℂ | 1 ≤ s.re} ⊆ U ∧
    DifferentiableOn ℂ Z U ∧ ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : PrimeToIdeal q => (idealNorm I : ℂ) ^ (-s)) (Z s + (A : ℂ) / (s - 1))

/-- Tate 4.4.1 and the local comparison of §§2.5 and 4.5, specialized
to one character. J is the global integral, F the nonvanishing comparison
factor for exactly these deletions, including local measure constants. -/
def UnitaryTate (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) : Prop :=
  ∃ (V : Set ℂ) (J F : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
    (∀ s ∈ V, (fun x => χ x * (unitaryNorm x : ℂ) ^ s) ≠ (fun _ => 1) →
      (fun x => χ x * (unitaryNorm x : ℂ) ^ s) ≠ (fun x => (unitaryNorm x : ℂ)) →
      DifferentiableAt ℂ J s) ∧
    DifferentiableOn ℂ F V ∧ (∀ s ∈ V, F s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → J s = F s * ∑' I : PrimeToIdeal q,
      χ (unitaryIdealIdele I) * (unitaryNorm (unitaryIdealIdele I) : ℂ) ^ s

theorem unitary_tate_term (χ : NarrowIdele K →* ℂ) (I : PrimeToIdeal q) (s : ℂ) :
    χ (unitaryIdealIdele I) * (unitaryNorm (unitaryIdealIdele I) : ℂ) ^ s =
      narrowIdealWeight χ I * (idealNorm I : ℂ) ^ (-s) := by
  rw [unitary_weight, unitaryNorm_ideal, Complex.ofReal_inv, Complex.cpow_neg,
    Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (zero_le_one.trans (one_le_idealNorm I))]
      exact Real.pi_pos.ne)]

theorem unitary_tate_comparison {χ : NarrowIdele K →* ℂ} (h : UnitaryCharacter q χ)
    (hz : UnitaryDeletedZeta q) (ht : UnitaryTate q χ) :
    TateComparison unitaryNorm χ (narrowIdealWeight (q := q) χ) := by
  obtain ⟨_, _, _, _, _, _, hsum⟩ := hz
  obtain ⟨V, J, F, ho, hv, hj, hf, hn, he⟩ := ht
  refine ⟨V, J, F, ho, hv, hj, hf, hn, fun s hs => ?_⟩
  have hL : Summable (fun I : PrimeToIdeal q =>
      narrowIdealWeight χ I * (idealNorm I : ℂ) ^ (-s)) := by
    apply Summable.of_norm
    simpa only [norm_mul, unitary_weight_norm h.2.1, one_mul] using (hsum s hs).summable.norm
  exact ⟨_, hL.hasSum, by simpa only [unitary_tate_term] using he s hs⟩

end Manin
