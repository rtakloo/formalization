import Manin.UnitaryCommon
import Manin.PoleCount
import Manin.GlobalRow

/-! Lemma 8.3. For a fixed finite family choose the exceptional
places once. At every larger set use the ordinary field row in the
trivial case and the actual twisted weights otherwise. -/

namespace Manin
open IsDedekindDomain
open scoped NumberField nonZeroDivisors Classical

variable {E : Type} [Field E] [NumberField E] {q : (Ideal (𝓞 E))⁰}

noncomputable def characterTwist (q : (Ideal (𝓞 E))⁰) (χ : NarrowIdele E →* ℂ) :
    IdealTwist q :=
  if χ = 1 then .trivial else .twisted (narrowIdealWeight χ)

theorem characterTwist_trivial {χ : NarrowIdele E →* ℂ} :
    characterTwist q χ = .trivial ↔ χ = 1 := by
  by_cases h : χ = 1 <;> simp [characterTwist,h]

variable {F : Type} [Field F] [NumberField F] [Algebra F E]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {A : ℝ} {χ : NarrowIdele E →* ℂ}

theorem character_row (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) (hd : ∀ x, χ (narrowDiagonal E x) = 1)
    (ha : ∀ t, χ (unitaryArch E t) = 1) (hu : NarrowUnramified (primeModulus E S) χ)
    (hz : OrdinaryZetaPole E A) (hk : SimplePoleTauberian)
    (hap : χ ≠ 1 → ArchClassification E ∧ UnitaryMellin ∧
      UnitaryContinuation E ∧ UnitaryFactorization E) :
    let t := characterTwist (primeModulus E S) χ
    ValidRow (placeNorm V) (twistRow hcov t) (twistMean A t) := by
  dsimp only [characterTwist]
  split_ifs with he
  · change ValidRow (placeNorm V) (fieldRow E hcov) (rayResidue (primeModulus E S) A : ℂ)
    rw [rayResidue_primeModulus_complex]
    exact pole_ordinary_row hV hcov hz hk
  · obtain ⟨hl,hm,ht,hf⟩ := hap he
    exact global_unitary_row hV hcov ⟨hc,hn,hd,ha,hu,he⟩ hz hl hm ht hf hk

variable {I : Type} [Fintype I] (K : I → Type) [∀ j, Field (K j)]
    [∀ j, NumberField (K j)] [∀ j, Algebra F (K j)]

theorem common_character_rows (η : ∀ j, NarrowIdele (K j) →* ℂ)
    (hc : ∀ j, Continuous (η j)) (hn : ∀ j x, ‖η j x‖ = 1)
    (hd : ∀ j x, η j (narrowDiagonal (K j) x) = 1)
    (ha : ∀ j t, η j (unitaryArch (K j) t) = 1)
    (a : I → ℝ) (hz : ∀ j, OrdinaryZetaPole (K j) (a j)) (hk : SimplePoleTauberian)
    (hap : ∀ j, η j ≠ 1 → ArchClassification (K j) ∧ UnitaryMellin ∧
      UnitaryContinuation (K j) ∧ UnitaryFactorization (K j))
    (S₀ : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ T, S₀ ⊆ T ∧ ∀ S, T ⊆ S → ∀ V : ℕ → HeightOneSpectrum (𝓞 F),
      Function.Injective V → ∀ hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v,
      ∀ j, let t := characterTwist (primeModulus (K j) S) (η j)
           ValidRow (placeNorm V) (twistRow hcov t) (twistMean (a j) t) := by
  obtain ⟨T,hT,hu⟩ := unitary_common_support F K η hc hn S₀
  exact ⟨T,hT,fun S hS V hV hcov j =>
    character_row hV hcov (hc j) (hn j) (hd j) (ha j) (hu S hS j) (hz j) hk (hap j)⟩

end Manin
