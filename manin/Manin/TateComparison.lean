import Manin.HeckeTauberian
import Manin.TateLine
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! §8, Lemma 8.1. Divide out the local factors of the two global
integrals and intersect their domains with that of the regular part
of the deleted zeta series. The continuation of the global integrals
and their comparison with the ideal series remain explicit inputs. -/

namespace Manin

open Set
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {G : Type*} {N : G → ℝ} {η : G → ℂ} {χ : PrimeToIdeal q → ℂ}

/-- Data for one character. The local factor F includes the normalization
constants needed to match the ideal series away from q. -/
def TateComparison (N : G → ℝ) (η : G → ℂ) (χ : PrimeToIdeal q → ℂ) : Prop :=
  ∃ (V : Set ℂ) (J F : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
    (∀ s ∈ V, (fun x => η x * (N x : ℂ) ^ s) ≠ (fun _ => 1) →
      (fun x => η x * (N x : ℂ) ^ s) ≠ (fun x => (N x : ℂ)) →
      DifferentiableAt ℂ J s) ∧
    DifferentiableOn ℂ F V ∧ (∀ s ∈ V, F s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → ∃ L : ℂ,
      HasSum (fun i => χ i * (idealNorm i : ℂ) ^ (-s)) L ∧ J s = F s * L

/-- On a line avoiding the exceptional characters, the quotient J/F is
holomorphic and agrees with the raw ideal series in its convergence region. -/
theorem idealSeries_of_tateComparison (h : TateComparison N η χ)
    (hne : ∀ s : ℂ, (fun x => η x * (N x : ℂ) ^ s) ≠ (fun _ => 1) ∧
      (fun x => η x * (N x : ℂ) ^ s) ≠ (fun x => (N x : ℂ))) :
    ∃ (V : Set ℂ) (L : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
      DifferentiableOn ℂ L V ∧ ∀ s : ℂ, 1 < s.re →
        HasSum (fun i => χ i * (idealNorm i : ℂ) ^ (-s)) (L s) := by
  obtain ⟨V, J, F, ho, hv, hJ, hF, hn, he⟩ := h
  have hj : DifferentiableOn ℂ J V :=
    fun s hs => (hJ s hs (hne s).1 (hne s).2).differentiableWithinAt
  refine ⟨V, fun s => J s / F s, ho, hv, hj.div hF hn, ?_⟩
  intro s hs
  obtain ⟨L, hL, hprod⟩ := he s hs
  dsimp only
  rw [hprod, mul_div_cancel_left₀ _ (hn s (hv hs.le))]
  exact hL

variable {d : ℕ} {arch : ℝ → G} {Z : ℂ → ℂ} {A : ℝ}

/-- The two characters need not have identical continuation domains.
Both ideal series are evaluated at s, including the conjugate twist. -/
theorem idealContinuations_of_tate_on (hd : 0 < d) (harch : ∀ t, η (arch t) = 1)
    (hdiag : ∀ t, N (arch t) = Real.exp (d * t)) (hη : ∃ x, η x ≠ 1)
    (hN : ∀ x, N x ≠ 0) {U : Set ℂ} (ho : IsOpen U) (hu : {s : ℂ | 1 ≤ s.re} ⊆ U)
    (hZ : DifferentiableOn ℂ Z U)
    (hZsum : ∀ s : ℂ, 1 < s.re →
      HasSum (fun i : PrimeToIdeal q => (idealNorm i : ℂ) ^ (-s)) (Z s + (A : ℂ) / (s - 1)))
    (hχ : TateComparison N η χ)
    (hχ' : TateComparison N (fun x => star (η x)) (fun i => star (χ i))) :
    IdealContinuations χ A := by
  obtain ⟨V, L, hV, hv, hL, hsum⟩ := idealSeries_of_tateComparison hχ
    (tateLine_avoids_poles hd harch hdiag hη hN)
  obtain ⟨V', L', hV', hv', hL', hsum'⟩ := idealSeries_of_tateComparison hχ'
    (tateLine_star_avoids_poles hd harch hdiag hη hN)
  refine ⟨U ∩ V ∩ V', Z, L, L', (ho.inter hV).inter hV',
    fun _ hs => ⟨⟨hu hs, hv hs⟩, hv' hs⟩, hZ.mono (fun _ hs => hs.1.1),
    hL.mono (fun _ hs => hs.1.2), hL'.mono inter_subset_right, ?_⟩
  exact fun s hs => ⟨hZsum s hs, hsum s hs, hsum' s hs⟩

theorem idealContinuations_of_tate (hd : 0 < d) (harch : ∀ t, η (arch t) = 1)
    (hdiag : ∀ t, N (arch t) = Real.exp (d * t)) (hη : ∃ x, η x ≠ 1)
    (hN : ∀ x, N x ≠ 0) {σ : ℝ} (hσ : σ < 1)
    (hZ : DifferentiableOn ℂ Z {s : ℂ | σ < s.re})
    (hZsum : ∀ s : ℂ, 1 < s.re →
      HasSum (fun i : PrimeToIdeal q => (idealNorm i : ℂ) ^ (-s)) (Z s + (A : ℂ) / (s - 1)))
    (hχ : TateComparison N η χ)
    (hχ' : TateComparison N (fun x => star (η x)) (fun i => star (χ i))) :
    IdealContinuations χ A :=
  idealContinuations_of_tate_on hd harch hdiag hη hN
    (isOpen_lt continuous_const Complex.continuous_re) (fun _ hs => hσ.trans_le hs)
    hZ hZsum hχ hχ'

end Manin
