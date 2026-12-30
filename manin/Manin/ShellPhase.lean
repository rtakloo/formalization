import Manin.ShellDigit
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Lemma 6.3. Translation of the final digit multiplies the phase
by a fixed nontrivial scalar on each good normal residue cell. -/

namespace Manin
open MeasureTheory

variable {R k D : Type*} [CommRing R] [Field k] (π : R →+* k)
    {Ψ : AddChar R ℂ} {ψ : AddChar k ℂ} {δ : R} {m : ℕ}

/-- The residue character sees precisely the linear increment. -/
theorem shell_digit_phase (hδ : δ ^ 2 = 0) (hΨ : ∀ y, Ψ (δ * y) = ψ (π y))
    {w w' : Rˣ} (hw : (w' : R) = (w : R) + δ) (m : ℕ) (f₀ : R) :
    Ψ (f₀ * (↑w'⁻¹ : R) ^ m) =
      ψ (-(m : k) * π f₀ * (π (w : R))⁻¹ ^ (m + 1)) * Ψ (f₀ * (↑w⁻¹ : R) ^ m) := by
  have he : w' = shellDigitUnit w hδ := Units.ext hw
  have hs := shellDigit_weighted_inverse_pow w hδ m f₀
  rw [mul_comm _ δ] at hs
  rw [he, sub_eq_iff_eq_add.mp hs, AddChar.map_add_eq_mul, hΨ, map_mul π, map_mul π,
    map_neg π, map_natCast π, map_pow π, map_units_inv π]

variable {C T : Set D} {s : D → D} {F : D → ℂ}
    {w : D → Rˣ} {f₀ : D → R} {a b : k}

/-- The multiplier uses only the two fixed residues. This also treats an
empty cell without choosing a point of that cell. -/
theorem shell_phase_on_cell (hδ : δ ^ 2 = 0) (hΨ : ∀ y, Ψ (δ * y) = ψ (π y))
    (hψ : ∀ u, ψ u = 1 → u = 0) (hm : (m : k) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hw : ∀ x ∈ C, π (w x : R) = b) (hf : ∀ x ∈ C, π (f₀ x) = a)
    (hF : ∀ x ∈ C, F x = Ψ (f₀ x * (↑(w x)⁻¹ : R) ^ m))
    (hs : ∀ x ∈ C, s x ∈ C ∧ (w (s x) : R) = (w x : R) + δ ∧ f₀ (s x) = f₀ x) :
    ∃ c : ℂ, c ≠ 1 ∧ ∀ x ∈ C, F (s x) = c * F x := by
  refine ⟨ψ (-(m : k) * a * b⁻¹ ^ (m + 1)), ?_, ?_⟩
  · exact fun h => mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm) ha)
      (pow_ne_zero _ (inv_ne_zero hb)) (hψ _ h)
  · intro x hx
    obtain ⟨hsx,hshift,hfix⟩ := hs x hx
    rw [hF _ hsx, hF _ hx, hfix, shell_digit_phase π hδ hΨ hshift, hf x hx, hw x hx]

/-- Supply the cell-by-cell transformations used in integral_shell_higher.
The measure and the residue parametrization are geometric inputs. -/
theorem shell_phase_shifts [MeasurableSpace D] {μ : Measure D} {r : D → kˣ} {p : R}
    (hm₁ : 1 < m) (hp : p ^ m = 0)
    (hΨ : ∀ y, Ψ (p ^ (m - 1) * y) = ψ (π y))
    (hψ : ∀ u, ψ u = 1 → u = 0) (hm : (m : k) ≠ 0) (ha : a ≠ 0)
    (hw : ∀ x ∈ T, π (w x : R) = (r x : k)) (hf : ∀ x ∈ T, π (f₀ x) = a)
    (hF : ∀ x ∈ T, F x = Ψ (f₀ x * (↑(w x)⁻¹ : R) ^ m))
    (hs : ∀ b : kˣ, ∃ s : D → D,
      MeasurePreserving s (μ.restrict {x ∈ T | r x = b}) (μ.restrict {x ∈ T | r x = b}) ∧
      ∀ x ∈ T, r x = b → s x ∈ T ∧
        (w (s x) : R) = (w x : R) + p ^ (m - 1) ∧ f₀ (s x) = f₀ x) :
    ∀ b : kˣ, ∃ (s : D → D) (c : ℂ), c ≠ 1 ∧
      MeasurePreserving s (μ.restrict {x ∈ T | r x = b}) (μ.restrict {x ∈ T | r x = b}) ∧
      ∀ x ∈ T, r x = b → F (s x) = c * F x := by
  intro b
  obtain ⟨s, hmp, ht⟩ := hs b
  have hδ := shellDigit_square_zero hm₁ hp
  have hzero : π (p ^ (m - 1)) = 0 := by
    by_contra hx
    apply pow_ne_zero 2 hx
    rw [← map_pow, hδ, map_zero]
  have hstep : ∀ x ∈ {x ∈ T | r x = b}, s x ∈ {x ∈ T | r x = b} ∧
      (w (s x) : R) = (w x : R) + p ^ (m - 1) ∧ f₀ (s x) = f₀ x := by
    intro x hx
    obtain ⟨hsx, hshift, hfix⟩ := ht x hx.1 hx.2
    refine ⟨⟨hsx, Units.ext ?_⟩, hshift, hfix⟩
    rw [← hw _ hsx, hshift, map_add, hzero, add_zero, hw x hx.1, hx.2]
  obtain ⟨c,hc,he⟩ := shell_phase_on_cell π hδ hΨ hψ hm ha b.ne_zero
    (fun x hx => (hw x hx.1).trans (congrArg Units.val hx.2))
    (fun x hx => hf x hx.1) (fun x hx => hF x hx.1) hstep
  exact ⟨s,c,hc,hmp,fun x hx hr => he x ⟨hx,hr⟩⟩

end Manin
