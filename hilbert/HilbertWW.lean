import HilbertIdealTrace

/-! §§24–25. The upper triangular WW term after unfolding. The local
character and its conductor data are inputs. Translation invariance
annihilates every nontrivial frequency. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset NumberField
open scoped Classical

theorem orthogonal {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddLeftInvariant] (χ : G → ℂ)
    (hm : ∀ x y, χ (x+y) = χ x * χ y) (hn : ∃ x, χ x ≠ 1) :
    ∫ x, χ x ∂μ = 0 := by
  obtain ⟨x,hx⟩ := hn
  have h := integral_add_left_eq_self (μ := μ) χ x
  simp_rw [hm] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp (show (χ x - 1)*(∫ y, χ y ∂μ) = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hx)

theorem local_ww {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddLeftInvariant] (χ : G → ℂ) (r : ℕ)
    (hm : ∀ x y, χ (x+y) = χ x * χ y)
    (unit : r = 0 → μ.real Set.univ = 1 ∧ ∀ x, χ x = 1)
    (cond : ∀ a : ℕ, 0 < a → r = 2*a → ∃ x, χ x ≠ 1) :
    (if Even r then ∫ x, χ x ∂μ else 0) = if r = 0 then 1 else 0 := by
  by_cases h : r = 0
  · obtain ⟨hu,hχ⟩ := unit h
    simp only [h,Even.zero,if_true,hχ,integral_const,hu,one_smul]
  rw [if_neg h]
  split
  · next he =>
      obtain ⟨a,ha⟩ := he
      exact orthogonal μ χ hm (cond a (by omega) (by omega))
  · rfl

theorem ww_diagonal {F : Type} [Field F] [NumberField F]
    {S : Set (Ideal (𝓞 F))} {X : ℝ} (k : Places S X → ℕ)
    (localTerm : Places S X → ℂ) (B Δ Z c e : ℂ)
    (hn : Δ * Z * c * e^2 ≠ 0)
    (hl : ∀ q, localTerm q = if k q = 0 then 1 else 0) :
    (Δ * Z * B) * (c * e^2) * (∏ q, localTerm q) / (Δ * Z * c * e^2) =
      B * (if idealIndex k = ⊤ then 1 else 0) := by
  have hp : (∏ q, localTerm q) = if k = 0 then 1 else 0 := by
    by_cases h : k = 0
    · simp only [hl,h,Pi.zero_apply,if_true,prod_const_one]
    rw [if_neg h]
    obtain ⟨q,hq⟩ := Function.ne_iff.mp h
    change k q ≠ 0 at hq
    exact prod_eq_zero (mem_univ q) (by rw [hl,if_neg hq])
  simp only [index_unit,hp]
  apply (div_eq_iff hn).mpr
  ring

end QuadraticTwists.Hilbert.Hecke
