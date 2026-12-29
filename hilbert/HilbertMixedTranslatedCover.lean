import HilbertMixedOriginal
import HilbertProjectiveMatrix
import HilbertCompactCover

/-! §25. Right translation of the exceptional test by the different
preserves a finite spherical majorant. Translate the compact matrix
representatives back before choosing the spherical indices. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem mixed_translated_cover :
    ∃ (B : ℝ) (l : Finset ℕ), 0 ≤ B ∧ ∀ M : M₂,
      ‖mixedOriginal w L (M * rowScale L.Δ 1)‖ ≤ B ∧
      (mixedOriginal w L (M * rowScale L.Δ 1) ≠ 0 → ∃ i ∈ l, integralMatrix w M i) := by
  have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  obtain ⟨hc,hs⟩ := original_regular w L
  obtain ⟨T,hT⟩ := projective_fixed w (originalAt w L) hc hs
  let A := rowScale L.Δ⁻¹ 1
  have ha : A.det ≠ 0 := by simp [A,rowScale,Matrix.det_fin_two,hΔ]
  have he : rowScale L.Δ 1 * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,rowScale,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,hΔ]
  let C := (fun M : M₂ => M * A) '' T.C
  have ht : IsCompact C := T.compact.image (continuous_id.mul continuous_const)
  have hn : ∀ M ∈ C, M.det ≠ 0 := by
    rintro _ ⟨M,hM,rfl⟩
    rw [Matrix.det_mul]
    exact mul_ne_zero (T.invertible M hM) ha
  obtain ⟨l,hl⟩ := compact_cover w C ht hn
  refine ⟨T.B,l,T.pos,?_⟩
  intro M
  unfold mixedOriginal
  split
  · rename_i h
    obtain ⟨hb,hf⟩ := hT ⟨M * rowScale L.Δ 1,h⟩
    refine ⟨hb,fun hm => hl M ?_⟩
    obtain ⟨s,hsm⟩ := hf hm
    refine ⟨s,_,hsm,?_⟩
    change (s • (M * rowScale L.Δ 1)) * A = s • M
    rw [Matrix.smul_mul,mul_assoc,he,mul_one]
  simp [T.pos]

end QuadraticTwists.Hilbert.Hecke
