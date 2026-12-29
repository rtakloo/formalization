import HilbertUpperCompact

/-! §25. The finite product is bounded independently of the upper ratio. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem spherical_le_one (w : P) (i : ℕ) (M : Matrix (Fin 2) (Fin 2) (fieldAt w)) :
    ‖sphericalMatrix w i M‖ ≤ 1 := by
  unfold sphericalMatrix
  split
  · rw [Complex.norm_real,Real.norm_of_nonneg (shell_positive w i).le]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · exact_mod_cast (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  simp

def finiteBudget (E : Finset P) (t : LocalTests F) : ℝ :=
  ∏ w ∈ E, max 1 (upperFixed t w).B

theorem finite_budget_pos (E : Finset P) (t : LocalTests F) : 0 < finiteBudget E t :=
  prod_pos fun _ _ => lt_of_lt_of_le one_pos (le_max_left _ _)

theorem upper_finite_budget (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (b : Fˣ) (z : U) :
    ‖∏ᶠ w : P, finiteTest r E t w (matrixFinite w (adelicUpper b z))‖ ≤ finiteBudget E t := by
  let T := E ∪ (upper_finite_support r E t b z).toFinset
  let g := fun w => if w ∈ E then max 1 (upperFixed t w).B else 1
  have hT : E ⊆ T := subset_union_left
  have hg : ∏ w ∈ T, g w = finiteBudget E t := by
    rw [← prod_subset hT (fun w _ hw => if_neg hw)]
    exact prod_congr rfl (fun _ hw => if_pos hw)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) (by
    intro w hw; exact mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw)),norm_prod,← hg]
  refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro w _
  unfold finiteTest g
  by_cases hw : w ∈ E
  · rw [if_pos hw,if_pos hw]
    split
    · rename_i hn
      exact ((projective_fixed w (t.test w) (t.cont w) (t.compact w)).choose_spec
        ⟨_,hn⟩).1.trans (le_max_right _ _)
    exact (norm_zero.le.trans zero_le_one).trans (le_max_left _ _)
  rw [if_neg hw,if_neg hw]
  split <;> exact spherical_le_one _ _ _

end QuadraticTwists.Hilbert.Hecke
