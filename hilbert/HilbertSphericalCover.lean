import HilbertCompactCover
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Real Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar pairSigma pairInv
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

def shellWeight (i : ℕ) : ℝ := q^(-(i:ℝ)/2)
def shellTest (x : Fˣ) (i : ℕ) : pairAt w → ℂ :=
  Set.indicator {z | integralMatrix w (orbitMatrix w x z) i} (fun _ => (shellWeight w i:ℂ))

theorem shell_positive (i : ℕ) : 0 < shellWeight w i := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (zero_lt_one.trans
    (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))

theorem shell_lift (x : Fˣ) (i : ℕ) :
    shellTest w x i = 0 ∨ sphericalLift w x i (shellTest w x i) := by
  by_cases h : shellTest w x i = 0
  · exact Or.inl h
  have ho : Continuous (orbitMatrix w x) := by
    apply continuous_matrix
    intro j k
    fin_cases j <;> fin_cases k <;> simp [orbitMatrix,cell] <;> fun_prop
  refine Or.inr (scalar_lift w x i _ ?_ h ?_ ?_)
  · exact aestronglyMeasurable_const.indicator ((matrix_locus_open w i).preimage ho).measurableSet
  · intro z
    unfold shellTest
    by_cases he : integralMatrix w (orbitMatrix w x z) i
    · rw [Set.indicator_of_mem (show z ∈ {y | integralMatrix w (orbitMatrix w x y) i} from he),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (shell_positive w i)]
      exact le_rfl
    rw [Set.indicator_of_not_mem (show z ∉ {y | integralMatrix w (orbitMatrix w x y) i} from he),norm_zero]
    exact (shell_positive w i).le
  · intro z hz
    by_contra he
    exact hz (Set.indicator_of_not_mem (show z ∉ {y | integralMatrix w (orbitMatrix w x y) i} from he) _)

def coverCost (l : Finset ℕ) (B : ℝ) :=
  ∑ i ∈ l, (B / shellWeight w i) * ((i:ℝ)+1)

theorem spherical_cover (C : Set M₂) (hc : IsCompact C) (hn : ∀ M ∈ C, M.det ≠ 0)
    (B : ℝ) (hb : 0 ≤ B) :
    ∃ l : Finset ℕ, ∀ (x : Fˣ) (a : pairAt w → ℂ),
      (∀ z, ‖a z‖ ≤ B) → (∀ z, a z ≠ 0 → ∃ s : K, s • orbitMatrix w x z ∈ C) →
      ∀ z, ‖a z‖ ≤ ∑ i ∈ l, (B / shellWeight w i) * ‖shellTest w x i z‖ := by
  obtain ⟨l,hl⟩ := compact_cover w C hc hn
  refine ⟨l,?_⟩
  intro x a ha hs z
  have hp (i : ℕ) (_ : i ∈ l) : 0 ≤ B / shellWeight w i * ‖shellTest w x i z‖ :=
    mul_nonneg (div_nonneg hb (shell_positive w i).le) (norm_nonneg _)
  by_cases h : a z = 0
  · rw [h,norm_zero]; exact sum_nonneg hp
  obtain ⟨i,hi,he⟩ := hl _ (hs z h)
  refine le_trans ?_ (single_le_sum hp hi)
  rw [shellTest,Set.indicator_of_mem (show z ∈ {y | integralMatrix w (orbitMatrix w x y) i} from he),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (shell_positive w i),div_mul_cancel₀ _ (shell_positive w i).ne']
  exact ha z

end QuadraticTwists.Hilbert.Hecke
