import HilbertEulerSupport

/-! §25. An integral lift of an upper matrix bounds both the inverse
ratio and the unipotent coordinate. The top-left entry is essential
for the second bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

def upperAt (w : P) (b : Fˣ) (y : fieldAt w) : Matrix (Fin 2) (Fin 2) (fieldAt w) :=
  !![FinitePlace.embedding w.maximalIdeal (b:F),-y;0,1]

theorem upper_finite_matrix (w : P) (b : Fˣ) (z : U) :
    matrixFinite w (adelicUpper b z) = upperAt w b (z.2 w.maximalIdeal) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem upper_lift_bounds (w : P) (b : Fˣ) (y : fieldAt w) (i : ℕ)
    (h : integralMatrix w (upperAt w b y) i) :
    (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(i:ℝ)) ≤ w (b:F) ∧
      ‖y‖ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^i := by
  obtain ⟨s,hs,hm⟩ := h
  have hs1 : ‖s‖ ≤ 1 := by simpa [upperAt] using hm 1 1
  have hsy : ‖s‖ * ‖y‖ ≤ 1 := by simpa [upperAt,norm_mul] using hm 0 1
  have hsb : ‖s‖ * w (b:F) ≤ 1 := by
    simpa [upperAt,norm_mul,FinitePlace.norm_embedding_eq] using hm 0 0
  simp only [upperAt,Matrix.det_fin_two,Matrix.cons_val',Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.empty_val',mul_one,mul_zero,sub_zero,FinitePlace.norm_embedding_eq] at hs
  have hd : ‖s‖^2 * w (b:F) = (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(i:ℝ)) :=
    by simpa [FinitePlace.norm_embedding_eq] using hs
  constructor
  · rw [← hd]
    exact mul_le_of_le_one_left (w.val.nonneg _) (pow_le_one₀ (norm_nonneg s) hs1)
  have hl : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hs' : (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(i:ℝ)) ≤ ‖s‖ := by
    rw [← hd,pow_two,mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) hsb
  rw [Real.rpow_neg hl.le,Real.rpow_natCast] at hs'
  have ht := (mul_le_mul_of_nonneg_right hs' (norm_nonneg y)).trans hsy
  rwa [inv_mul_le_iff₀ (pow_pos hl _),mul_one] at ht

def upperFixed (t : LocalTests F) (w : P) :=
  (projective_fixed w (t.test w) (t.cont w) (t.compact w)).choose

def upperIndices (t : LocalTests F) (w : P) :=
  (compact_cover w (upperFixed t w).C (upperFixed t w).compact (upperFixed t w).invertible).choose

def upperIdeal (t : LocalTests F) (E : Finset P) :=
  ∏ w ∈ E, ∏ i ∈ upperIndices t w, w.maximalIdeal.asIdeal ^ i

theorem upper_ideal_ne (t : LocalTests F) (E : Finset P) : upperIdeal t E ≠ 0 :=
  prod_ne_zero_iff.mpr fun w _ => prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ w.maximalIdeal.ne_bot

theorem upper_local_support (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (w : P) (b : Fˣ) (y : fieldAt w)
    (hn : finiteTest r E t w (upperAt w b y) ≠ 0) :
    ∃ i : ℕ, upperIdeal t E * idealIndex r ≤ w.maximalIdeal.asIdeal ^ i ∧
      (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(i:ℝ)) ≤ w (b:F) ∧
      ‖y‖ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^i := by
  unfold finiteTest at hn
  by_cases he : w ∈ E
  · rw [if_pos he] at hn
    split at hn
    · rename_i h
      let M : InvertibleAt w := ⟨upperAt w b y,h⟩
      have ht := (projective_fixed w (t.test w) (t.cont w) (t.compact w)).choose_spec M
      obtain ⟨i,hi,hf⟩ := (compact_cover w (upperFixed t w).C (upperFixed t w).compact
        (upperFixed t w).invertible).choose_spec M.val (ht.2 hn)
      refine ⟨i,Ideal.mul_le_right.trans (Ideal.dvd_iff_le.mp ?_),upper_lift_bounds w b y i hf⟩
      exact dvd_trans (dvd_prod_of_mem (fun j => w.maximalIdeal.asIdeal ^ j) hi)
        (dvd_prod_of_mem (fun v : P => ∏ j ∈ upperIndices t v, v.maximalIdeal.asIdeal ^ j) he)
    exact (hn rfl).elim
  rw [if_neg he] at hn
  by_cases hh : ∃ q : Places S K, goodPlace q = w
  · rw [dif_pos hh,sphericalMatrix] at hn
    split at hn
    · rename_i hf
      refine ⟨r hh.choose,Ideal.mul_le_left.trans (Ideal.dvd_iff_le.mp ?_),upper_lift_bounds w b y _ hf⟩
      have hw := congrArg FinitePlace.maximalIdeal hh.choose_spec
      rw [goodPlace,FinitePlace.maximalIdeal_mk] at hw
      rw [← hw]
      exact dvd_prod_of_mem (fun q : Places S K => q.val ^ r q) (mem_univ hh.choose)
    exact (hn rfl).elim
  rw [dif_neg hh,sphericalMatrix] at hn
  split at hn
  · rename_i hf; exact ⟨0,by simp,upper_lift_bounds w b y _ hf⟩
  exact (hn rfl).elim

end QuadraticTwists.Hilbert.Hecke
