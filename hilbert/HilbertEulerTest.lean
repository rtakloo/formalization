import HilbertRawOpen

/-! §24. The finite exceptional function t is taken after the fixed
conjugation. The exponent at an unindexed place is zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "ι" => algebraMap F U
local notation "M₂" => Matrix (Fin 2) (Fin 2) U
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

def matrixFinite (w : P) (M : M₂) : Matrix (Fin 2) (Fin 2) (fieldAt w) :=
  M.map fun a => a.2 w.maximalIdeal

def sphericalMatrix (w : P) (i : ℕ) (M : Matrix (Fin 2) (Fin 2) (fieldAt w)) : ℂ :=
  if integralMatrix w M i then (shellWeight w i : ℂ) else 0

def finiteTest (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (w : P) (M : Matrix (Fin 2) (Fin 2) (fieldAt w)) : ℂ :=
  if w ∈ E then
    if h : M.det ≠ 0 then t.test w (projAt w ⟨M,h⟩) else 0
  else if h : ∃ q : Places S K, goodPlace q = w then sphericalMatrix w (r h.choose) M
  else sphericalMatrix w 0 M

theorem finite_cell (w : P) (x : Fˣ) (z : U × U) :
    matrixFinite w (openMatrix z.1 z.2 (ι (x:F))) = orbitMatrix w x (localPair z w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem finite_test_cell (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (χ : ∀ w : P, pairAt w → ℂ) (x : Fˣ) (w : P) (y : pairAt w) :
    openFinite r E t χ x w y = χ w y * finiteTest r E t w (orbitMatrix w x y) := by
  unfold openFinite finiteTest
  by_cases he : w ∈ E
  · rw [if_pos he,if_pos he,dif_pos (show (orbitMatrix w x y).det ≠ 0 from (openRep w x y).property)]
    rfl
  rw [if_neg he,if_neg he]
  split <;> rfl

theorem finite_test_support (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (x : Fˣ) (z : U × U) :
    (Function.mulSupport fun w => finiteTest r E t w
      (matrixFinite w (openMatrix z.1 z.2 (ι (x:F))))).Finite := by
  let G := univ.image (goodPlace (S:=S) (K:=K))
  refine (((E.finite_toSet.union G.finite_toSet).union
    (FinitePlace.mulSupport_finite x.ne_zero)).union (integral_cofinite z)).subset ?_
  intro w hw
  by_contra h
  obtain ⟨⟨⟨he,hg⟩,hx⟩,hz⟩ := not_or.mp h |>.imp_left (fun h' =>
    (not_or.mp h').imp_left not_or.mp)
  have hh : ¬ ∃ q : Places S K, goodPlace q = w :=
    fun h => hg (mem_image.mpr ⟨h.choose,mem_univ _,h.choose_spec⟩)
  apply hw
  dsimp only
  rw [finite_cell w x z,finiteTest,if_neg (show w ∉ E from he),dif_neg hh]
  change shellTest w x 0 (localPair z w) = 1
  rw [omitted_shell w x (not_not.mp (show ¬w (x:F) ≠ 1 from hx)),if_pos (not_not.mp (show ¬¬ integralPair w (localPair z w) from hz))]

variable [IsTotallyReal F]

def matrixReal (j : V) (M : M₂) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.map fun a => archCoord j (a.1 j)

theorem real_cell (j : V) (x : Fˣ) (z : U × U) :
    matrixReal j (openMatrix z.1 z.2 (ι (x:F))) =
      cell (archPair z j).1 (archPair z j).2 (arch IsTotallyReal.isReal (x:F) j) := by
  ext i k
  fin_cases i <;> fin_cases k
  · rfl
  · change archCoord j (z.1.1 j * z.2.1 j - ((x:F) : j.Completion)) = _
    rw [map_sub,map_mul]
    exact congrArg (archCoord j (z.1.1 j) * archCoord j (z.2.1 j) - ·)
      (InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) (x:F))
  · exact map_one (archCoord j)
  · rfl

def eulerTest (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (M : M₂) : ℂ :=
  (∏ᶠ w, finiteTest r E t w (matrixFinite w M)) * ∏ j, realProjector (n j) (matrixReal j M)

def phasePair (χ : ∀ w : P, fieldAt w → ℂ) (w : P) (z : pairAt w) :=
  χ w (z.1+z.2)

theorem euler_open (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (ψ : U → ℂ) (χ : ∀ w : P, fieldAt w → ℂ)
    (hc : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, χ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, χ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (x : Fˣ) (z : U × U) :
    ψ (z.1+z.2) * eulerTest n r E t (openMatrix z.1 z.2 (ι (x:F))) =
      rawOpen n r E t (phasePair χ) x z := by
  have hχ : (Function.mulSupport fun w => χ w ((z.1+z.2).2 w.maximalIdeal)).Finite := by
    refine (E.finite_toSet.union (integral_cofinite z)).subset ?_
    intro w hw
    by_cases he : w ∈ E
    · exact Or.inl he
    exact Or.inr (fun h => hw (hc w he _ (add_mem h.1 h.2)))
  rw [hp,eulerTest,rawOpen,mul_mul_mul_comm,← finprod_mul_distrib hχ (finite_test_support r E t x z),
    ← prod_mul_distrib]
  congr 1
  · apply finprod_congr
    intro w
    rw [finite_cell w x z,finite_test_cell]
    rfl
  apply prod_congr rfl
  intro j _
  rw [real_cell j x z]
  change charOne (archCoord j (z.1.1 j + z.2.1 j)) * _ = _
  rw [map_add]
  rfl

end QuadraticTwists.Hilbert.Hecke
