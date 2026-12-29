import HilbertDiagonalShift

/-! §25. Realize the abstract orthogonality argument on the actual
compact additive groups of local integers, with Haar probability.
For positive exponent a conductor witness pulls back a nontrivial
character by multiplication. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "Q" => HeightOneSpectrum (𝓞 F)
attribute [local instance] localMeas localBorel localProper hHaar

abbrev axisIntegers := w.maximalIdeal.adicCompletionIntegers F
local instance axisIntMeas : MeasurableSpace (axisIntegers w) := borel _
local instance axisIntBorel : BorelSpace (axisIntegers w) := ⟨rfl⟩

theorem axis_compact : CompactSpace (axisIntegers w) := by
  apply isCompact_iff_compactSpace.mp
  unfold axisIntegers
  rw [integral_ball]
  exact isCompact_closedBall _ _

def axisWindow : TopologicalSpace.PositiveCompacts (axisIntegers w) := by
  letI := axis_compact w
  exact ⟨⟨Set.univ,isCompact_univ⟩,0,by simp⟩

def axisProb : Measure (axisIntegers w) := Measure.addHaarMeasure (axisWindow w)

theorem axis_prob : (axisProb w).real Set.univ = 1 := by
  have he : axisProb w Set.univ = 1 := Measure.addHaarMeasure_self (K₀:=axisWindow w)
  rw [measureReal_def,he,ENNReal.toReal_one]

theorem axis_inv : (axisProb w).IsAddLeftInvariant := by
  unfold axisProb
  infer_instance

theorem single_add (x y : fieldAt w) :
    singlePlace w (x+y) = singlePlace w x + singlePlace w y := by
  apply Prod.ext
  · exact (zero_add _).symm
  apply RestrictedProduct.ext
  intro v
  exact congrFun (Pi.single_add (f:=fun u : Q => u.adicCompletion F) w.maximalIdeal x y) v

def axisChar (ψ : U → ℂ) (y : fieldAt w) (r : ℕ) (x : axisIntegers w) : ℂ :=
  if r = 0 then 1 else ψ (singlePlace w (y * (x:fieldAt w)))

theorem axis_char_add (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (y : fieldAt w) (r : ℕ) (x z : axisIntegers w) :
    axisChar w ψ y r (x+z) = axisChar w ψ y r x * axisChar w ψ y r z := by
  by_cases h : r = 0
  · simp [axisChar,h]
  simp only [axisChar,if_neg h]
  change ψ (singlePlace w (y * ((x:fieldAt w) + (z:fieldAt w)))) = _
  rw [mul_add,single_add,ha]

theorem axis_char_nontrivial (ψ : U → ℂ) (y : fieldAt w)
    (hy : ψ (singlePlace w y) ≠ 1) (r : ℕ) (hr : r ≠ 0) :
    ∃ x, axisChar w ψ y r x ≠ 1 := by
  refine ⟨1,?_⟩
  rw [axisChar,if_neg hr,show ((1:axisIntegers w):fieldAt w) = 1 by rfl,mul_one]
  exact hy

end QuadraticTwists.Hilbert.Hecke
