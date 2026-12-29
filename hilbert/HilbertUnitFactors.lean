import HilbertDiagonalShift
import HilbertLineIntegral

/-! §25. The index one leaves the exceptional and infinite factors. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar

def exceptionalLine (t : LocalTests F) (w : P) (x : fieldAt w) : ℂ :=
  t.test w (projAt w ⟨upperAt w 1 x,by simp [upperAt,Matrix.det_fin_two]⟩)

theorem exceptional_line_cont (t : LocalTests F) (w : P) :
    Continuous (exceptionalLine t w) := by
  have hp : Continuous (projAt w) := continuous_coinduced_rng
  exact (t.cont w).comp (hp.comp ((upper_at_cont w 1).subtype_mk
    (fun x => by simp [upperAt,Matrix.det_fin_two])))

theorem unit_bad (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (w : P) (hw : w ∈ E) (x : fieldAt w) :
    finiteTest r E t w (upperAt w 1 x) = exceptionalLine t w x := by
  have hd : (upperAt w 1 x).det ≠ 0 := by simp [upperAt,Matrix.det_fin_two]
  rw [finiteTest,if_pos hw,dif_pos hd]
  rfl

theorem unit_good (E : Finset P) (t : LocalTests F)
    (w : P) (hw : w ∉ E) (x : fieldAt w) :
    finiteTest (0 : Places S K → ℕ) E t w (upperAt w 1 x) =
      if x ∈ w.maximalIdeal.adicCompletionIntegers F then 1 else 0 := by
  have he : x ∈ w.maximalIdeal.adicCompletionIntegers F ↔ ‖x‖ ≤ 1 := (completion_le _ _).symm
  rw [finiteTest,if_neg hw]
  split <;> simp [sphericalMatrix,diagonal_shell,he,shellWeight]

theorem line_outside (E : Finset P) (z : U) :
    z ∈ cylinder E ↔ ∀ w ∉ E, z.2 w.maximalIdeal ∈ w.maximalIdeal.adicCompletionIntegers F := by
  constructor
  · intro h w hw
    exact h w.maximalIdeal (by rwa [FinitePlace.mk_maximalIdeal])
  intro h v hv
  have hh := h (FinitePlace.mk v) hv
  rw [FinitePlace.maximalIdeal_mk] at hh
  exact hh

def unitFinite (t : LocalTests F) (τ : ∀ w : P, fieldAt w → ℂ) (w : P) (x : fieldAt w) :=
  τ w (-x) * exceptionalLine t w x

def unitReal (n : ℕ) (x : ℝ) :=
  charOne (-x) * (upperScalar n * upperProfile n 1 x)

theorem unit_real (n : ℕ) : (∫ x, unitReal n x) = realUpper n := by
  have he (x : ℝ) : unitReal n x =
      upperScalar n * (charOne (-x) / (2 + ((-x:ℝ):ℂ) * Complex.I)^(n+1)) := by
    simp only [unitReal,upperProfile,Real.sqrt_one,Complex.ofReal_one,one_pow,
      Complex.ofReal_add,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg,one_add_one_eq_two,Complex.ofReal_ofNat]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_neg_eq_self
    (fun x : ℝ => charOne x / (2+(x:ℂ)*Complex.I)^(n+1))]
  rfl

theorem unit_real_meas (n : ℕ) : Measurable (unitReal n) := by
  have hc : Continuous charOne := by unfold charOne; fun_prop
  exact ((hc.comp continuous_neg).mul
    (continuous_const.mul (upper_profile_continuous n one_pos))).measurable

theorem unit_finite (E : Finset P) (t : LocalTests F) (τ : ∀ w : P, fieldAt w → ℂ)
    (h0 : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1) (z : U) :
    (∏ᶠ w : P, τ w ((-z).2 w.maximalIdeal)) *
    (∏ᶠ w : P, finiteTest (0 : Places S K → ℕ) E t w (matrixFinite w (adelicUpper 1 z))) =
      (cylinder E : Set U).indicator (fun y =>
        ∏ w : E, unitFinite t τ w.val (y.2 w.val.maximalIdeal)) z := by
  let m := fun w : P => finiteTest (0 : Places S K → ℕ) E t w (matrixFinite w (adelicUpper 1 z))
  have he (w : P) (hw : w ∉ E) :
      m w = if z.2 w.maximalIdeal ∈ w.maximalIdeal.adicCompletionIntegers F then 1 else 0 := by
    unfold m
    rw [upper_finite_matrix,unit_good _ _ _ hw]
  by_cases hz : z ∈ cylinder E
  · rw [Set.indicator_of_mem hz]
    have hx := (line_outside E z).mp hz
    have hχ : Function.mulSupport (fun w => τ w ((-z).2 w.maximalIdeal)) ⊆ (E : Set P) :=
      fun w hw => Classical.byContradiction fun h => hw (h0 w h _ (neg_mem (hx w h)))
    have hm : Function.mulSupport m ⊆ (E : Set P) :=
      fun w hw => Classical.byContradiction fun h => hw ((he w h).trans (if_pos (hx w h)))
    rw [finprod_eq_prod_of_mulSupport_subset _ hχ,finprod_eq_prod_of_mulSupport_subset _ hm,
      ← prod_mul_distrib,← prod_coe_sort E (fun w : P => τ w ((-z).2 w.maximalIdeal) * m w)]
    apply prod_congr rfl
    intro w _
    unfold m unitFinite
    rw [upper_finite_matrix,unit_bad _ _ _ _ w.property]
    rfl
  rw [Set.indicator_of_not_mem hz]
  rw [line_outside] at hz
  push_neg at hz
  obtain ⟨w,hw,hx⟩ := hz
  rw [finprod_eq_zero m w ((he w hw).trans (if_neg hx))
    (upper_finite_support _ _ _ _ _),mul_zero]

end QuadraticTwists.Hilbert.Hecke
