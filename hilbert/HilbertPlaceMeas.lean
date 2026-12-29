import HilbertProductMeas

/-! §25. Coordinatewise measurability on the product of adelic spaces. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem upper_at_cont (w : P) (b : Fˣ) : Continuous (upperAt w b) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upperAt] <;> fun_prop

theorem upper_place_meas (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (w : P) (b : Fˣ) : Measurable fun y => finiteTest r E t w (upperAt w b y) := by
  have hs (i : ℕ) : Measurable (fun y => sphericalMatrix w i (upperAt w b y)) := by
    let T := {y | integralMatrix w (upperAt w b y) i}
    have ho : IsOpen T := (matrix_locus_open w i).preimage (upper_at_cont w b)
    exact measurable_const.indicator ho.measurableSet
  have hd (y : fieldAt w) : (upperAt w b y).det ≠ 0 := by
    simp [upperAt,Matrix.det_fin_two,b.ne_zero]
  by_cases hw : w ∈ E
  · simp only [finiteTest,if_pos hw,dif_pos (hd _)]
    have hp : Continuous (projAt w) := continuous_coinduced_rng
    exact ((t.cont w).comp (hp.comp ((upper_at_cont w b).subtype_mk hd))).measurable
  simp only [finiteTest,if_neg hw]
  by_cases he : ∃ q : Places S K, goodPlace q = w
  · simp only [dif_pos he]; exact hs _
  simp only [dif_neg he]; exact hs _

variable [IsTotallyReal F] {α : Type} [MeasurableSpace α]

def placeMeas (z : α → U) : Prop :=
  (∀ w : P, Measurable fun x => (z x).2 w.maximalIdeal) ∧
  (∀ j : V, Measurable fun x => archCoord j ((z x).1 j))

theorem place_id : placeMeas (id : U → U) := by
  constructor
  · intro w
    apply Continuous.measurable
    exact ((continuous_apply w.maximalIdeal).comp (RestrictedProduct.continuous_coe.comp
      (continuous_snd : Continuous (fun z : U => z.2))))
  exact fun j => (continuous_apply j).measurable.comp upper_proj_continuous.measurable

theorem place_comp {z : α → U} (hz : Measurable z) : placeMeas z :=
  ⟨fun w => (place_id.1 w).comp hz, fun j => (place_id.2 j).comp hz⟩

theorem place_sub {z y : α → U} (hz : placeMeas z) (hy : placeMeas y) :
    placeMeas (fun x => z x - y x) := by
  refine ⟨fun w => (hz.1 w).sub (hy.1 w),?_⟩
  intro j
  change Measurable fun x => archCoord j ((z x).1 j - (y x).1 j)
  simp only [map_sub]
  exact (hz.2 j).sub (hy.2 j)

variable [Countable F]

theorem upper_meas (n : V → ℕ) (r : Places S K → ℕ) (E : Finset P)
    (t : LocalTests F) (D : ℂ) (b : Fˣ) {z : α → U} (hz : placeMeas z) :
    Measurable fun x => upperOrbital (eulerTest n r E t) D b (z x) := by
  by_cases hb : ∀ j, 0 < coords b j
  · letI := finite_places_countable F
    simp only [upperOrbital,eulerTest,upper_projectors n b hb]
    refine Measurable.div (Measurable.mul (finprod_meas
      (fun w x => finiteTest r E t w (matrixFinite w (adelicUpper b (z x)))) ?_
      (fun x => upper_finite_support r E t b (z x)))
      (measurable_const.mul (Finset.measurable_prod _ ?_))) measurable_const
    · intro w
      simp only [upper_finite_matrix]
      exact (upper_place_meas r E t w b).comp (hz.1 w)
    intro j _
    exact (upper_profile_continuous _ (inv_pos.mpr (hb j))).measurable.comp (hz.2 j)
  have he (x : α) : upperOrbital (eulerTest n r E t) D b (z x) = 0 := by
    by_contra h
    exact hb (upper_euler_support n r E t D b (z x) h).1
  simp only [he]
  exact measurable_const

theorem character_meas (E : Finset P) (ψ : U → ℂ) (τ : ∀ w : P, fieldAt w → ℂ)
    (hτ : ∀ w, Continuous (τ w))
    (h0 : ∀ w ∉ E, ∀ y ∈ w.maximalIdeal.adicCompletionIntegers F, τ w y = 1)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    {z : α → U} (hz : placeMeas z) : Measurable fun x => ψ (z x) := by
  letI := finite_places_countable F
  simp only [hp]
  have hs (x : α) : (Function.mulSupport fun w => τ w ((z x).2 w.maximalIdeal)).Finite := by
    refine (E.finite_toSet.union (integral_cofinite (z x,0))).subset ?_
    intro w hw
    by_cases he : w ∈ E
    · exact Or.inl he
    exact Or.inr (fun h => hw (h0 w he _ h.1))
  have hc : Continuous charOne := by unfold charOne; fun_prop
  exact (finprod_meas (fun w x => τ w ((z x).2 w.maximalIdeal))
    (fun w => (hτ w).measurable.comp (hz.1 w)) hs).mul
    (Finset.measurable_prod _ (fun j _ => hc.measurable.comp (hz.2 j)))

end QuadraticTwists.Hilbert.Hecke
