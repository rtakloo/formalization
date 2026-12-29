import HilbertMixedIdeal
import HilbertMixedWeyl

/-! §25. The two good products for the actual finite test, with omitted
places represented by their exponent-zero integral. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F)) (t : LocalTests F)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)) [∀ w, SFinite (ν w)]
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)

def mixedGoodFactor (r : Places S K → ℕ) (weyl : Bool) (w : P) : ℂ :=
  if w ∈ E then 1 else
    ∫ p : fieldAt w × fieldAt w, τ w p.2 *
      finiteTest r E t w (mixedMatrix p.1 (if weyl then some 0 else none) p.2)
      ∂(ν w).prod (localHaar w.maximalIdeal)

set_option maxHeartbeats 650000 in
include inv mass hc in
theorem mixed_good_factor (r : Places S K → ℕ) (weyl : Bool) (w : P) (hw : w ∉ E) :
    mixedGoodFactor E t ν τ r weyl w =
      (shellWeight w (if h : ∃ j : Places S K, goodPlace j = w then r h.choose else 0) : ℂ) := by
  rw [mixedGoodFactor,if_neg hw]
  simp only [finiteTest,if_neg hw]
  have aux (i : ℕ) :
      (∫ p : fieldAt w × fieldAt w, τ w p.2 *
        sphericalMatrix w i (mixedMatrix p.1 (if weyl then some 0 else none) p.2)
        ∂(ν w).prod (localHaar w.maximalIdeal)) = (shellWeight w i : ℂ) := by
    cases weyl
    · exact (mixed_good_integral w (ν w) (inv w hw) (mass w hw) (τ w) (hc w hw) i).2.1
    · exact (mixed_weyl_integral w (ν w) (inv w hw) (mass w hw) (τ w) (hc w hw) i).2.1
  by_cases h : ∃ j : Places S K, goodPlace j = w
  · simp only [dif_pos h]
    exact aux (r h.choose)
  · simp only [dif_neg h]
    exact aux 0

include inv mass hc in
theorem mixed_good_product (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I)
    (weyl : Bool) :
    (∏ᶠ w, mixedGoodFactor E t ν τ (heckeExponents (S:=S) (K:=K) I) weyl w) =
      (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ) := by
  let r := heckeExponents (S:=S) (K:=K) I
  let T := (univ : Finset (Places S K)).image goodPlace
  have hs : Function.mulSupport (mixedGoodFactor E t ν τ r weyl) ⊆ (T : Set P) := by
    intro w hw
    by_contra e
    apply hw
    by_cases h : w ∈ E
    · simp [mixedGoodFactor,h]
    have he : ¬ ∃ j : Places S K, goodPlace j = w :=
      fun ⟨j,hj⟩ => e (mem_image.mpr ⟨j,mem_univ _,hj⟩)
    rw [mixed_good_factor E t ν τ inv mass hc r weyl w h,dif_neg he]
    simp [shellWeight]
  rw [finprod_eq_prod_of_mulSupport_subset _ hs,← mixed_shell_ideal I hl hu cop,
    Complex.ofReal_prod]
  unfold T
  rw [prod_image good_inj.injOn]
  refine prod_congr rfl fun j _ => ?_
  have hj : goodPlace j ∉ E := fun e => disjoint_left.mp (good_disjoint E bad K)
    e (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  have ex : ∃ i : Places S K, goodPlace i = goodPlace j := ⟨j,rfl⟩
  rw [mixed_good_factor E t ν τ inv mass hc r weyl _ hj,dif_pos ex,good_inj ex.choose_spec]

end QuadraticTwists.Hilbert.Hecke
