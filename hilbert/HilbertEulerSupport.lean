import HilbertEulerTest

/-! On every translated rational kernel summand the finite Euler
product is a genuine product with only finitely many factors ≠ 1. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation Filter
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "ι" => algebraMap F U
local notation "M₂" => Matrix (Fin 2) (Fin 2) U
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem matrix_entries_integral (M : M₂) :
    ∀ᶠ w : P in cofinite, ∀ i j, matrixFinite w M i j ∈ w.maximalIdeal.adicCompletionIntegers F := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have h := eventually_cofinite.mpr (integral_cofinite (M i j,0))
  exact h.mono fun w hw => hw.1

theorem shifted_det (z : U × U) (g : GLRep F) (w : P) :
    (matrixFinite w (shiftMatrix z g.val)).det = FinitePlace.embedding w.maximalIdeal g.val.det := by
  have hd : (shiftMatrix z g.val).det = ι g.val.det := by
    rw [shiftMatrix,Matrix.det_mul,Matrix.det_mul]
    have hm : (g.val.map ι).det = ι g.val.det := by
      simp [Matrix.det_fin_two]
    rw [hm]
    simp [Matrix.det_fin_two]
  have he := congrArg (fun y : U => y.2 w.maximalIdeal) hd
  exact he

theorem shifted_support (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (z : U × U) (g : GLRep F) :
    (Function.mulSupport fun w => finiteTest r E t w (matrixFinite w (shiftMatrix z g.val))).Finite := by
  let G := univ.image (goodPlace (S:=S) (K:=K))
  have hd : ∀ᶠ w : P in cofinite, w g.val.det = 1 :=
    eventually_cofinite.mpr (FinitePlace.mulSupport_finite g.property)
  have he : ∀ᶠ w : P in cofinite, w ∉ E ∪ G :=
    eventually_cofinite.mpr ((E ∪ G).finite_toSet.subset (fun _ h => not_not.mp h))
  change {w : P | ¬ finiteTest r E t w (matrixFinite w (shiftMatrix z g.val)) = 1}.Finite
  apply eventually_cofinite.mp
  filter_upwards [he,hd,matrix_entries_integral (shiftMatrix z g.val)] with w hw hdet hint
  have hh : ¬ ∃ q : Places S K, goodPlace q = w :=
    fun h => hw (mem_union_right _ (mem_image.mpr ⟨h.choose,mem_univ _,h.choose_spec⟩))
  have hn : w ∉ E := fun h => hw (mem_union_left _ h)
  have hi : integralMatrix w (matrixFinite w (shiftMatrix z g.val)) 0 := by
    refine ⟨1,?_,?_⟩
    · rw [shifted_det,FinitePlace.norm_embedding_eq,hdet]
      simp
    intro i j
    rw [one_mul]
    exact (completion_le _ _).mpr (hint i j)
  rw [finiteTest,if_neg hn,dif_neg hh,sphericalMatrix,if_pos hi]
  simp [shellWeight]

end QuadraticTwists.Hilbert.Hecke
