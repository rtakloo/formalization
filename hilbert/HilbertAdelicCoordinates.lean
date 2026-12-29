import HilbertCompletedOrbital
import HilbertHaarProjection
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.MeasureTheory.Constructions.Pi

/-! §§24–25. Actual coordinate projections on the adelic plane. The
omitted coordinates are integral, and any finite tuple lifts by zeros. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "Q" => HeightOneSpectrum (𝓞 F)

abbrev fieldAt (w : P) := w.maximalIdeal.adicCompletion F
abbrev pairAt (w : P) := fieldAt w × fieldAt w

def cylinder (T : Finset P) : AddSubgroup A where
  carrier := {x | ∀ v : Q, FinitePlace.mk v ∉ T → x.2 v ∈ v.adicCompletionIntegers F}
  zero_mem' := fun _ _ => zero_mem _
  add_mem' := fun hx hy v h => add_mem (hx v h) (hy v h)
  neg_mem' := fun hx v h => neg_mem (hx v h)

theorem cylinder_open (T : Finset P) : IsOpen (cylinder T : Set A) := by
  have ho (v : Q) : IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    rw [integral_ball]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  exact (RestrictedProduct.isOpen_forall_imp_mem ho (p := fun v => FinitePlace.mk v ∉ T)).preimage
    (continuous_snd : Continuous (fun x : A => x.2))

theorem finite_lift (T : Finset P) (y : ∀ w : T, fieldAt w.val) :
    ∃ x : FiniteAdeleRing (𝓞 F) F, (∀ v : Q, FinitePlace.mk v ∉ T →
      x v ∈ v.adicCompletionIntegers F) ∧ ∀ w : T, x w.val.maximalIdeal = y w := by
  let g : ∀ v : Q, v.adicCompletion F :=
    ∑ w : T, Pi.single (f := fun v : Q => v.adicCompletion F) w.val.maximalIdeal (y w)
  have hz (v : Q) (hv : FinitePlace.mk v ∉ T) : g v = 0 := by
    unfold g
    rw [sum_apply]
    refine sum_eq_zero fun w _ => Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact hv (by simp)
  have hi (v : Q) (hv : FinitePlace.mk v ∉ T) : g v ∈ v.adicCompletionIntegers F := by
    rw [hz v hv]; exact zero_mem _
  have he : ∀ᶠ v in Filter.cofinite, g v ∈ v.adicCompletionIntegers F := by
    apply Filter.eventually_cofinite.mpr
    refine (T.finite_toSet.image FinitePlace.maximalIdeal).subset ?_
    intro v hv
    exact ⟨FinitePlace.mk v,Classical.byContradiction fun h => hv (hi v h),FinitePlace.maximalIdeal_mk v⟩
  refine ⟨⟨g,he⟩,hi,?_⟩
  intro w
  change g w.val.maximalIdeal = _
  unfold g
  rw [sum_apply,sum_eq_single_of_mem w (mem_univ w),Pi.single_eq_same]
  exact fun u _ h => Pi.single_eq_of_ne (fun e => h (Subtype.ext
    (FinitePlace.maximalIdeal_injective e.symm))) _

variable [IsTotallyReal F]
def archCoord (j : V) := InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal j)
def adeleProj (T : Finset P) : (A × A) →+ ((∀ w : T, pairAt w.val) × (V → ℝ × ℝ)) where
  toFun z := (fun w => (z.1.2 w.val.maximalIdeal,z.2.2 w.val.maximalIdeal),
    fun j => (archCoord j (z.1.1 j),archCoord j (z.2.1 j)))
  map_zero' := by ext <;> simp [archCoord] <;> rfl
  map_add' := by
    intro a b
    apply Prod.ext
    · rfl
    · funext j
      exact Prod.ext (map_add (archCoord j) (a.1.1 j) (b.1.1 j))
        (map_add (archCoord j) (a.2.1 j) (b.2.1 j))

theorem adele_lift (T : Finset P) (y : (∀ w : T, pairAt w.val) × (V → ℝ × ℝ)) :
    ∃ x ∈ (cylinder T).prod (cylinder T), adeleProj T x = y := by
  obtain ⟨a,ha,ea⟩ := finite_lift T (fun w => (y.1 w).1)
  obtain ⟨b,hb,eb⟩ := finite_lift T (fun w => (y.1 w).2)
  refine ⟨((fun j => (archCoord j).symm (y.2 j).1,a),
    (fun j => (archCoord j).symm (y.2 j).2,b)),⟨ha,hb⟩,?_⟩
  exact Prod.ext (funext fun w => Prod.ext (ea w) (eb w))
    (funext fun j => Prod.ext ((archCoord j).apply_symm_apply _) ((archCoord j).apply_symm_apply _))

theorem adele_continuous (T : Finset P) : Continuous (adeleProj T) := by
  have hf (v : Q) : Continuous (fun z : A => z.2 v) :=
    (continuous_apply v).comp (RestrictedProduct.continuous_coe.comp
      (continuous_snd : Continuous (fun z : A => z.2)))
  have hr (j : V) : Continuous (fun z : A => archCoord j (z.1 j)) :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal j)).continuous.comp
      ((continuous_apply j).comp (continuous_fst : Continuous (fun z : A => z.1)))
  exact (continuous_pi fun w : T => ((hf w.val.maximalIdeal).comp continuous_fst).prodMk
    ((hf w.val.maximalIdeal).comp continuous_snd)).prodMk
    (continuous_pi fun j => ((hr j).comp continuous_fst).prodMk ((hr j).comp continuous_snd))

end QuadraticTwists.Hilbert.Hecke
