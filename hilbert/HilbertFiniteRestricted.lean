import HilbertProductMeas
import HilbertSphericalAt
import HilbertRestrictedTest

/-! §24. A finite adelic test for an arbitrary packet t of exceptional
functions. When t is conjugated this gives the conjugated Euler test.
Use a separate packet of original functions for convolution. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {K : ℝ}
local notation "P" => FinitePlace F

abbrev unitAt (w : P) : Set (LocalPGL (fieldAt w)) := integralPGL (fieldAt w)

abbrev FinitePGL (F : Type) [Field F] [NumberField F] :=
  RestrictedProduct (fun w : FinitePlace F => LocalPGL (fieldAt w)) unitAt cofinite

def pglFactor (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) (w : P) :
    LocalPGL (fieldAt w) → ℂ :=
  if w ∈ E then t.test w ∘ (pglAtHomeo w).symm
  else if h : ∃ q : Places S K, goodPlace q = w then pglShell w (r h.choose)
  else pglShell w 0

theorem pgl_factor_lift (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (w : P) (m : InvertibleAt w) :
    pglFactor r E t w (pglAtHomeo w (projAt w m)) = finiteTest r E t w m.val := by
  unfold pglFactor finiteTest
  by_cases he : w ∈ E
  · rw [if_pos he, if_pos he, dif_pos m.property, Function.comp_apply,
      Homeomorph.symm_apply_apply]
  rw [if_neg he,if_neg he]
  split <;> exact pgl_shell_lift w _ m

theorem pgl_factor_regular (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) (w : P) :
    Continuous (pglFactor r E t w) ∧ HasCompactSupport (pglFactor r E t w) := by
  unfold pglFactor
  split
  · exact ⟨(t.cont w).comp (pglAtHomeo w).symm.continuous,
      (t.compact w).comp_homeomorph (pglAtHomeo w).symm⟩
  split <;> exact pgl_shell_regular w _

theorem pgl_factor_omitted (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) :
    ∀ w ∉ E ∪ univ.image (goodPlace (S:=S) (K:=K)),
    pglFactor r E t w = (unitAt w).indicator (fun _ => 1) := by
  intro w hw
  have he : w ∉ E := fun h => hw (mem_union_left _ h)
  have hg : ¬ ∃ q : Places S K, goodPlace q = w := by
    rintro ⟨q,hq⟩
    exact hw (mem_union_right _ (mem_image.mpr ⟨q,mem_univ _,hq⟩))
  rw [pglFactor,if_neg he,dif_neg hg]
  exact pgl_shell_zero w

def finitePGLTest (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) (x : FinitePGL F) :=
  ∏ᶠ w, pglFactor r E t w (x w)

theorem finite_pgl_regular (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) :
    Continuous (finitePGLTest r E t) ∧ HasCompactSupport (finitePGLTest r E t) := by
  letI : ∀ w : P, T2Space (LocalPGL (fieldAt w)) := fun _ => localPGLHausdorff
  have ho (w : P) : IsOpen (unitAt w) := integralPGL_open w
  have hc (w : P) : IsCompact (unitAt w) := integralPGL_compact w
  have hm := pgl_factor_omitted r E t
  exact ⟨restricted_continuous ho hc hm (fun w _ => (pgl_factor_regular r E t w).1),
    restricted_support hc hm (fun w _ => (pgl_factor_regular r E t w).2)⟩

theorem finite_hecke_lifts (I : Ideal (𝓞 F)) (E : Finset P) (t : LocalTests F)
    (x : FinitePGL F) (m : ∀ w : P, InvertibleAt w)
    (hm : ∀ w, x w = pglAtHomeo w (projAt w (m w))) :
    finitePGLTest (heckeExponents (S:=S) (K:=K) I) E t x =
      ∏ᶠ w, finiteTest (heckeExponents (S:=S) (K:=K) I) E t w (m w).val := by
  apply finprod_congr
  intro w
  rw [hm w,pgl_factor_lift]

theorem finite_pgl_topology (F : Type) [Field F] [NumberField F] [Countable F] :
    IsTopologicalGroup (FinitePGL F) ∧ T2Space (FinitePGL F) ∧
      LocallyCompactSpace (FinitePGL F) ∧ SecondCountableTopology (FinitePGL F) := by
  letI : Countable (FinitePlace F) := finite_places_countable F
  letI : ∀ w : FinitePlace F, T2Space (LocalPGL (fieldAt w)) := fun _ => localPGLHausdorff
  letI : ∀ w : FinitePlace F, ProperSpace (fieldAt w) := fun w => completion_proper w.maximalIdeal
  letI : ∀ w : FinitePlace F, SecondCountableTopology (LocalPGL (fieldAt w)) :=
    fun w => localPGLCountable
  letI : Fact (∀ w : FinitePlace F, IsOpen (unitAt w)) := ⟨integralPGL_open⟩
  letI : ∀ w : FinitePlace F, CompactSpace (integralPGL (fieldAt w)) :=
    fun w => isCompact_iff_compactSpace.mp (integralPGL_compact w)
  exact ⟨inferInstance,inferInstance,inferInstance,restricted_countable (A := unitAt) integralPGL_open⟩

end QuadraticTwists.Hilbert.Hecke
