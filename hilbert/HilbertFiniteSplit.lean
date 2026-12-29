import HilbertFiniteCylinder
import Mathlib.MeasureTheory.Integral.Pi

/-! §24. Integrate a product of continuous local coefficients against
the finite test by restricting to its cylinder. Only the designated
places and the indexed good places are retained. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff
  finiteGroupCompact finiteGroupCountable localPGLMeas localPGLBorel placePGLCompact
  placePGLCountable localPGLHausdorff localPGLHaar_isHaar finitePGLHaar_isHaar
variable {F : Type} [Field F] [NumberField F] [Countable F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}

def packetPlaces (E : Finset (FinitePlace F)) (S : Set (Ideal (𝓞 F))) (K : ℝ) :=
  E ∪ univ.image (goodPlace (S:=S) (K:=K))

set_option maxHeartbeats 1000000 in
theorem finite_split (r : Places S K → ℕ) (E : Finset (FinitePlace F)) (t : LocalTests F)
    (b : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ) (hb : ∀ w, Continuous (b w)) :
    let T := packetPlaces E S K
    let g := fun x : FinitePGL F => finitePGLTest r E t x * ∏ w ∈ T, b w (x w)
    Integrable g (finitePGLHaar F) ∧ (∫ x, g x ∂finitePGLHaar F) =
      ∏ w ∈ T, ∫ y, pglFactor r E t w y * b w y ∂localPGLHaar w := by
  intro T g
  let f := fun w : FinitePlace F => pglFactor r E t w * b w
  let H := fun z : FiniteCoordinates T => ∏ w : T, f w.val (z w)
  letI : ∀ w : T, MeasureSpace (LocalPGL (fieldAt w.val)) := fun w => ⟨localPGLHaar w.val⟩
  letI : ∀ w : T, SigmaFinite (volume : Measure (LocalPGL (fieldAt w.val))) :=
    fun w => inferInstanceAs (SigmaFinite (localPGLHaar w.val))
  have hi (w : T) : Integrable (f w.val) (localPGLHaar w.val) := by
    obtain ⟨hc,hs⟩ := pgl_factor_regular r E t w.val
    exact (hc.mul (hb w.val)).integrable_of_hasCompactSupport hs.mul_right
  have hI := Integrable.fintype_prod_dep (f:=fun w : T => f w.val) hi
  have ha (x : FinitePGL F) : finitePGLTest r E t x =
      (restrictedWindow unitAt T).indicator (fun y : FinitePGL F => ∏ w ∈ T, pglFactor r E t w (y w)) x :=
    restricted_finprod (pgl_factor_omitted r E t) x
  have inside (x : FinitePGL F) (hx : x ∈ finiteCylinder T) : g x = H (finiteProjection T x) := by
    change x ∈ restrictedWindow unitAt T at hx
    unfold g
    rw [ha,Set.indicator_of_mem hx,← prod_mul_distrib]
    exact (prod_attach T (fun w => f w (x w))).symm
  have outside (x : FinitePGL F) (hx : x ∉ finiteCylinder T) : g x = 0 := by
    change x ∉ restrictedWindow unitAt T at hx
    unfold g
    rw [ha,Set.indicator_of_not_mem hx,zero_mul]
  have he := finitePGL_supported T (f:=H) hI g inside outside
  refine ⟨he.1,he.2.trans ?_⟩
  exact (integral_fintype_prod_eq_prod T (fun w : T => f w.val)).trans
    (prod_attach T (fun w => ∫ y, f w y ∂localPGLHaar w))

end QuadraticTwists.Hilbert.Hecke
