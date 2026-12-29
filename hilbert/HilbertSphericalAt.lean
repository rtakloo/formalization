import HilbertLocalAt
import HilbertSphericalSet
import Mathlib.Topology.Algebra.Indicator

/-! §24. The unramified shell at exponent zero is the image of
integral matrices of unit determinant norm. All the other shells,
including imprimitive representatives, give continuous compactly
supported functions on the same group. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w

theorem pgl_zero_set :
    pglAtHomeo w '' sphericalSet w 0 = (integralPGL K : Set (LocalPGL K)) := by
  rw [spherical_window_image,Set.image_image]
  have hu (m : InvertibleAt w) :
      m.val ∈ sphericalWindow w 0 ↔ (∀ i j, ‖m.val i j‖ ≤ 1) ∧ ‖m.val.det‖ = 1 := by
    simp [sphericalWindow]
  ext g
  rw [SetLike.mem_coe,integral_PGL_iff]
  constructor
  · rintro ⟨m,hm,he⟩
    exact ⟨detUnit m,(hu m).mp hm,he⟩
  rintro ⟨a,ha,he⟩
  refine ⟨unitDet a,(hu (unitDet a)).mpr ha,?_⟩
  change localClass (detUnit (unitDet a)) = g
  rw [detUnit_unitDet]
  exact he

theorem integralPGL_open : IsOpen (integralPGL K : Set (LocalPGL K)) := by
  rw [← pgl_zero_set]
  exact (pglAtHomeo w).isOpenMap _ (spherical_set_open w 0)

theorem integralPGL_compact : IsCompact (integralPGL K : Set (LocalPGL K)) := by
  rw [← pgl_zero_set]
  exact (spherical_set_compact w 0).image (pglAtHomeo w).continuous

def pglShell (r : ℕ) := sphericalTest w r ∘ (pglAtHomeo w).symm

theorem pgl_shell_lift (r : ℕ) (m : InvertibleAt w) :
    pglShell w r (pglAtHomeo w (projAt w m)) = sphericalMatrix w r m.val := by
  rw [pglShell, Function.comp_apply, Homeomorph.symm_apply_apply, spherical_test_matrix]

theorem pgl_shell_zero :
    pglShell w 0 = (integralPGL K : Set (LocalPGL K)).indicator (fun _ => 1) := by
  funext x
  obtain ⟨y,rfl⟩ := (pglAtHomeo w).surjective x
  rw [pglShell,Function.comp_apply,Homeomorph.symm_apply_apply,← pgl_zero_set]
  have he : pglAtHomeo w y ∈ pglAtHomeo w '' sphericalSet w 0 ↔ y ∈ sphericalSet w 0 :=
    (pglAtHomeo w).injective.mem_set_image
  by_cases hy : y ∈ sphericalSet w 0
  · rw [sphericalTest,Set.indicator_of_mem hy,Set.indicator_of_mem (he.mpr hy)]
    simp [shellWeight]
  rw [sphericalTest,Set.indicator_of_not_mem hy,Set.indicator_of_not_mem (mt he.mp hy)]

theorem pgl_shell_regular (r : ℕ) :
    Continuous (pglShell w r) ∧ HasCompactSupport (pglShell w r) := by
  letI : T2Space (LocalPGL K) := localPGLHausdorff
  letI : T2Space (ProjectiveAt w) := (pglAtHomeo w).isEmbedding.t2Space
  have hc := spherical_set_compact w r
  have he : IsClopen (sphericalSet w r) := ⟨hc.isClosed,spherical_set_open w r⟩
  refine ⟨(he.continuous_indicator (continuous_const (y := (shellWeight w r:ℂ)))).comp
    (pglAtHomeo w).symm.continuous, ?_⟩
  have hk := hc.image (pglAtHomeo w).continuous
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  intro x hx
  refine ⟨(pglAtHomeo w).symm x,?_,(pglAtHomeo w).apply_symm_apply x⟩
  by_contra hn
  exact hx (Set.indicator_of_not_mem hn (fun _ => (shellWeight w r:ℂ)))

end QuadraticTwists.Hilbert.Hecke
