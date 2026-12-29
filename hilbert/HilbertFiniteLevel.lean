import HilbertLevelIdeal
import HilbertKOneIdeal

/-! §24, v1 lines 5504–5515. Choose a common level for the original
tests, independently of the Hecke exponents and global constituents.
The full support bound is a separate condition on the local multipliers. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
  (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

structure WWLevelData where
  label : ∀ v : ↥E, (L v.val v.property).D.Ω → LocalLabel
  x : ∀ v : ↥E, (L v.val v.property).D.Ω → ℝ
  family : ∀ v : ↥E, let T := L v.val v.property
    LocalFamily v.val T.D T.ψ T.P T.h T.H (label v) (x v)
  R : ↥E → ℕ
  large : ∀ v, 2 ≤ R v

variable {E τ L} (A : WWLevelData E τ L)

namespace WWLevelData

def FullSupport : Prop :=
  ∀ (v : ↥E) σ, (L v.val v.property).B.A σ ≠ 0 → (A.label v σ).1 ≤ A.R v

theorem support_of_joint (twist : ∀ v : ↥E, (L v.val v.property).D.Ω → (L v.val v.property).D.Ω)
    (hs : ∀ (v : ↥E) σ, (L v.val v.property).B.A σ ≠ 0 →
      twistPair (A.label v) (twist v) σ ∈ jointLabels (A.R v)) :
    A.FullSupport :=
  fun v σ hn => mem_labels.mp (Finset.mem_product.mp (hs v σ hn)).1

def coordLevel (w : FinitePlace F) : Subgroup (LocalPGL (fieldAt w)) :=
  if h : w ∈ E then originalLevel w (L w h) (A.family ⟨w,h⟩) (A.R ⟨w,h⟩)
  else integralPGL (fieldAt w)

theorem coordLevel_image (w : FinitePlace F) :
    (A.coordLevel w : Set (LocalPGL (fieldAt w))) =
      kOneImage w (localExponent (wwLevelIdeal E A.R) w) := by
  rw [wwLevelIdeal_exponent,coordLevel]
  split
  · exact originalLevel_kOne w _ _ _
  exact (kOneImage_zero w).symm

theorem coordLevel_open (w : FinitePlace F) :
    IsOpen (A.coordLevel w : Set (LocalPGL (fieldAt w))) := by
  unfold coordLevel
  split
  · exact originalLevel_open w _ _ _
  exact integralPGL_open w

theorem coordLevel_compact (w : FinitePlace F) :
    IsCompact (A.coordLevel w : Set (LocalPGL (fieldAt w))) := by
  unfold coordLevel
  split
  · exact originalLevel_compact w _ _ _
  exact integralPGL_compact w

def finiteLevel : Subgroup (FinitePGL F) where
  carrier := {g | ∀ w, g w ∈ A.coordLevel w}
  one_mem' := fun w => (A.coordLevel w).one_mem
  mul_mem' := fun ha hb w => (A.coordLevel w).mul_mem (ha w) (hb w)
  inv_mem' := fun ha w => (A.coordLevel w).inv_mem (ha w)

theorem finiteLevel_iff (g : FinitePGL F) :
    g ∈ A.finiteLevel ↔ ∀ w, g w ∈ kOneImage w (localExponent (wwLevelIdeal E A.R) w) := by
  simp only [← A.coordLevel_image,SetLike.mem_coe]
  rfl

theorem finiteLevel_lifts (g : FinitePGL F) :
    g ∈ A.finiteLevel ↔ ∃ m : ∀ w : FinitePlace F, InvertibleAt w,
      ∀ w, kOneRep w (localExponent (wwLevelIdeal E A.R) w) (m w) ∧
        pglAtHomeo w (projAt w (m w)) = g w := by
  rw [A.finiteLevel_iff]
  exact Classical.skolem

theorem finiteLevel_compact : IsCompact (A.finiteLevel : Set (FinitePGL F)) := by
  apply restricted_box_compact unitAt E (fun w => A.coordLevel w) A.coordLevel_compact
  intro w hw
  rw [coordLevel,dif_neg hw]

theorem finiteLevel_open : IsOpen (A.finiteLevel : Set (FinitePGL F)) := by
  letI : ∀ w : FinitePlace F, T2Space (LocalPGL (fieldAt w)) := fun _ => localPGLHausdorff
  have he : (A.finiteLevel : Set (FinitePGL F)) =
      restrictedWindow unitAt E ∩ ⋂ w ∈ E, (fun g : FinitePGL F => g w) ⁻¹'
        (A.coordLevel w : Set (LocalPGL (fieldAt w))) := by
    ext g
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage,SetLike.mem_coe]
    constructor
    · intro h
      refine ⟨fun w hw => ?_,fun w _ => h w⟩
      have hg := h w
      rwa [coordLevel,dif_neg hw] at hg
    rintro ⟨h,h'⟩ w
    by_cases hw : w ∈ E
    · exact h' w hw
    rw [coordLevel,dif_neg hw]
    exact h w hw
  rw [he]
  exact (restricted_window_clopen unitAt E integralPGL_open
    (fun w => (integralPGL_compact w).isClosed)).isOpen.inter
      (isOpen_biInter_finset fun w _ => (A.coordLevel_open w).preimage (restricted_eval unitAt w))

end WWLevelData

variable {ι : Type} {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}

def TraceLevels.wwLevel (T : TraceLevels E τ L component l) : WWLevelData E τ L :=
  ⟨T.label,T.x,T.family,T.R,T.large⟩

end QuadraticTwists.Hilbert.Hecke
