import HilbertDiagonalIsolation

/-! §24, v1 lines 5495–5499. An open identity neighborhood for the
rational diagonal, using a single restricted cylinder at finite places.
No hypothesis of discreteness of rational points is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField

theorem real_residual_cont (i j : Fin 2) :
    Continuous (fun x : RealPGL => projectiveResidual x i j) := by
  apply (QuotientGroup.isQuotientMap_mk realScalars).continuous_iff.mpr
  change Continuous (fun g : RealMatˣ => scalarResidual g.val i j)
  have hv : Continuous (fun g : RealMatˣ => g.val) := Units.continuous_val
  have entry (i j : Fin 2) : Continuous (fun g : RealMatˣ => g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hv)
  unfold scalarResidual
  apply Continuous.div
  · exact ((entry i j).sub ((entry 0 0).mul continuous_const)).pow 2
  · simp only [Matrix.det_fin_two]
    exact ((entry 0 0).mul (entry 1 1)).sub ((entry 0 1).mul (entry 1 0))
  exact real_det_ne

def diagonalWindow (F : Type) [Field F] [NumberField F] :
    Set (FinitePGL F × (InfinitePlace F → RealPGL)) :=
  (restrictedWindow unitAt ∅).prod {g | ∀ v i j, ‖projectiveResidual (g v) i j‖ < 1}

theorem diagonalWindow_open (F : Type) [Field F] [NumberField F] :
    IsOpen (diagonalWindow F) := by
  letI : ∀ w : FinitePlace F, T2Space (LocalPGL (fieldAt w)) := fun _ => localPGLHausdorff
  refine IsOpen.prod (restricted_window_clopen unitAt ∅ integralPGL_open
    (fun w => (integralPGL_compact w).isClosed)).isOpen ?_
  simp only [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => ?_
  exact isOpen_lt ((real_residual_cont i j).comp (continuous_apply v)).norm continuous_const

theorem diagonalWindow_one (F : Type) [Field F] [NumberField F] :
    1 ∈ diagonalWindow F := by
  refine ⟨fun w _ => (integralPGL (fieldAt w)).one_mem,?_⟩
  intro v i j
  change ‖projectiveResidual (1 : LocalPGL ℝ) i j‖ < 1
  rw [residual_one,norm_zero]
  exact zero_lt_one

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

theorem diagonal_singleton :
    (Subtype.val : (diagonalPGL F).range → _) ⁻¹' diagonalWindow F = {1} := by
  ext g
  constructor
  · rcases g with ⟨g,x,rfl⟩
    intro h
    have hx := diagonal_isolation x (fun w => h.1 w (by simp)) h.2
    apply Subtype.ext
    change diagonalPGL F x = 1
    rw [hx,map_one]
  rintro rfl
  exact diagonalWindow_one F

theorem diagonal_discrete : DiscreteTopology (diagonalPGL F).range := by
  letI : Fact (∀ w : FinitePlace F, IsOpen (unitAt w)) := ⟨integralPGL_open⟩
  letI : IsTopologicalGroup (FinitePGL F) := inferInstance
  apply discreteTopology_of_isOpen_singleton_one
  rw [← diagonal_singleton]
  exact (diagonalWindow_open F).preimage continuous_subtype_val

end QuadraticTwists.Hilbert.Hecke
