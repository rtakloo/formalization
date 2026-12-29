import HilbertSphericalAt

/-! §24, v1 lines 5504–5515. All determinant shells are bi-invariant
under the integral projective subgroup. The same scaling witness works
after either multiplication, without any primitivity requirement. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix

def PGLBiInvariant {G : Type} [Group G] (U : Subgroup G) (f : G → ℂ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ g, f (a*g*b) = f g

theorem integral_entries_mul {K : Type} [NormedField K] [IsUltrametricDist K]
    {a b : LocalMat K} (ha : ∀ i j, ‖a i j‖ ≤ 1) (hb : ∀ i j, ‖b i j‖ ≤ 1) :
    ∀ i j, ‖(a*b) i j‖ ≤ 1 := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact mul_le_one₀ (ha i 0) (norm_nonneg _) (hb 0 j)
  rw [norm_mul]
  exact mul_le_one₀ (ha i 1) (norm_nonneg _) (hb 1 j)

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w

theorem integral_shell_mul (r : ℕ) {a b : (LocalMat K)ˣ}
    (ha : a ∈ integralUnits K) (hb : b ∈ integralUnits K)
    {g : (LocalMat K)ˣ} (hg : integralMatrix w g.val r) :
    integralMatrix w (a*g*b).val r := by
  obtain ⟨s,hs,he⟩ := hg
  refine ⟨s,?_,?_⟩
  · rw [Units.val_mul,Units.val_mul,det_mul,det_mul,norm_mul,norm_mul,ha.2,hb.2,
      one_mul,mul_one]
    exact hs
  change ∀ i j, ‖(s • (a.val * g.val * b.val)) i j‖ ≤ 1
  rw [← Matrix.smul_mul,← Matrix.mul_smul]
  exact integral_entries_mul (integral_entries_mul ha.1 he) hb.1

theorem integral_shell_iff (r : ℕ) {a b : (LocalMat K)ˣ}
    (ha : a ∈ integralUnits K) (hb : b ∈ integralUnits K) (g : (LocalMat K)ˣ) :
    integralMatrix w (a*g*b).val r ↔ integralMatrix w g.val r := by
  refine ⟨fun h => ?_,integral_shell_mul w r ha hb⟩
  have he := integral_shell_mul w r ((integralUnits K).inv_mem ha)
    ((integralUnits K).inv_mem hb) h
  simpa [mul_assoc] using he

theorem shell_class (r : ℕ) (a : (LocalMat K)ˣ) :
    pglShell w r (localClass a) = sphericalMatrix w r a.val := by
  have h := pgl_shell_lift w r (unitDet a)
  rw [pglAt_lift,detUnit_unitDet] at h
  exact h

theorem pglShell_invariant (r : ℕ) :
    PGLBiInvariant (integralPGL K) (pglShell w r) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ g
  obtain ⟨c,rfl⟩ := QuotientGroup.mk_surjective g
  change pglShell w r (localClass a * localClass c * localClass b) = pglShell w r (localClass c)
  rw [← map_mul,← map_mul,shell_class,shell_class,sphericalMatrix,sphericalMatrix,
    integral_shell_iff w r ha hb c]

end QuadraticTwists.Hilbert.Hecke
