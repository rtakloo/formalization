import HilbertLocalQuotient

/-! §24. Identify the scalar quotient of nonsingular matrices with
the topological group quotient. The construction works for any
presentation of the scalar relation on the determinant-open subtype. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Topology

abbrev DetOpen (K : Type) [Field K] := {g : LocalMat K // g.det ≠ 0}

variable {K : Type} [Field K]

def detUnit (g : DetOpen K) : (LocalMat K)ˣ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero g.val g.property

def unitDet (g : (LocalMat K)ˣ) : DetOpen K := ⟨g.val,local_det_ne g⟩

theorem detUnit_val (g : DetOpen K) : (detUnit g).val = g.val := rfl

theorem detUnit_unitDet (g : (LocalMat K)ˣ) : detUnit (unitDet g) = g :=
  Units.ext rfl

variable (S : Setoid (DetOpen K))
    (hS : ∀ g h : DetOpen K, S.r g h ↔ ∃ a : Kˣ, a.val • g.val = h.val)

def localPGLEquiv : Quotient S ≃ LocalPGL K where
  toFun := Quotient.lift (fun g => localClass (detUnit g)) (by
    intro g h he
    exact (local_class_iff _ _).mpr ((hS g h).mp he))
  invFun := Quotient.lift (fun g => Quotient.mk S (unitDet g)) (by
    intro g h he
    apply Quotient.sound
    exact (hS _ _).mpr ((local_class_iff g h).mp (Quotient.sound he)))
  left_inv := by
    intro x
    obtain ⟨g,rfl⟩ := Quotient.mk_surjective x
    rfl
  right_inv := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    change localClass (detUnit (unitDet g)) = localClass g
    rw [detUnit_unitDet]

variable [TopologicalSpace K] [IsTopologicalRing K] [HasContinuousInv₀ K]

theorem detUnit_cont : Continuous (detUnit (K := K)) := by
  apply Units.continuous_iff.mpr
  refine ⟨continuous_subtype_val,?_⟩
  simp only [Matrix.coe_units_inv,detUnit_val]
  apply continuous_iff_continuousAt.mpr
  intro g
  have hc : ContinuousAt Ring.inverse g.val.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ g.property
  exact (continuousAt_matrix_inv g.val hc).comp continuous_subtype_val.continuousAt

def localPGLHomeo : Quotient S ≃ₜ LocalPGL K where
  toEquiv := localPGLEquiv S hS
  continuous_toFun := by
    apply (isQuotientMap_quotient_mk' (s := S)).continuous_iff.mpr
    exact (QuotientGroup.isQuotientMap_mk (localScalars K)).continuous.comp detUnit_cont
  continuous_invFun := by
    apply (QuotientGroup.isQuotientMap_mk (localScalars K)).continuous_iff.mpr
    have hc : Continuous (unitDet (K := K)) :=
      Units.continuous_val.subtype_mk _
    exact (continuous_quotient_mk' (s := S)).comp hc

theorem localPGLHomeo_mk (g : DetOpen K) :
    localPGLHomeo S hS (Quotient.mk S g) = localClass (detUnit g) := rfl

theorem localPGLHomeo_mul (g h : DetOpen K) :
    localPGLHomeo S hS (Quotient.mk S ⟨g.val * h.val, by
      rw [Matrix.det_mul]; exact mul_ne_zero g.property h.property⟩) =
      localPGLHomeo S hS (Quotient.mk S g) * localPGLHomeo S hS (Quotient.mk S h) := by
  rw [localPGLHomeo_mk,localPGLHomeo_mk,localPGLHomeo_mk]
  refine Eq.trans ?_ (map_mul localClass (detUnit g) (detUnit h))
  exact congrArg localClass (Units.ext rfl)

end QuadraticTwists.Hilbert.Hecke
