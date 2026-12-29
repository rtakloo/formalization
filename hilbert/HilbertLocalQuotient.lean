import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Quotient

/-! §24. The local projective group as a quotient of matrix units by
the subgroup of nonzero scalar matrices, following the real case. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Topology

abbrev LocalMat (K : Type) := Matrix (Fin 2) (Fin 2) K

variable {K : Type} [Field K]
local notation "M" => LocalMat K

theorem local_det_ne (g : Mˣ) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

def localScalars (K : Type) [Field K] : Subgroup (LocalMat K)ˣ where
  carrier := {g | ∃ a : Kˣ, g.val = a.val • (1 : (LocalMat K))}
  one_mem' := ⟨1,by simp⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b, by rw [Units.val_mul,ha,hb,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,Units.val_mul,mul_smul]⟩
  inv_mem' := by
    rintro g ⟨a,ha⟩
    refine ⟨a⁻¹,?_⟩
    have he := g.val_inv
    rw [ha, Matrix.smul_mul, one_mul] at he
    rw [← he, Units.val_inv_eq_inv_val, inv_smul_smul₀ a.ne_zero]
    rfl

instance localScalars_normal : (localScalars K).Normal where
  conj_mem := by
    rintro g ⟨a,ha⟩ h
    exact ⟨a,by rw [Units.val_mul,Units.val_mul,ha,Matrix.mul_smul,
      Matrix.smul_mul,mul_one,← Units.val_mul,mul_inv_cancel,Units.val_one]⟩

abbrev LocalPGL (K : Type) [Field K] := (LocalMat K)ˣ ⧸ (localScalars K)

def localClass : Mˣ →* (LocalPGL K) := QuotientGroup.mk' (localScalars K)

theorem local_class_scale {g h : Mˣ} (he : localClass g = localClass h) :
    ∃ a : Kˣ, h.val = a.val • g.val := by
  obtain ⟨a,ha⟩ := (QuotientGroup.eq (s := (localScalars K)) (a := g) (b := h)).mp he
  refine ⟨a,?_⟩
  have eq := congrArg (fun z : M => g.val * z) ha
  dsimp only at eq
  rw [← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul, Matrix.mul_smul, mul_one] at eq
  exact eq


theorem local_class_iff (g h : Mˣ) :
    localClass g = localClass h ↔ ∃ a : Kˣ, a.val • g.val = h.val := by
  constructor
  · intro he
    obtain ⟨a,ha⟩ := local_class_scale he
    exact ⟨a,ha.symm⟩
  rintro ⟨a,ha⟩
  apply (QuotientGroup.eq (s := localScalars K) (a := g) (b := h)).mpr
  exact ⟨a,by rw [Units.val_mul, ← ha, Matrix.mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩

variable [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
theorem local_scalars_closed : IsClosed ((localScalars K) : Set Mˣ) := by
  have he : ((localScalars K) : Set Mˣ) =
      {g : Mˣ | g.val = (g.val 0 0) • (1 : M)} := by
    ext g
    constructor
    · rintro ⟨a,ha⟩
      change g.val = _
      simp [ha]
    · intro h
      change g.val = g.val 0 0 • (1 : M) at h
      have hn : g.val 0 0 ≠ 0 := by
        intro hz
        rw [hz,zero_smul] at h
        exact local_det_ne g (by rw [h, Matrix.det_zero]; infer_instance)
      exact ⟨Units.mk0 _ hn,h⟩
  rw [he]
  have hv : Continuous (fun g : Mˣ => g.val) := Units.continuous_val
  have hc : Continuous (fun g : Mˣ => g.val 0 0) :=
    (continuous_apply _).comp ((continuous_apply _).comp hv)
  exact isClosed_eq hv (hc.smul continuous_const)
theorem localPGLHausdorff : T2Space (LocalPGL K) := by
  letI := local_scalars_closed (K := K)
  infer_instance
theorem localPGLCompact [LocallyCompactSpace K] : LocallyCompactSpace (LocalPGL K) := by
  letI : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  letI : LocallyCompactSpace Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have h : IsClosed (Set.range (Units.embedProduct M)) := by
    have he : Set.range (Units.embedProduct M) =
        {p : M × Mᵐᵒᵖ | p.1 * p.2.unop = 1} ∩
        {p : M × Mᵐᵒᵖ | p.2.unop * p.1 = 1} := by
      ext p
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨u.val_inv,u.inv_val⟩
      · rintro ⟨h,h'⟩
        exact ⟨⟨p.1,p.2.unop,h,h'⟩, rfl⟩
    rw [he]
    exact (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const).inter
      (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const)
  have hh : IsClosedEmbedding (Units.embedProduct M) := ⟨Units.isEmbedding_embedProduct,h⟩
  letI := hh.locallyCompactSpace
  infer_instance
omit [T2Space K] in
theorem localPGLCountable [SecondCountableTopology K] : SecondCountableTopology (LocalPGL K) := by
  letI : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → K))
  letI : SecondCountableTopology Mᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology Mˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  infer_instance
end QuadraticTwists.Hilbert.Hecke
