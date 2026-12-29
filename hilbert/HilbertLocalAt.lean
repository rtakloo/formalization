import HilbertIntegralUnits
import HilbertProjectiveMatrix
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! §24. Identify the projective classes used by the finite tests with
the corresponding quotient groups. Multiplication on representatives
also transports any multiplicative model homeomorphism. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w

def pglAtHomeo : ProjectiveAt w ≃ₜ LocalPGL K :=
  localPGLHomeo (scalarRel w) (fun _ _ => Iff.rfl)

theorem pglAt_lift (m : InvertibleAt w) :
    pglAtHomeo w (projAt w m) = localClass (detUnit m) := rfl

theorem pglAt_mul (m n : InvertibleAt w) :
    pglAtHomeo w (projAt w ⟨m.val*n.val,by
      rw [Matrix.det_mul]; exact mul_ne_zero m.property n.property⟩) =
      pglAtHomeo w (projAt w m) * pglAtHomeo w (projAt w n) :=
  localPGLHomeo_mul (scalarRel w) (fun _ _ => Iff.rfl) m n

theorem pglAt_surj (x : LocalPGL K) : ∃ m : InvertibleAt w, pglAtHomeo w (projAt w m) = x := by
  obtain ⟨y,rfl⟩ := (pglAtHomeo w).surjective x
  obtain ⟨m,rfl⟩ := Quotient.mk_surjective y
  exact ⟨m,rfl⟩

def pglModelEquiv {H : Type} [Group H] [TopologicalSpace H] (e : ProjectiveAt w ≃ₜ H)
    (hm : ∀ m n : InvertibleAt w, e (projAt w ⟨m.val*n.val,by
      rw [Matrix.det_mul]; exact mul_ne_zero m.property n.property⟩) =
      e (projAt w m) * e (projAt w n)) : LocalPGL K ≃ₜ* H where
  toHomeomorph := (pglAtHomeo w).symm.trans e
  map_mul' := by
    intro x y
    obtain ⟨m,rfl⟩ := pglAt_surj w x
    obtain ⟨n,rfl⟩ := pglAt_surj w y
    simp only [Homeomorph.trans_apply, ← pglAt_mul, Homeomorph.symm_apply_apply]
    exact hm m n

end QuadraticTwists.Hilbert.Hecke
