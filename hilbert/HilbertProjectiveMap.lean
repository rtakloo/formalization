import HilbertLocalLift
import HilbertRationalBruhat

/-! §24. A field embedding induces an injection on projective matrix
groups. Scalar descent needs only the (0,0) entry of a scalar matrix. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
variable {F K : Type} [Field F] [Field K] (φ : F →+* K)

def mapUnits₂ : (LocalMat F)ˣ →* (LocalMat K)ˣ := Units.map φ.mapMatrix.toMonoidHom

theorem mapUnits₂_val (a : (LocalMat F)ˣ) : (mapUnits₂ φ a).val = φ.mapMatrix a.val := rfl

theorem mapUnits₂_scalar (a : (LocalMat F)ˣ) :
    mapUnits₂ φ a ∈ localScalars K ↔ a ∈ localScalars F := by
  constructor
  · rintro ⟨b,hb⟩
    have he (i j : Fin 2) : φ (a.val i j) = b.val * (1 : LocalMat K) i j :=
      congrArg (fun M : LocalMat K => M i j) hb
    have h0 : φ (a.val 0 0) = b.val := by simpa using he 0 0
    have hn : a.val 0 0 ≠ 0 := (map_ne_zero φ).mp (h0.symm ▸ b.ne_zero)
    refine ⟨Units.mk0 _ hn,?_⟩
    ext i j
    apply φ.injective
    change φ (a.val i j) = φ (a.val 0 0 * (1 : LocalMat F) i j)
    rw [he,map_mul,h0]
    simp [Matrix.one_apply,apply_ite φ]
  rintro ⟨b,hb⟩
  refine ⟨Units.map φ.toMonoidHom b,?_⟩
  ext i j
  change φ (a.val i j) = φ b.val * (1 : LocalMat K) i j
  rw [hb,Matrix.smul_apply,smul_eq_mul,map_mul]
  simp [Matrix.one_apply,apply_ite φ]

def pglMap : LocalPGL F →* LocalPGL K :=
  QuotientGroup.lift (localScalars F) (localClass.comp (mapUnits₂ φ)) (by
    intro a ha
    exact (QuotientGroup.eq_one_iff (N:=localScalars K) _).mpr ((mapUnits₂_scalar φ a).mpr ha))

theorem pglMap_lift (a : (LocalMat F)ˣ) :
    pglMap φ (localClass a) = localClass (mapUnits₂ φ a) := rfl

theorem pglMap_injective : Function.Injective (pglMap φ) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  exact (QuotientGroup.eq_one_iff (N:=localScalars F) a).mpr ((mapUnits₂_scalar φ a).mp
    ((QuotientGroup.eq_one_iff (N:=localScalars K) (mapUnits₂ φ a)).mp hx))

def rationalEquiv (F : Type) [Field F] : RationalPGL F ≃ LocalPGL F :=
  localPGLEquiv (rationalRel F) (fun _ _ => Iff.rfl)

theorem rational_lift (m : GLRep F) :
    rationalEquiv F (Quotient.mk (rationalRel F) m) = localClass (detUnit m) := rfl

theorem rational_countable (F : Type) [Field F] [Countable F] : Countable (LocalPGL F) := by
  letI : Countable (LocalMat F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  exact (rationalEquiv F).surjective.countable

end QuadraticTwists.Hilbert.Hecke
