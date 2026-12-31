import Mathlib.Algebra.Exact
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Group.Prod

/-! §7, equation (torjac). The chosen section of the boundary lattice
gives the two dual coordinates in the order (pr, V_D). The construction
applies both to integer-valued and to real-valued additive functionals. -/

namespace Manin

variable (R : Type*) [CommRing R] {M N P : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- Precomposition on additive functionals is linear over the target ring. -/
noncomputable def torusPrDual (f : M →+ N) : (N →+ R) →ₗ[R] (M →+ R) where
  toFun φ := φ.comp f
  map_add' _ _ := AddMonoidHom.ext fun _ => rfl
  map_smul' _ _ := AddMonoidHom.ext fun _ => rfl

@[simp]
theorem torusPrDual_apply (f : M →+ N) (φ : N →+ R) (m : M) :
    torusPrDual R f φ m = φ (f m) := rfl

variable (f : M →+ N) (g : N →+ P) (s : P →+ N)
    (h : Function.Exact f g) (hf : Function.Injective f) (hs : ∀ p, g (s p) = p)

/-- Before dualizing, the integral coordinates are the section and
the inclusion, in that order. -/
noncomputable def torusPrCoords : P × M ≃+ N := by
  refine AddEquiv.ofBijective (s.coprod f) ⟨?_, ?_⟩
  · rintro ⟨p, m⟩ ⟨p', m'⟩ he
    change s p + f m = s p' + f m' at he
    have hp := congrArg g he
    simp only [map_add, hs, h.apply_apply_eq_zero, add_zero] at hp
    subst p'
    exact Prod.ext rfl (hf (add_left_cancel he))
  · intro n
    have hg : g (n - s (g n)) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨m, hm⟩ := (h _).mp hg
    refine ⟨(g n, m), ?_⟩
    change s (g n) + f m = n
    rw [hm, add_comm, sub_add_cancel]

@[simp]
theorem torusPrCoords_apply (p : P) (m : M) :
    torusPrCoords f g s h hf hs (p, m) = s p + f m := rfl

/-- Restriction to the section and to the inclusion. -/
noncomputable def torusPr : (N →+ R) ≃ₗ[R] (P →+ R) × (M →+ R) where
  toLinearMap := (torusPrDual R s).prod (torusPrDual R f)
  invFun z := (z.1.coprod z.2).comp (torusPrCoords f g s h hf hs).symm.toAddMonoidHom
  left_inv φ := by
    let e := torusPrCoords f g s h hf hs
    apply AddMonoidHom.ext
    intro n
    change φ (s (e.symm n).1) + φ (f (e.symm n).2) = φ n
    rw [← map_add]
    exact congrArg φ (e.apply_symm_apply n)
  right_inv z := by
    let e := torusPrCoords f g s h hf hs
    apply Prod.ext
    · apply AddMonoidHom.ext
      intro p
      have hp : e.symm (s p) = (p, 0) := by
        apply e.injective
        rw [e.apply_symm_apply]
        change s p = s p + f 0
        rw [map_zero, add_zero]
      change z.1 (e.symm (s p)).1 + z.2 (e.symm (s p)).2 = z.1 p
      rw [hp]
      exact (congrArg (z.1 p + ·) (map_zero z.2)).trans (add_zero _)
    · apply AddMonoidHom.ext
      intro m
      have hm : e.symm (f m) = (0, m) := by
        apply e.injective
        rw [e.apply_symm_apply]
        change f m = s 0 + f m
        rw [map_zero, zero_add]
      change z.1 (e.symm (f m)).1 + z.2 (e.symm (f m)).2 = z.2 m
      rw [hm]
      exact (congrArg (· + z.2 m) (map_zero z.1)).trans (zero_add _)

@[simp]
theorem torusPr_fst (φ : N →+ R) (p : P) :
    (torusPr R f g s h hf hs φ).1 p = φ (s p) := rfl

@[simp]
theorem torusPr_snd (φ : N →+ R) (m : M) :
    (torusPr R f g s h hf hs φ).2 m = φ (f m) := rfl

theorem torusPr_symm_apply (z : (P →+ R) × (M →+ R)) (n : N) :
    (torusPr R f g s h hf hs).symm z n =
      z.1 ((torusPrCoords f g s h hf hs).symm n).1 +
      z.2 ((torusPrCoords f g s h hf hs).symm n).2 := rfl

@[simp]
theorem torusPr_reconstruct (z : (P →+ R) × (M →+ R)) (p : P) (m : M) :
    (torusPr R f g s h hf hs).symm z (s p + f m) = z.1 p + z.2 m := by
  rw [torusPr_symm_apply, ← torusPrCoords_apply f g s h hf hs p m,
    AddEquiv.symm_apply_apply]

include h hs in
theorem torusPr_ker :
    LinearMap.ker (torusPrDual R f) = LinearMap.range (torusPrDual R g) := by
  apply Submodule.ext
  intro φ
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hφ
    refine ⟨φ.comp s, AddMonoidHom.ext fun n => ?_⟩
    obtain ⟨m, hm⟩ := (h (n - s (g n))).mp (by rw [map_sub, hs, sub_self])
    have hz : φ (f m) = 0 := DFunLike.congr_fun hφ m
    rw [hm, map_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  · rintro ⟨ψ, rfl⟩
    apply AddMonoidHom.ext
    intro m
    change ψ (g (f m)) = 0
    rw [h.apply_apply_eq_zero, map_zero]

include h hs in
theorem torusPr_ker_reconstruct (φ : N →+ R) (hφ : φ ∈ LinearMap.ker (torusPrDual R f)) :
    torusPrDual R g (torusPrDual R s φ) = φ := by
  rw [torusPr_ker R f g s h hs] at hφ
  obtain ⟨ψ, rfl⟩ := hφ
  apply AddMonoidHom.ext
  intro n
  change ψ (g (s (g n))) = ψ (g n)
  rw [hs]

end Manin
