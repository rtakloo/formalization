import Manin.UnitaryDyadicRootWeightIndependence
import Manin.UnitaryFiniteAbelianEigenbasis
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Polynomial.Basic
import Manin.UnitaryComplexRegular
import Manin.UnitaryDyadicRootDetection

/-! Provisional A215, §29 v1 lines 6793–6803. This supplies the finite-field root-weight dimension
step from actual representation and torus conjugation laws. The identification
of those laws for the integral split group and a simple right-regular
constituent remains an independent application input. -/

namespace Manin

open scoped Classical

variable {G : Type} [Group G] [Fintype G]

/-- A nonzero space in the normal-subgroup projector kernel cannot carry a
trivial right action of the whole subgroup. This derives root detection's
nontriviality premise from the actual projector orientation. -/
theorem unitary_kernel_nontrivial_right_regular
    (H : Subgroup G) (W : Submodule ℂ (G → ℂ))
    (hne : W ≠ ⊥)
    (hker : W ≤ LinearMap.ker (unitaryComplexProjectionLinear H)) :
    ∃ h : H, ∃ ψ : G → ℂ, ψ ∈ W ∧
      TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) (h : G) ψ ≠ ψ := by
  classical
  have hψ : ∃ ψ : G → ℂ, ψ ∈ W ∧ ψ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne ((Submodule.eq_bot_iff W).mpr (fun ψ hψ => h ψ hψ))
  obtain ⟨ψ, hψW, hψne⟩ := hψ
  by_contra h
  push_neg at h
  have hpoint (t : H) (x : G) : ψ (x * (t : G)⁻¹) = ψ x := by
    have ht := h (t⁻¹) ψ hψW
    have hx := congrFun ht x
    simpa [TannakaDuality.FiniteGroup.rightRegular_apply] using hx
  have hproj (x : G) : unitaryComplexRightProjection H ψ x = ψ x := by
    simp [unitaryComplexRightProjection, hpoint]
  have hzero : ψ = 0 := by
    funext x
    have hx := congrFun (LinearMap.mem_ker.mp (hker hψW)) x
    change unitaryComplexRightProjection H ψ x = 0 at hx
    rwa [hproj] at hx
  exact hψne hzero

/-- A nontrivial additive-root action and square-scaling torus conjugation
force dimension at least half the nonzero residue-field order. The root and
torus actions are genuine linear representations on the same complex space.
The displayed conjugation orientation is the one used by the weight proof. -/
theorem unitary_root_irrep_dimension_of_torus_action
    {F V : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq Fˣ]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (root : Multiplicative F →* Module.End ℂ V)
    (torus : Fˣ →* Module.End ℂ V)
    (hroot : ∃ u : F, root (Multiplicative.ofAdd u) ≠ 1)
    (hconj : ∀ (t : Fˣ) (u : F) (v : V),
      root (Multiplicative.ofAdd u) (torus t v) =
        torus t (root (Multiplicative.ofAdd ((t ^ (2 : ℕ)).val * u)) v)) :
    Fintype.card F - 1 ≤ 2 * Module.finrank ℂ V := by
  classical
  obtain ⟨lam, v, hv, heigen, a, ha⟩ :=
    unitary_finite_abelian_nontrivial_joint_weight root
      ⟨Multiplicative.ofAdd (Classical.choose hroot),
        Classical.choose_spec hroot⟩
  let χ : F → ℂ := fun u => lam (Multiplicative.ofAdd u)
  have hadd (u w : F) : χ (u + w) = χ u * χ w := by
    apply smul_left_injective ℂ hv
    calc
      χ (u + w) • v = root (Multiplicative.ofAdd (u + w)) v :=
        (heigen _).symm
      _ = root (Multiplicative.ofAdd u) (root (Multiplicative.ofAdd w) v) := by
        rw [ofAdd_add, map_mul]
        rfl
      _ = (χ u * χ w) • v := by
        rw [heigen, map_smul, heigen, smul_smul]
        rw [mul_comm]
  have hzero : χ 0 = 1 := by
    apply smul_left_injective ℂ hv
    calc
      χ 0 • v = root (Multiplicative.ofAdd 0) v := (heigen _).symm
      _ = (1 : ℂ) • v := by simp
  have hnontrivial : ∃ u : F, χ u ≠ 1 := by
    refine ⟨Multiplicative.toAdd a, ?_⟩
    simpa [χ] using ha
  let orbit : Finset (F → ℂ) := (Finset.univ : Finset Fˣ).image
    (fun t : Fˣ => fun x : F => χ ((t ^ (2 : ℕ)).val * x))
  let rep (w : orbit) : Fˣ :=
    Classical.choose (Finset.mem_image.mp w.2)
  have hrep (w : orbit) :
      (fun x : F => χ (((rep w) ^ (2 : ℕ)).val * x)) = w.1 :=
    (Classical.choose_spec (Finset.mem_image.mp w.2)).2
  let vector : (F → ℂ) → V := fun w =>
    if hw : w ∈ orbit then torus (rep ⟨w, hw⟩) v else 0
  have hvect (w : orbit) : vector w.1 ≠ 0 := by
    dsimp [vector]
    rw [dif_pos w.2]
    intro hz
    have hleft : torus ((rep w)⁻¹) (torus (rep w) v) = v := by
      calc
        _ = (torus ((rep w)⁻¹) * torus (rep w)) v := rfl
        _ = torus ((rep w)⁻¹ * rep w) v := by rw [map_mul]
        _ = v := by simp
    apply hv
    rw [hz, map_zero] at hleft
    exact hleft.symm
  have heigenOrbit (w : orbit) (u : F) :
      root (Multiplicative.ofAdd u) (vector w.1) =
        w.1 u • vector w.1 := by
    dsimp [vector]
    rw [dif_pos w.2]
    have ht := hconj (rep w) u v
    rw [heigen] at ht
    rw [map_smul] at ht
    have hw := congrFun (hrep w) u
    rw [← hw]
    exact ht
  exact unitary_mul_character_root_dimension χ hadd hzero hnontrivial
    (fun u => root (Multiplicative.ofAdd u)) vector hvect heigenOrbit

set_option maxHeartbeats 1000000 in
/-- A nonzero right-regular space in the projector kernel detects one root
through generation of `H` by normal root conjugates. The supplied linear
equivalence and compatibility law identify the group representation with
the actual right-regular action on this space. -/
theorem unitary_kernel_root_detected
    {Root V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) (R : Root → Subgroup G)
    (hgen : H ≤ Subgroup.closure (unitaryRootConjugates R))
    (W : Submodule ℂ (G → ℂ)) (hne : W ≠ ⊥)
    (hker : W ≤ LinearMap.ker (unitaryComplexProjectionLinear H))
    (ρ : G →* Module.End ℂ V) (e : V ≃ₗ[ℂ] W)
    (hcompat : ∀ g v,
      (e (ρ g v)).1 =
        TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) g (e v).1) :
    ∃ (α : Root) (x : G), x ∈ R α ∧ ρ x ≠ 1 := by
  have hnontrivial : ¬ H ≤ ρ.ker := by
    intro htrivial
    obtain ⟨h, ψ, hψ, hmove⟩ :=
      unitary_kernel_nontrivial_right_regular H W hne hker
    let v : V := e.symm ⟨ψ, hψ⟩
    have hh : ρ (h : G) = 1 := htrivial h.2
    have hc := hcompat (h : G) v
    rw [hh] at hc
    have heq : (e v).1 = ψ :=
      congrArg Subtype.val (e.apply_symm_apply ⟨ψ, hψ⟩)
    apply hmove
    simpa [heq] using hc.symm
  have hnontrivialUnits : ¬ H ≤ ρ.toHomUnits.ker := by
    simpa only [MonoidHom.ker_toHomUnits] using hnontrivial
  obtain ⟨α, x, hx, hunit⟩ :=
    unitary_root_detected_of_nontrivial_normal_action
      ρ.toHomUnits H R hgen hnontrivialUnits
  refine ⟨α, x, hx, ?_⟩
  intro hρ
  apply hunit
  apply Units.ext
  simpa [MonoidHom.coe_toHomUnits] using hρ

/-- A finite split-root model whose root groups normally generate `H`
forces every nonzero represented subspace of `ker(P_H)` to have the expected
dimension. The root embeddings, square torus conjugation, and comparison
with the right-regular action are explicit geometric inputs. -/
theorem unitary_kernel_irrep_dimension_of_split_roots
    {F Root V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Fˣ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (H : Subgroup G) (R : Root → Subgroup G)
    (hgen : H ≤ Subgroup.closure (unitaryRootConjugates R))
    (rootMap : Root → Multiplicative F →* G)
    (torusMap : Root → Fˣ →* G)
    (hcover : ∀ (α : Root) (x : G), x ∈ R α →
      ∃ u : F, rootMap α (Multiplicative.ofAdd u) = x)
    (hsquareConj : ∀ (α : Root) (t : Fˣ) (u : F),
      rootMap α (Multiplicative.ofAdd u) * torusMap α t =
        torusMap α t *
          rootMap α (Multiplicative.ofAdd ((t ^ (2 : ℕ)).val * u)))
    (W : Submodule ℂ (G → ℂ)) (hne : W ≠ ⊥)
    (hker : W ≤ LinearMap.ker (unitaryComplexProjectionLinear H))
    (ρ : G →* Module.End ℂ V) (e : V ≃ₗ[ℂ] W)
    (hcompat : ∀ g v,
      (e (ρ g v)).1 =
        TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) g (e v).1) :
    Fintype.card F - 1 ≤ 2 * Module.finrank ℂ V := by
  obtain ⟨α, x, hx, hρx⟩ :=
    unitary_kernel_root_detected H R hgen W hne hker ρ e hcompat
  obtain ⟨u, hu⟩ := hcover α x hx
  have hroot : ∃ u : F,
      (ρ.comp (rootMap α)) (Multiplicative.ofAdd u) ≠ 1 := by
    refine ⟨u, ?_⟩
    simpa [MonoidHom.comp_apply, hu] using hρx
  have hconj (t : Fˣ) (u : F) (v : V) :
      (ρ.comp (rootMap α)) (Multiplicative.ofAdd u)
        ((ρ.comp (torusMap α)) t v) =
      (ρ.comp (torusMap α)) t
        ((ρ.comp (rootMap α))
          (Multiplicative.ofAdd ((t ^ (2 : ℕ)).val * u)) v) := by
    have hg := congrArg (fun g : G => ρ g v) (hsquareConj α t u)
    simpa [map_mul, MonoidHom.comp_apply, Module.End.mul_apply] using hg
  exact unitary_root_irrep_dimension_of_torus_action
    (ρ.comp (rootMap α)) (ρ.comp (torusMap α)) hroot hconj

/-- The underlying complex subspace of a right-regular group-algebra
submodule. -/
noncomputable def unitaryRightRegularSubspace
    (S : Submodule (MonoidAlgebra ℂ G)
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModule) :
    Submodule ℂ (G → ℂ) :=
  S.restrictScalars ℂ

/-- Restricting scalars leaves the underlying vectors and dimension of a
right-regular constituent unchanged. -/
noncomputable def unitaryRightRegularSubspaceEquiv
    (S : Submodule (MonoidAlgebra ℂ G)
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModule) :
    S ≃ₗ[ℂ] unitaryRightRegularSubspace S :=
  LinearEquiv.refl ℂ S

omit [Fintype G] in
/-- The canonical group-algebra action on a constituent is exactly the
restricted right-regular action, with no additional representation premise. -/
theorem unitary_right_regular_subspace_action
    (S : Submodule (MonoidAlgebra ℂ G)
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModule)
    (g : G) (v : S) :
    ((unitaryRightRegularSubspaceEquiv S)
      ((Representation.ofModule' (k := ℂ) (G := G) S) g v)).1 =
    TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) g
      ((unitaryRightRegularSubspaceEquiv S) v).1 := by
  change ((MonoidAlgebra.of ℂ G g) • v).1 =
    TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) g v.1
  exact (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModuleEquiv_symm_map_rho
    g v.1 |>.symm

set_option maxHeartbeats 1000000 in
/-- Every simple constituent of the actual complex right-regular module
inside `ker(P_H)` satisfies the finite-field root dimension lower bound.
Only the split root embeddings, normal generation, and torus square
conjugation law remain independent geometric inputs. -/
theorem unitary_simple_kernel_dimension_of_split_roots
    {F Root : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Fˣ]
    (H : Subgroup G) (R : Root → Subgroup G)
    (hgen : H ≤ Subgroup.closure (unitaryRootConjugates R))
    (rootMap : Root → Multiplicative F →* G)
    (torusMap : Root → Fˣ →* G)
    (hcover : ∀ (α : Root) (x : G), x ∈ R α →
      ∃ u : F, rootMap α (Multiplicative.ofAdd u) = x)
    (hsquareConj : ∀ (α : Root) (t : Fˣ) (u : F),
      rootMap α (Multiplicative.ofAdd u) * torusMap α t =
        torusMap α t *
          rootMap α (Multiplicative.ofAdd ((t ^ (2 : ℕ)).val * u)))
    (S : Submodule (MonoidAlgebra ℂ G)
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModule)
    (hS : IsSimpleModule (MonoidAlgebra ℂ G) S)
    (hker : ∀ ψ, ψ ∈ S →
      unitaryComplexRightProjection H
        ((TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModuleEquiv ψ) = 0) :
    Fintype.card F - 1 ≤ 2 * Module.finrank ℂ S := by
  let W := unitaryRightRegularSubspace S
  have hneS : S ≠ ⊥ := (isSimpleModule_iff_isAtom.mp hS).1
  have hneW : W ≠ ⊥ := by
    intro hbot
    apply hneS
    apply (Submodule.eq_bot_iff S).mpr
    intro ψ hψ
    have hw : (ψ : G → ℂ) ∈ W := hψ
    have hz : (ψ : G → ℂ) ∈ (⊥ : Submodule ℂ (G → ℂ)) := hbot ▸ hw
    simpa using hz
  have hkerW : W ≤ LinearMap.ker (unitaryComplexProjectionLinear H) := by
    intro ψ hψ
    apply LinearMap.mem_ker.mpr
    exact hker ψ hψ
  let ρS : G →* Module.End ℂ S :=
    Representation.ofModule' (k := ℂ) (G := G) S
  let eS : S ≃ₗ[ℂ] W := unitaryRightRegularSubspaceEquiv S
  letI : FiniteDimensional ℂ S :=
    FiniteDimensional.of_injective eS.toLinearMap eS.injective
  have hcompatS : ∀ (g : G) (v : S),
      (eS (ρS g v)).1 =
        TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) g (eS v).1 :=
    unitary_right_regular_subspace_action S
  exact unitary_kernel_irrep_dimension_of_split_roots (F := F) (Root := Root) (V := S)
    H R hgen rootMap torusMap hcover hsquareConj W hneW hkerW ρS eS hcompatS

/-- The exact minimum-simple-dimension premise expected by A213, with an
explicit numerical choice `2D ≤ |F|-1`. The conclusion is uniform over all
simple right-regular constituents contained in the projector kernel. -/
theorem unitary_kernel_simple_min_dimension_of_split_roots
    {F Root : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidableEq Fˣ]
    (H : Subgroup G) (R : Root → Subgroup G)
    (hgen : H ≤ Subgroup.closure (unitaryRootConjugates R))
    (rootMap : Root → Multiplicative F →* G)
    (torusMap : Root → Fˣ →* G)
    (hcover : ∀ (α : Root) (x : G), x ∈ R α →
      ∃ u : F, rootMap α (Multiplicative.ofAdd u) = x)
    (hsquareConj : ∀ (α : Root) (t : Fˣ) (u : F),
      rootMap α (Multiplicative.ofAdd u) * torusMap α t =
        torusMap α t *
          rootMap α (Multiplicative.ofAdd ((t ^ (2 : ℕ)).val * u)))
    (D : ℕ) (hD : 2 * D ≤ Fintype.card F - 1) :
    ∀ S : Submodule (MonoidAlgebra ℂ G)
        (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModule,
      IsSimpleModule (MonoidAlgebra ℂ G) S →
      (∀ ψ, ψ ∈ S →
        unitaryComplexRightProjection H
          ((TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModuleEquiv ψ) = 0) →
      D ≤ Module.finrank ℂ S := by
  intro S hS hker
  have hdim := unitary_simple_kernel_dimension_of_split_roots
    H R hgen rootMap torusMap hcover hsquareConj S hS hker
  omega

end Manin
