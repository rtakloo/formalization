import Manin.UnitaryTopology
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! §7. The rational character evaluations on the adelic points of a torus
are geometric input. The idèle norm gives the logarithm, its descent through
the rational points and its pairing with archimedean cocharacters. The
compactness input concerns the quotient of the norm-one subgroup. -/

namespace Manin

open NumberField Multiplicative

variable {F : Type} [Field F] [NumberField F]
    {A G : Type*} [CommGroup A] [TopologicalSpace A] [CommGroup G]
    {M J : Type*} [AddCommGroup M]
    (ev : M → A →ₜ* NarrowIdele F)

/-- The real dual of the rational character lattice in the chosen integral basis. -/
noncomputable def unitaryTorusLogCoordinates (b : Basis J ℤ M) :
    (M →ₗ[ℤ] ℝ) ≃ₗ[ℝ] (J → ℝ) :=
  (b.constr ℝ).symm

/-- The negative logarithm of the module of each evaluated idèle. -/
noncomputable def unitaryTorusLog (b : Basis J ℤ M) :
    A →ₜ* Multiplicative (J → ℝ) where
  toFun a := ofAdd fun j ↦ -Real.log (unitaryNorm (ev (b j) a))
  map_one' := by
    apply toAdd.injective
    funext j
    change -Real.log (unitaryNormHom F (ev (b j) 1)) = 0
    rw [map_one, map_one, Real.log_one, neg_zero]
  map_mul' a a' := by
    apply toAdd.injective
    funext j
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply, map_mul, unitaryNorm_mul,
      Real.log_mul (unitaryNorm_pos _).ne' (unitaryNorm_pos _).ne', neg_add]
  continuous_toFun := by
    apply continuous_ofAdd.comp
    apply continuous_pi
    intro j
    exact (((unitaryNorm_continuous F).comp (map_continuous (ev (b j)))).log
      (fun a ↦ (unitaryNorm_pos (ev (b j) a)).ne')).neg

variable (b : Basis J ℤ M)
    (hadd : ∀ m n a, ev (m + n) a = ev m a * ev n a)

include hadd in
theorem unitary_torus_log_eval (a : A) (m : M) :
    (unitaryTorusLogCoordinates b).symm (unitaryTorusLog ev b a).toAdd m =
      -Real.log (unitaryNorm (ev m a)) := by
  let f : M → ℝ := fun n ↦ -Real.log (unitaryNorm (ev n a))
  have hf (n p : M) : f (n + p) = f n + f p := by
    dsimp only [f]
    rw [hadd, unitaryNorm_mul, Real.log_mul (unitaryNorm_pos _).ne' (unitaryNorm_pos _).ne',
      neg_add]
  let g : M →+ ℝ :=
    { toFun := f
      map_zero' := by
        have h := hf 0 0
        rw [zero_add] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      map_add' := hf }
  change b.constr ℝ (fun j ↦ g.toIntLinearMap (b j)) m = g.toIntLinearMap m
  have he := b.constr_self (M' := ℝ) ℝ g.toIntLinearMap
  exact LinearMap.congr_fun he m

/-- The adelic norm-one subgroup for the given rational characters. -/
noncomputable abbrev UnitaryTorusNormOne := (unitaryTorusLog ev b).toMonoidHom.ker

include hadd in
theorem unitary_torus_norm_one (a : A) :
    a ∈ UnitaryTorusNormOne ev b ↔ ∀ m, unitaryNorm (ev m a) = 1 := by
  constructor
  · intro ha m
    have h := unitary_torus_log_eval ev b hadd a m
    change unitaryTorusLog ev b a = 1 at ha
    rw [ha, toAdd_one, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero] at h
    exact Real.eq_one_of_pos_of_log_eq_zero (unitaryNorm_pos _) h
  · intro ha
    apply toAdd.injective
    funext j
    change -Real.log (unitaryNorm (ev (b j) a)) = 0
    rw [ha, Real.log_one, neg_zero]

variable (d : G →* A) (r : M → G →* Fˣ)
    (hd : ∀ m x, ev m (d x) = narrowDiagonal F (r m x))

include hd in
theorem unitary_torus_principal : d.range ≤ UnitaryTorusNormOne ev b := by
  rintro _ ⟨x, rfl⟩
  apply toAdd.injective
  funext j
  change -Real.log (unitaryNorm (ev (b j) (d x))) = 0
  rw [hd, unitaryNorm_principal, Real.log_one, neg_zero]

/-- The logarithm on the quotient by the image of the rational diagonal. -/
noncomputable def unitaryTorusClassLog (hd : ∀ m x, ev m (d x) = narrowDiagonal F (r m x)) :
    (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ) where
  toMonoidHom := QuotientGroup.lift _ (unitaryTorusLog ev b).toMonoidHom
    (unitary_torus_principal ev b d r hd)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk d.range).continuous_iff.mpr
    (map_continuous (unitaryTorusLog ev b))

theorem unitary_torus_class_log_mk (a : A) :
    unitaryTorusClassLog ev b d r hd (QuotientGroup.mk a) = unitaryTorusLog ev b a := rfl

include hadd in
theorem unitary_torus_class_eval (a : A) (m : M) :
    (unitaryTorusLogCoordinates b).symm
      (unitaryTorusClassLog ev b d r hd (QuotientGroup.mk a)).toAdd m =
      -Real.log (unitaryNorm (ev m a)) :=
  unitary_torus_log_eval ev b hadd a m

/-- LOYY §2A, before Definition 2.4. The compact space here is formed from
the adelic norm-one subgroup before passing to the full adelic quotient. -/
def UnitaryTorusLOYY (H : Subgroup A) (d : G →* A) : Prop :=
  CompactSpace (H ⧸ d.range.subgroupOf H)

theorem unitary_torus_kernel_compact (h : UnitaryTorusLOYY (UnitaryTorusNormOne ev b) d) :
    CompactSpace (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker := by
  let H := UnitaryTorusNormOne ev b
  let K := (unitaryTorusClassLog ev b d r hd).toMonoidHom.ker
  let q := QuotientGroup.mk' d.range
  let f : H →* K := (q.comp H.subtype).codRestrict K fun a ↦ a.property
  have hk : d.range.subgroupOf H ≤ f.ker := by
    intro x hx
    apply Subtype.ext
    exact (QuotientGroup.eq_one_iff x.val).mpr hx
  let g := QuotientGroup.lift _ f hk
  have hg : Continuous g := by
    apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk
      (fun a : H ↦ a.property)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective z.val
    have hm : a ∈ H := by
      change unitaryTorusClassLog ev b d r hd (QuotientGroup.mk a) = 1
      rw [ha]
      exact z.property
    exact ⟨QuotientGroup.mk (⟨a, hm⟩ : H), Subtype.ext ha⟩
  haveI : CompactSpace (H ⧸ d.range.subgroupOf H) := h
  exact isCompact_univ_iff.mp (hs.range_eq ▸ isCompact_range hg)

variable {I : Type*} [Fintype I] (c : I → Multiplicative ℝ →ₜ* A)
    (k : I → M →+ ℤ)
    (hc : ∀ i m t, ev m (c i (ofAdd t)) =
      unitaryArch F (-t / (Module.finrank ℚ F : ℝ)) ^ (k i m))

include hc in
omit [Fintype I] in
theorem unitary_torus_arch_pair (i : I) (m : M) (t : ℝ) :
    -Real.log (unitaryNorm (ev m (c i (ofAdd t)))) = t * (k i m : ℝ) := by
  have hn : (Module.finrank ℚ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  rw [hc]
  change -Real.log (unitaryNormHom F _) = _
  rw [map_zpow]
  change -Real.log (unitaryNorm (unitaryArch F _) ^ (k i m)) = _
  rw [unitaryNorm_arch, Real.log_zpow, Real.log_exp, mul_div_cancel₀ _ hn, mul_neg, neg_neg,
    mul_comm]

include hc in
/-- The real right inverse of the cocharacter pairing supplies a preimage
of every logarithmic coordinate, including the empty tuple in rank zero. -/
theorem unitary_torus_log_surjective (R : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (hR : ∀ u j, ∑ i, R u i * (k i (b j) : ℝ) = u j) :
    Function.Surjective (unitaryTorusClassLog ev b d r hd) := by
  intro u
  refine ⟨QuotientGroup.mk (∏ i, c i (ofAdd (R u.toAdd i))), ?_⟩
  apply toAdd.injective
  funext j
  rw [unitary_torus_class_log_mk, map_prod, toAdd_prod, Finset.sum_apply, ← hR u.toAdd j]
  exact Finset.sum_congr rfl fun i _ ↦ unitary_torus_arch_pair ev c k hc i (b j) _

end Manin
