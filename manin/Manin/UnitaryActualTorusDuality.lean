import Manin.UnitaryActualTorusQuotient
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Complex.Circle

/-! §8, Lemma 8.2 (v1 lines 2508–2605). The boundary torus has adelic points
given by the product of the idèle groups of the labelled fields. The geometric
map, its reverse after clearing denominators and preservation of rational points
are inputs. The cohomological comparison uses only the lift, injectivity on the
quasi-trivial torus and functoriality of evaluation. -/

namespace Manin

open NumberField Additive Multiplicative

variable {A R : Type*} [CommGroup A] [TopologicalSpace A] [CommGroup R] [TopologicalSpace R]

/-- The induced continuous homomorphism between the two adelic quotients. -/
noncomputable def unitaryTorusClassMap (P : Subgroup R) (D : Subgroup A) (q : R →ₜ* A)
    (hq : P ≤ D.comap q.toMonoidHom) : (R ⧸ P) →ₜ* (A ⧸ D) where
  toMonoidHom := QuotientGroup.map P D q.toMonoidHom hq
  continuous_toFun := (QuotientGroup.isQuotientMap_mk P).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (map_continuous q))

variable {I : Type*} (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]

/-- Rational points of the product of the restrictions of scalars. -/
noncomputable abbrev UnitaryBoundaryDiagonal :=
  Subgroup.pi Set.univ (fun i ↦ (narrowDiagonal (K i)).range)

/-- The adelic quotient of the boundary torus. -/
noncomputable abbrev UnitaryBoundaryClass :=
  (∀ i, NarrowIdele (K i)) ⧸ UnitaryBoundaryDiagonal K

private noncomputable def quotientPiEquiv {Z : I → Type*}
    [∀ i, CommGroup (Z i)] [∀ i, TopologicalSpace (Z i)] [∀ i, ContinuousMul (Z i)]
    (P : ∀ i, Subgroup (Z i)) :
    ((∀ i, Z i) ⧸ Subgroup.pi Set.univ P) ≃ₜ* (∀ i, Z i ⧸ P i) := by
  let m : (∀ i, Z i) →* (∀ i, Z i ⧸ P i) :=
    { toFun := fun x i ↦ QuotientGroup.mk (x i)
      map_one' := funext fun i ↦ map_one (QuotientGroup.mk' (P i))
      map_mul' := fun x y ↦ funext fun i ↦
        map_mul (QuotientGroup.mk' (P i)) (x i) (y i) }
  have hm : IsOpenQuotientMap m :=
    IsOpenQuotientMap.piMap
      (f := fun i ↦ (QuotientGroup.mk : Z i → Z i ⧸ P i))
      fun _ ↦ QuotientGroup.isOpenQuotientMap_mk
  have hk : Subgroup.pi Set.univ P ≤ m.ker := by
    intro x hx
    exact funext fun i ↦ (QuotientGroup.eq_one_iff _).mpr (hx i (Set.mem_univ i))
  let f := QuotientGroup.lift (Subgroup.pi Set.univ P) m hk
  have hf : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_one f).mpr
      intro z hz
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
      apply (QuotientGroup.eq_one_iff _).mpr
      exact fun i _ ↦ (QuotientGroup.eq_one_iff _).mp (congrFun hz i)
    · intro y
      obtain ⟨x, hx⟩ := hm.surjective y
      exact ⟨QuotientGroup.mk x, hx⟩
  let a := MulEquiv.ofBijective f hf
  refine { toMulEquiv := a
           continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hm.continuous
           continuous_invFun := ?_ }
  apply hm.continuous_comp_iff.mp
  change Continuous (a.symm ∘ m)
  have he : a.symm ∘ m = (QuotientGroup.mk : _ → (∀ i, Z i) ⧸ Subgroup.pi Set.univ P) :=
    funext fun x ↦ a.symm_apply_apply (QuotientGroup.mk x)
  rw [he]
  exact QuotientGroup.continuous_mk

/-- The boundary quotient has the product topology of the labelled class groups. -/
noncomputable def unitaryBoundaryCoordinates :
    UnitaryBoundaryClass K ≃ₜ* (∀ i, UnitaryClassGroup (K i)) :=
  quotientPiEquiv (fun i ↦ (narrowDiagonal (K i)).range)

variable {G : Type*} [CommGroup G] (d : G →* A)
    (q : (∀ i, NarrowIdele (K i)) →ₜ* A)
    (hq : UnitaryBoundaryDiagonal K ≤ d.range.comap q.toMonoidHom)

/-- The class map of the supplied boundary morphism. -/
noncomputable abbrev unitaryBoundaryClassMap :=
  unitaryTorusClassMap (UnitaryBoundaryDiagonal K) d.range q hq

variable [DecidableEq I]

/-- The restriction to the idèles of one labelled field. -/
noncomputable def unitaryBoundaryCharacter (χ : (A ⧸ d.range) →ₜ* Circle) (i : I) :
    NarrowIdele (K i) →ₜ* Circle :=
  χ.comp (⟨(QuotientGroup.mk' d.range).comp
    (q.toMonoidHom.comp (MonoidHom.mulSingle (fun j ↦ NarrowIdele (K j)) i)),
    QuotientGroup.continuous_mk.comp ((map_continuous q).comp
      (continuous_mulSingle (π := fun j ↦ NarrowIdele (K j)) i))⟩)

include hq in
theorem unitary_boundary_character_diagonal (χ : (A ⧸ d.range) →ₜ* Circle)
    (i : I) (x : (K i)ˣ) :
    unitaryBoundaryCharacter K d q χ i (narrowDiagonal (K i) x) = 1 := by
  have hx : Pi.mulSingle i (narrowDiagonal (K i) x) ∈ UnitaryBoundaryDiagonal K :=
    (Subgroup.mulSingle_mem_pi _ _).mpr fun _ ↦ ⟨x, rfl⟩
  change χ (QuotientGroup.mk (q (Pi.mulSingle i (narrowDiagonal (K i) x)))) = 1
  have he : q (Pi.mulSingle i (narrowDiagonal (K i) x)) ∈ d.range := hq hx
  rw [(QuotientGroup.eq_one_iff _).mpr he, map_one]

/-- The boundary character on the idèle class group of its own field. -/
noncomputable def unitaryBoundaryClassCharacter (χ : (A ⧸ d.range) →ₜ* Circle) (i : I) :
    UnitaryClassGroup (K i) →ₜ* Circle where
  toMonoidHom := QuotientGroup.lift _ (unitaryBoundaryCharacter K d q χ i).toMonoidHom (by
    rintro _ ⟨x, rfl⟩
    exact unitary_boundary_character_diagonal K d q hq χ i x)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (map_continuous (unitaryBoundaryCharacter K d q χ i))

omit [DecidableEq I] in
/-- The reverse morphism on adelic points gives the same exponent on classes. -/
theorem unitary_boundary_class_power (v : A →ₜ* (∀ i, NarrowIdele (K i)))
    (hv : d.range ≤ (UnitaryBoundaryDiagonal K).comap v.toMonoidHom)
    (n : ℕ) (hp : ∀ a, q (v a) = a ^ n) (z : A ⧸ d.range) :
    unitaryBoundaryClassMap K d q hq
      (unitaryTorusClassMap d.range (UnitaryBoundaryDiagonal K) v hv z) = z ^ n := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
  change QuotientGroup.mk (q (v a)) = (QuotientGroup.mk' d.range a) ^ n
  rw [hp]
  exact map_pow (QuotientGroup.mk' d.range) a n

/-- Pullback of continuous characters in additive notation. -/
noncomputable def unitaryTorusPullback {X Y : Type*} [Monoid X] [TopologicalSpace X]
    [Monoid Y] [TopologicalSpace Y] (f : X →ₜ* Y) :
    Additive (Y →ₜ* Circle) →+ Additive (X →ₜ* Circle) where
  toFun χ := ofMul (χ.toMul.comp f)
  map_zero' := toMul.injective (ContinuousMonoidHom.ext fun _ ↦ rfl)
  map_add' _ _ := toMul.injective (ContinuousMonoidHom.ext fun _ ↦ rfl)

theorem unitary_torus_pullback_zero {X Y : Type*} [Monoid X] [TopologicalSpace X]
    [Monoid Y] [TopologicalSpace Y] (f : X →ₜ* Y) (χ : Additive (Y →ₜ* Circle)) :
    unitaryTorusPullback f χ = 0 ↔ ∀ x, χ.toMul (f x) = 1 :=
  ⟨fun h x ↦ DFunLike.congr_fun (congrArg toMul h) x,
    fun h ↦ toMul.injective (ContinuousMonoidHom.ext h)⟩

/-- A character of the full quotient kills the boundary image exactly when
each labelled idèle class character is principal. -/
theorem unitary_boundary_pullback_zero [Fintype I]
    (χ : Additive ((A ⧸ d.range) →ₜ* Circle)) :
    unitaryTorusPullback (unitaryBoundaryClassMap K d q hq) χ = 0 ↔
      ∀ i, unitaryBoundaryClassCharacter K d q hq χ.toMul i = 1 := by
  rw [unitary_torus_pullback_zero]
  constructor
  · intro h i
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact h (QuotientGroup.mk (Pi.mulSingle i x))
  · intro h z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    let f := χ.toMul.toMonoidHom.comp
      ((QuotientGroup.mk' d.range).comp q.toMonoidHom)
    change f x = 1
    rw [← Finset.univ_prod_mulSingle x, map_prod]
    exact Finset.prod_eq_one fun i _ ↦ DFunLike.congr_fun (h i) (QuotientGroup.mk (x i))

omit [DecidableEq I] in
theorem unitary_boundary_pullback_exponent (v : A →ₜ* (∀ i, NarrowIdele (K i)))
    (hv : d.range ≤ (UnitaryBoundaryDiagonal K).comap v.toMonoidHom)
    (n : ℕ) (hp : ∀ a, q (v a) = a ^ n) (χ : Additive ((A ⧸ d.range) →ₜ* Circle))
    (hχ : unitaryTorusPullback (unitaryBoundaryClassMap K d q hq) χ = 0) :
    n • χ = 0 := by
  apply toMul.injective
  rw [toMul_nsmul, toMul_zero]
  apply ContinuousMonoidHom.ext
  intro z
  let e : ((A ⧸ d.range) →ₜ* Circle) →* Circle :=
    { toFun := fun ψ ↦ ψ z
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  change e (χ.toMul ^ n) = 1
  rw [map_pow]
  change χ.toMul z ^ n = 1
  rw [← map_pow, ← unitary_boundary_class_power K d q hq v hv n hp z]
  exact (unitary_torus_pullback_zero _ _).mp hχ _

variable {J : Type*} [IsTopologicalGroup A]
    (ℓ : A →ₜ* Multiplicative (J → ℝ)) (σ : Multiplicative (J → ℝ) →ₜ* A)
    (hσ : ∀ u, ℓ (σ u) = u)

/-- Projection to the norm-one subgroup along the real section. -/
noncomputable def unitaryTorusNormalize : A →ₜ* ℓ.toMonoidHom.ker where
  toMonoidHom := (MonoidHom.id A / (σ.comp ℓ).toMonoidHom).codRestrict _ fun a ↦ by
    change ℓ (a / σ (ℓ a)) = 1
    rw [map_div, hσ, div_self']
  continuous_toFun := (continuous_id.div' (map_continuous (σ.comp ℓ))).subtype_mk _

/-- Extend a norm-one character by one on the logarithmic section. -/
noncomputable def unitaryTorusExtend :
    Additive (ℓ.toMonoidHom.ker →ₜ* Circle) →+ Additive (A →ₜ* Circle) :=
  unitaryTorusPullback (unitaryTorusNormalize ℓ σ hσ)

theorem unitary_torus_extend_restrict (χ : Additive (ℓ.toMonoidHom.ker →ₜ* Circle))
    (x : ℓ.toMonoidHom.ker) :
    (unitaryTorusExtend ℓ σ hσ χ).toMul x.val = χ.toMul x := by
  have hx : unitaryTorusNormalize ℓ σ hσ x.val = x := by
    apply Subtype.ext
    change x.val / σ (ℓ x.val) = x.val
    rw [show ℓ x.val = 1 from x.property, map_one, div_one]
  exact congrArg χ.toMul hx

omit [IsTopologicalGroup A] in
/-- A finite-order character is trivial on every real section. -/
theorem unitary_torus_finite_section (χ : Additive (A →ₜ* Circle))
    (n : ℕ) (hn : 0 < n) (hχ : n • χ = 0) (z : Multiplicative (J → ℝ)) :
    χ.toMul (σ z) = 1 := by
  let y := ofAdd ((n : ℝ)⁻¹ • z.toAdd)
  have hy : y ^ n = z := by
    apply toAdd.injective
    rw [toAdd_pow, ← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0) z.toAdd
  have h : χ.toMul ^ n = 1 := congrArg toMul hχ
  let e : (A →ₜ* Circle) →* Circle :=
    { toFun := fun ψ ↦ ψ (σ y)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  rw [← hy, map_pow, map_pow]
  exact (map_pow e χ.toMul n).symm.trans (by rw [h, map_one])

theorem unitary_torus_extend_unique (χ : Additive (ℓ.toMonoidHom.ker →ₜ* Circle))
    (ψ : Additive (A →ₜ* Circle)) (n : ℕ) (hn : 0 < n) (hψ : n • ψ = 0)
    (he : ∀ x : ℓ.toMonoidHom.ker, ψ.toMul x.val = χ.toMul x) :
    unitaryTorusExtend ℓ σ hσ χ = ψ := by
  apply toMul.injective
  apply ContinuousMonoidHom.ext
  intro a
  change χ.toMul (unitaryTorusNormalize ℓ σ hσ a) = _
  rw [← he]
  change ψ.toMul (a / σ (ℓ a)) = _
  rw [map_div, unitary_torus_finite_section σ ψ n hn hψ, div_one]

variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]
    (r : C →+ D) (e : C →+ Additive ((A ⧸ d.range) →ₜ* Circle))
    (t : D →+ Additive (UnitaryBoundaryClass K →ₜ* Circle))

/-- Loughran, Theorem 4.5, on the full adelic quotient. -/
def UnitaryTorusLoughran : Prop :=
  ∀ (χ : Additive ((A ⧸ d.range) →ₜ* Circle)) (n : ℕ), 0 < n → n • χ = 0 → ∃ c, e c = χ

omit [IsTopologicalGroup A] in
/-- The functorial comparison needs only injectivity of evaluation on the
quasi-trivial torus (Corollary 4.6). The criterion holds for every lift. -/
theorem unitary_boundary_lift_iff [Fintype I] (ht : Function.Injective t)
    (hs : ∀ c, t (r c) = unitaryTorusPullback (unitaryBoundaryClassMap K d q hq) (e c))
    (c : C) :
    r c = 0 ↔ ∀ i, unitaryBoundaryClassCharacter K d q hq (e c).toMul i = 1 := by
  rw [← unitary_boundary_pullback_zero, ← hs]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ht (h.trans (map_zero t).symm)⟩

/-- Lift a character selected on the norm-one quotient to a cohomology
class with vanishing boundary pullback. The section here is a section of
the class logarithm of §7. -/
theorem unitary_boundary_lift [Fintype I] (v : A →ₜ* (∀ i, NarrowIdele (K i)))
    (hv : d.range ≤ (UnitaryBoundaryDiagonal K).comap v.toMonoidHom)
    (n : ℕ) (hn : 0 < n) (hp : ∀ a, q (v a) = a ^ n)
    (hlift : UnitaryTorusLoughran d e) (ht : Function.Injective t)
    (hs : ∀ c, t (r c) = unitaryTorusPullback (unitaryBoundaryClassMap K d q hq) (e c))
    (L : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (s : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range)) (hs' : ∀ u, L (s u) = u)
    (χ : Additive (L.toMonoidHom.ker →ₜ* Circle)) :
    (∀ i, unitaryBoundaryClassCharacter K d q hq (unitaryTorusExtend L s hs' χ).toMul i = 1) ↔
      ∃ c, r c = 0 ∧ e c = unitaryTorusExtend L s hs' χ := by
  constructor
  · intro h
    have hz := (unitary_boundary_pullback_zero K d q hq _).mpr h
    obtain ⟨c, hc⟩ := hlift _ n hn (unitary_boundary_pullback_exponent K d q hq v hv n hp _ hz)
    refine ⟨c, (unitary_boundary_lift_iff K d q hq r e t ht hs c).mpr ?_, hc⟩
    rw [hc]
    exact h
  · rintro ⟨c, hc, he⟩
    rw [← he]
    exact (unitary_boundary_lift_iff K d q hq r e t ht hs c).mp hc

end Manin
