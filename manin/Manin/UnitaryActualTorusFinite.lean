import Manin.Brauer
import Manin.UnitaryActualTorusDuality
import Mathlib.Algebra.Exact
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.Index

/-! §8, Lemma 8.2 (v1 lines 2545–2610). The cohomology of the boundary
sequence, compatibility with localization and Loughran's duality are inputs.
The selected group is defined on the norm-one quotient using the boundary
map. The geometric comparison with the unramified Brauer group is separate. -/

namespace Manin

open Additive Multiplicative NumberField

variable {C D : Type*} [AddCommGroup C] [AddCommGroup D] (r : C →+ D)

/-- The portion of the long exact sequence from (pic) starting with the
first cohomology of the permutation lattice. Here `B` is the first
cohomology of the geometric Picard group and `δ` the connecting map. -/
theorem unitary_torus_boundary_order {U B : Type*} [AddCommGroup U] [Subsingleton U]
    [AddCommGroup B] [Finite B] (u : U →+ B) (δ : B →+ C)
    (hu : Function.Exact u δ) (hδ : Function.Exact δ r) :
    Finite r.ker ∧ Nat.card r.ker = Nat.card B := by
  have hi : Function.Injective δ := by
    apply (injective_iff_map_eq_zero δ).mpr
    intro b hb
    obtain ⟨x, rfl⟩ := (hu b).mp hb
    rw [Subsingleton.elim x 0, map_zero]
  let a := (AddMonoidHom.ofInjective hi).trans
    (AddEquiv.addSubgroupCongr (AddMonoidHom.exact_iff.mp hδ).symm)
  exact ⟨Finite.of_equiv B a.toEquiv, (Nat.card_congr a.toEquiv).symm⟩

/-- The first isomorphism theorem gives the exact factorization of the
source order and the integer quotient, including the trivial group. -/
theorem unitary_torus_selected_order {B S : Type*} [AddCommGroup B] [AddCommGroup S]
    [Finite B] [Finite S] (p : B →+ S) (hp : Function.Surjective p) :
    Nat.card p.ker * Nat.card S = Nat.card B ∧
      Nat.card S = Nat.card B / Nat.card p.ker := by
  have h : Nat.card p.ker * Nat.card S = Nat.card B := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective p hp).toEquiv]
    exact p.ker.card_mul_index
  exact ⟨h, by rw [← h, Nat.mul_div_cancel_left _ Nat.card_pos]⟩

variable {Q J : Type*} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (L : Q →ₜ* Multiplicative (J → ℝ)) (s : Multiplicative (J → ℝ) →ₜ* Q)
    (hs : ∀ u, L (s u) = u)

/-- The selected norm-one characters are those whose extension kills the
boundary image. The labelled idèle description follows from A71. -/
noncomputable def unitaryTorusSelected {R : Type*} [CommGroup R] [TopologicalSpace R]
    (f : R →ₜ* Q) : AddSubgroup (Additive (L.toMonoidHom.ker →ₜ* Circle)) :=
  ((unitaryTorusPullback f).comp (unitaryTorusExtend L s hs)).ker

/-- Restrict the evaluation of a class with vanishing boundary pullback
to the norm-one quotient. -/
noncomputable def unitaryTorusRestriction (e : C →+ Additive (Q →ₜ* Circle)) :
    r.ker →+ Additive (L.toMonoidHom.ker →ₜ* Circle) :=
  (unitaryTorusPullback ⟨L.toMonoidHom.ker.subtype, continuous_subtype_val⟩).comp
    (e.restrict r.ker)

variable (e : C →+ Additive (Q →ₜ* Circle))

/-- On the finite boundary kernel, restricting to norm one preserves the
whole evaluation after extension along the real section. -/
theorem unitary_torus_restriction_extend [Finite r.ker] (c : r.ker) :
    unitaryTorusExtend L s hs (unitaryTorusRestriction r L e c) = e c.val := by
  apply unitary_torus_extend_unique L s hs _ _ (Nat.card r.ker) Nat.card_pos
  · rw [← map_nsmul]
    have h := congrArg Subtype.val (card_nsmul_eq_zero' (x := c))
    change Nat.card r.ker • c.val = 0 at h
    rw [h, map_zero]
  · intro x
    rfl

include hs in
/-- The restricted evaluation has the same kernel as full evaluation on
the boundary kernel. -/
theorem unitary_torus_restriction_zero [Finite r.ker] (c : r.ker) :
    unitaryTorusRestriction r L e c = 0 ↔ e c.val = 0 := by
  constructor
  · intro h
    rw [← unitary_torus_restriction_extend r L s hs e c, h, map_zero]
  · intro h
    change unitaryTorusPullback _ (e c.val) = 0
    rw [h, map_zero]

variable {I : Type*} (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [Fintype I] [DecidableEq I]
    {G A : Type*} [CommGroup G] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (d : G →* A) (q : (∀ i, NarrowIdele (K i)) →ₜ* A)
    (hq : UnitaryBoundaryDiagonal K ≤ d.range.comap q.toMonoidHom)
    (t : D →+ Additive (UnitaryBoundaryClass K →ₜ* Circle))
    (E : C →+ Additive ((A ⧸ d.range) →ₜ* Circle))
    (ht : Function.Injective t)
    (hfun : ∀ c, t (r c) = unitaryTorusPullback (unitaryBoundaryClassMap K d q hq) (E c))
    (M : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (σ : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range)) (hσ : ∀ u, M (σ u) = u)

/-- Membership in the selected group is the principal character condition
on every labelled field. -/
theorem unitary_torus_selected_iff (χ : Additive (M.toMonoidHom.ker →ₜ* Circle)) :
    χ ∈ unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq) ↔
      ∀ i, unitaryBoundaryClassCharacter K d q hq (unitaryTorusExtend M σ hσ χ).toMul i = 1 :=
  unitary_boundary_pullback_zero K d q hq _

/-- Functoriality gives a homomorphism to the selected group. -/
noncomputable def unitaryTorusSelectedEvaluation [Finite r.ker] :
    r.ker →+ unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq) :=
  (unitaryTorusRestriction r M E).codRestrict _ fun c ↦ by
    change unitaryTorusPullback (unitaryBoundaryClassMap K d q hq)
      (unitaryTorusExtend M σ hσ (unitaryTorusRestriction r M E c)) = 0
    rw [unitary_torus_restriction_extend, ← hfun, show r c.val = 0 from c.property, map_zero]

include ht in
/-- The reverse boundary morphism supplies the exponent needed for
Loughran's lifting theorem. -/
theorem unitary_torus_selected_surjective [Finite r.ker]
    (v : A →ₜ* (∀ i, NarrowIdele (K i)))
    (hv : d.range ≤ (UnitaryBoundaryDiagonal K).comap v.toMonoidHom)
    (n : ℕ) (hn : 0 < n) (hp : ∀ a, q (v a) = a ^ n)
    (hlift : UnitaryTorusLoughran d E) :
    Function.Surjective (unitaryTorusSelectedEvaluation r K d q hq t E hfun M σ hσ) := by
  intro χ
  obtain ⟨c, hc, he⟩ :=
    (unitary_boundary_lift K d q hq r E t v hv n hn hp hlift ht hfun M σ hσ χ.val).mp
      ((unitary_torus_selected_iff K d q hq M σ hσ χ.val).mp χ.property)
  refine ⟨⟨c, hc⟩, Subtype.ext (toMul.injective (ContinuousMonoidHom.ext fun x ↦ ?_))⟩
  change (E c).toMul x.val = χ.val.toMul x
  rw [he, unitary_torus_extend_restrict]

omit [Fintype I] [DecidableEq I] in
include ht in
/-- Localization on the full second cohomology group already lands in
the boundary kernel when it vanishes. Loughran (4.5) identifies this
localization kernel with the dual of the first localization kernel. -/
theorem unitary_torus_selected_kernel [Finite r.ker]
    {V : Type*} {Cᵥ : V → Type*} [∀ v, AddCommGroup (Cᵥ v)]
    (loc : C →+ ∀ v, Cᵥ v) (hloc : ∀ c, E c = 0 ↔ loc c = 0)
    {S : Type*} [AddCommGroup S] [Finite S]
    (hdual : loc.ker ≃+ AddChar S ℂ) :
    Nat.card (unitaryTorusSelectedEvaluation r K d q hq t E hfun M σ hσ).ker =
      Nat.card S := by
  have hle : loc.ker ≤ r.ker := by
    intro c hc
    apply ht
    rw [hfun, (hloc c).mpr hc, map_zero, map_zero]
  have hk : (unitaryTorusSelectedEvaluation r K d q hq t E hfun M σ hσ).ker =
      loc.ker.addSubgroupOf r.ker := by
    ext c
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    exact (unitary_torus_restriction_zero r M σ hσ E c).trans (hloc c.val)
  letI := Fintype.ofFinite S
  rw [hk, Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv,
    Nat.card_congr hdual.toEquiv, Nat.card_eq_fintype_card, AddChar.card_eq,
    Nat.card_eq_fintype_card]

include ht hfun in
/-- The two orders in Lemma 8.2, with β computed from the Picard
cohomology and s_T from localization in degree one. -/
theorem unitary_torus_finite_orders {U B : Type*} [AddCommGroup U] [Subsingleton U]
    [AddCommGroup B] [Finite B] (u : U →+ B) (δ : B →+ C)
    (hu : Function.Exact u δ) (hδ : Function.Exact δ r)
    {V : Type*} {Cᵥ : V → Type*} [∀ v, AddCommGroup (Cᵥ v)]
    (loc : C →+ ∀ v, Cᵥ v) (hloc : ∀ c, E c = 0 ↔ loc c = 0)
    {H : Type*} [AddCommGroup H] {Hᵥ : V → Type*} [∀ v, AddCommGroup (Hᵥ v)]
    (loc₁ : H →+ ∀ v, Hᵥ v) [Finite loc₁.ker]
    (hdual : loc.ker ≃+ AddChar loc₁.ker ℂ)
    (v : A →ₜ* (∀ i, NarrowIdele (K i)))
    (hv : d.range ≤ (UnitaryBoundaryDiagonal K).comap v.toMonoidHom)
    (n : ℕ) (hn : 0 < n) (hp : ∀ a, q (v a) = a ^ n)
    (hlift : UnitaryTorusLoughran d E) :
    let S := unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq)
    Finite S ∧ Nat.card loc₁.ker * Nat.card S = Nat.card B ∧
      Nat.card S = Nat.card B / Nat.card loc₁.ker := by
  obtain ⟨hfin, hβ⟩ := unitary_torus_boundary_order r u δ hu hδ
  letI := hfin
  have hsurj := unitary_torus_selected_surjective r K d q hq t E ht hfun M σ hσ
    v hv n hn hp hlift
  have hk := unitary_torus_selected_kernel r K d q hq t E ht hfun M σ hσ loc hloc hdual
  letI := Finite.of_surjective _ hsurj
  have horders := unitary_torus_selected_order _ hsurj
  rw [hk, hβ] at horders
  exact ⟨inferInstance, horders⟩

/-- Finite orthogonality on the norm-one quotient. The locus consists
of points where all evaluations of classes in the boundary kernel are
trivial. Its comparison with the Brauer set on the compactification
requires separate geometric restriction and purity arguments. -/
theorem unitary_torus_selected_orthogonality [Finite r.ker]
    {R : Type*} [CommGroup R] [TopologicalSpace R]
    (f : R →ₜ* Q) [Fintype (unitaryTorusSelected L s hs f)]
    (p : r.ker →+ unitaryTorusSelected L s hs f) (hp : Function.Surjective p)
    (x : L.toMonoidHom.ker) :
    (Nat.card p.ker : ℂ) * (∑ χ : unitaryTorusSelected L s hs f, (χ.val.toMul x : ℂ)) =
      (brauerSet fun c ↦ fun y ↦ ((p c).val.toMul y : ℂ)).indicator
        (fun _ ↦ (Nat.card r.ker : ℂ)) x := by
  let ev := fun (χ : unitaryTorusSelected L s hs f) (y : L.toMonoidHom.ker) ↦
    (χ.val.toMul y : ℂ)
  have hset : brauerSet ev = brauerSet (fun c ↦ ev (p c)) := by
    ext y
    refine ⟨fun h c ↦ h (p c), ?_⟩
    intro h χ
    obtain ⟨c, rfl⟩ := hp χ
    exact h c
  have hsum := sum_brauer_eval (ev := ev) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) x
  have hcard := (unitary_torus_selected_order p hp).1
  change (Nat.card p.ker : ℂ) * (∑ χ, ev χ x) = _
  rw [hsum, hset, ← hcard, Nat.cast_mul,
    Nat.card_eq_fintype_card (α := unitaryTorusSelected L s hs f)]
  by_cases hx : x ∈ brauerSet (fun c ↦ ev (p c))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_not_mem hx, Set.indicator_of_not_mem hx, mul_zero]

end Manin
