import Manin.HomQuadricPicardGeometry
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.AlgebraicGeometry.Gluing

/-! Four affine charts with coordinates p_(1-c)/p_c and q_(1-d)/q_d.
We glue these affine schemes and compare their section rings with #48. The
comparison with the standard opens of a product of two Proj's is separate. -/

namespace Manin
noncomputable section
open Multiplicative AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
local notation "I₄" => Fin 2 × Fin 2

variable (k : Type u) [Field k]

/-- The two affine coordinates as elements of the chart ring. -/
def homQscU (i : I₄) : homQpgChart k i :=
  ⟨AddMonoidAlgebra.single (homQpgSign i.1, 0) 1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩

def homQscV (i : I₄) : homQpgChart k i :=
  ⟨AddMonoidAlgebra.single (0, homQpgSign i.2) 1,
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

open Function Set in
/-- Keep the coordinate map in the conclusion of #48's polynomial presentation. -/
theorem hom_qsc_polynomial (i : I₄) :
    ∃ e : MvPolynomial (Fin 2) k ≃ₐ[k] homQpgChart k i,
      e (MvPolynomial.X 0) = homQscU k i ∧ e (MvPolynomial.X 1) = homQscV k i := by
  have hs : ∀ c : Fin 2, homQpgSign c ≠ 0 := by unfold homQpgSign; decide
  let v : Fin 2 → HomQpgLaurent k := ![AddMonoidAlgebra.single (homQpgSign i.1, 0) 1,
    AddMonoidAlgebra.single (0, homQpgSign i.2) 1]
  let e : (Fin 2 →₀ ℕ) →+ ℤ × ℤ :=
    { toFun := fun m => (homQpgSign i.1 * m 0, homQpgSign i.2 * m 1)
      map_zero' := by simp
      map_add' := fun m m' => by ext <;> simp [mul_add] }
  have he : Injective e := fun m m' h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [e, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
    ext j
    fin_cases j
    · exact_mod_cast mul_left_cancel₀ (hs i.1) h1
    · exact_mod_cast mul_left_cancel₀ (hs i.2) h2
  let φ : MvPolynomial (Fin 2) k →ₐ[k] HomQpgLaurent k := AddMonoidAlgebra.mapDomainAlgHom k k e
  have hφ : φ = MvPolynomial.aeval v := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [MvPolynomial.aeval_X]
    have h0 : φ (MvPolynomial.X j) = AddMonoidAlgebra.single (e (Finsupp.single j 1)) 1 :=
      Finsupp.mapDomain_single
    rw [h0]
    fin_cases j <;> simp [e, v]
  have h1 : Injective φ := Finsupp.mapDomain_injective he
  have h2 : φ.range = homQpgChart k i := by
    rw [hφ, ← Algebra.adjoin_range_eq_range_aeval, homQpgChart]
    congr 1
    ext x
    simp only [v, mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mem_insert_iff,
      mem_singleton_iff, eq_comm (a := x)]
  refine ⟨(AlgEquiv.ofInjective φ h1).trans (Subalgebra.equivOfEq _ _ h2), ?_, ?_⟩
  · apply Subtype.ext
    change φ (MvPolynomial.X 0) = v 0
    rw [hφ, MvPolynomial.aeval_X]
  · apply Subtype.ext
    change φ (MvPolynomial.X 1) = v 1
    rw [hφ, MvPolynomial.aeval_X]

/-- The determinant divided by the chart frame. -/
def homQscEq (i : I₄) : homQpgChart k i :=
  ⟨homQpgLocal k i, hom_qpg_local_mem i⟩

theorem hom_qsc_equation (i : I₄) :
    homQscEq k i =
      (if i.1 = 0 then 1 else homQscU k i) * (if i.2 = 0 then homQscV k i else 1) -
      (if i.1 = 0 then homQscU k i else 1) * (if i.2 = 0 then 1 else homQscV k i) := by
  obtain ⟨c, d⟩ := i
  fin_cases c <;> fin_cases d <;> apply Subtype.ext <;>
    simp [homQscEq, homQscU, homQscV, hom_qpg_local_eq, homQpgVec, homQpgSign,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

/-- Scheme-theoretic kernel in the polynomial chart, via restriction to
the generic torus of the diagonal. No test on just k-rational points. -/
theorem hom_qsc_kernel (i : I₄) :
    RingHom.ker ((homQpgRestrict k).comp (homQpgChart k i).val) =
      Ideal.span {homQscEq k i} := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change homQpgRestrict k a.val = 0 ↔ _
  rw [hom_qpg_ideal i a.val a.property]
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨⟨b, hb⟩, Subtype.ext (h.trans (mul_comm _ _))⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b.val, b.property, mul_comm _ _⟩

/-- On an overlap invert just the coordinates that change. -/
def homQscDen (i j : I₄) : homQpgChart k i :=
  (if i.1 = j.1 then 1 else homQscU k i) * (if i.2 = j.2 then 1 else homQscV k i)

theorem hom_qsc_den (i j : I₄) :
    (homQscDen k i j : HomQpgLaurent k) =
      homQpgMono k (ofAdd (homQpgVec j - homQpgVec i)) := by
  have hx (c d : Fin 2) : (if c = d then (1 : HomQpgLaurent k)
      else AddMonoidAlgebra.single (homQpgSign c, 0) 1) =
      AddMonoidAlgebra.single (((d : ℕ) : ℤ) - (c : ℕ), 0) 1 := by
    fin_cases c <;> fin_cases d <;> simp [homQpgSign, AddMonoidAlgebra.one_def]
  have hy (c d : Fin 2) : (if c = d then (1 : HomQpgLaurent k)
      else AddMonoidAlgebra.single (0, homQpgSign c) 1) =
      AddMonoidAlgebra.single (0, ((d : ℕ) : ℤ) - (c : ℕ)) 1 := by
    fin_cases c <;> fin_cases d <;> simp [homQpgSign, AddMonoidAlgebra.one_def]
  simp only [homQscDen, Subalgebra.coe_mul, apply_ite Subtype.val, Subalgebra.coe_one,
    homQscU, homQscV, hx, hy, AddMonoidAlgebra.single_mul_single, hom_qpg_mono_val]
  simp [homQpgVec, Prod.mk_sub_mk]

theorem hom_qsc_inv (i j : I₄) :
    (homQscDen k i j : HomQpgLaurent k) * (homQscDen k j i : HomQpgLaurent k) = 1 := by
  rw [hom_qsc_den, hom_qsc_den, ← Units.val_mul, ← map_mul, ← ofAdd_add,
    sub_add_sub_cancel, sub_self, ofAdd_zero, map_one, Units.val_one]

theorem hom_qsc_restrict_equation (i j : I₄) :
    (homQscEq k i : HomQpgLaurent k) =
      (homQscDen k i j : HomQpgLaurent k) * (homQscEq k j : HomQpgLaurent k) := by
  change homQpgLocal k i = _ * homQpgLocal k j
  rw [homQpgLocal, homQpgLocal, hom_qsc_den, mul_left_comm, ← Units.val_mul, ← map_mul,
    ← ofAdd_add]
  rw [show homQpgVec j - homQpgVec i + -homQpgVec j = -homQpgVec i by abel]

/-- Universal property of two independent coordinates in an arbitrary presentation. -/
theorem hom_qsc_product_lift {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] A) (f g : Polynomial k →+* B)
    (h : f.comp (algebraMap k (Polynomial k)) = g.comp (algebraMap k (Polynomial k))) :
    ∃! l : A →+* B,
      l.comp (Polynomial.aeval (R := k) (e (MvPolynomial.X 0))).toRingHom = f ∧
      l.comp (Polynomial.aeval (R := k) (e (MvPolynomial.X 1))).toRingHom = g := by
  let v : Fin 2 → B := ![f Polynomial.X, g Polynomial.X]
  let l := (MvPolynomial.eval₂Hom (f.comp Polynomial.C) v).comp e.symm.toRingEquiv.toRingHom
  have hl (x : MvPolynomial (Fin 2) k) :
      l (e x) = MvPolynomial.eval₂Hom (f.comp Polynomial.C) v x := by
    change MvPolynomial.eval₂Hom _ v (e.symm (e x)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hc (a : k) : l (algebraMap k A a) = f (Polynomial.C a) := by
    rw [← e.commutes, MvPolynomial.algebraMap_eq, hl, MvPolynomial.eval₂Hom_C]
    rfl
  have hx (j : Fin 2) : l (e (MvPolynomial.X j)) = v j := by
    rw [hl, MvPolynomial.eval₂Hom_X']
  refine ⟨l, ⟨Polynomial.ringHom_ext (fun a => ?_) ?_, Polynomial.ringHom_ext (fun a => ?_) ?_⟩,
    fun m hm => ?_⟩
  · exact (congrArg l (Polynomial.aeval_C _ a)).trans (hc a)
  · exact (congrArg l (Polynomial.aeval_X (R := k) _)).trans (hx 0)
  · exact (congrArg l (Polynomial.aeval_C _ a)).trans ((hc a).trans (RingHom.congr_fun h a))
  · exact (congrArg l (Polynomial.aeval_X (R := k) _)).trans (hx 1)
  · apply (RingHom.cancel_right (f := e.toRingEquiv.toRingHom) e.surjective).mp
    apply MvPolynomial.ringHom_ext
    · intro a
      change m (e (MvPolynomial.C a)) = l (e (MvPolynomial.C a))
      rw [← MvPolynomial.algebraMap_eq, e.commutes, hc]
      exact (congrArg m (Polynomial.aeval_C _ a)).symm.trans (RingHom.congr_fun hm.1 _)
    · intro j
      change m (e (MvPolynomial.X j)) = l (e (MvPolynomial.X j))
      rw [hx]
      fin_cases j
      · exact (congrArg m (Polynomial.aeval_X (R := k) _)).symm.trans (RingHom.congr_fun hm.1 _)
      · exact (congrArg m (Polynomial.aeval_X (R := k) _)).symm.trans (RingHom.congr_fun hm.2 _)

/-- The two projections present the chart as the product of two affine lines over k. -/
theorem hom_qsc_affine_product (i : I₄) :
    IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (homQscU k i)).toRingHom))
      (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (homQscV k i)).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) := by
  obtain ⟨e, hu, hv⟩ := hom_qsc_polynomial k i
  rw [← hu, ← hv]
  apply isPullback_Spec_map_isPushout
  refine { w := ?_, isColimit' := ?_ }
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact ((Polynomial.aeval (R := k) (e (MvPolynomial.X 0))).commutes a).trans
      ((Polynomial.aeval (R := k) (e (MvPolynomial.X 1))).commutes a).symm
  · refine ⟨PushoutCocone.isColimitAux' _ fun s => ?_⟩
    apply Classical.choice
    obtain ⟨l, hl, huniq⟩ := hom_qsc_product_lift k e s.inl.hom s.inr.hom
      (congrArg CommRingCat.Hom.hom s.condition)
    refine ⟨⟨CommRingCat.ofHom l, CommRingCat.hom_ext hl.1, CommRingCat.hom_ext hl.2,
      fun {m} hm hn => CommRingCat.hom_ext (huniq m.hom ?_)⟩⟩
    exact ⟨congrArg CommRingCat.Hom.hom hm, congrArg CommRingCat.Hom.hom hn⟩

/-- The same equation cuts out the kernel on every overlap. -/
theorem hom_qsc_overlap_kernel (i j : I₄) :
    RingHom.ker ((homQpgRestrict k).comp (homQpgOverlap k i j).val) =
      Ideal.span {Subalgebra.inclusion (show homQpgChart k i ≤ homQpgOverlap k i j from
        le_sup_left) (homQscEq k i)} := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change homQpgRestrict k a.val = 0 ↔ _
  rw [hom_qpg_restrict_eq_zero]
  constructor
  · rintro ⟨g, hg⟩
    let u := homQpgMono k (ofAdd (homQpgVec i))
    have he : a.val = (g * u) * homQpgLocal k i := by
      rw [hg, homQpgLocal, ofAdd_neg, map_inv, mul_mul_mul_comm, Units.mul_inv, mul_one, mul_comm]
    refine ⟨⟨g * u, hom_qpg_local_cancel i j _ (he ▸ a.property)⟩, ?_⟩
    exact Subtype.ext (he.trans (mul_comm _ _))
  · rintro ⟨b, rfl⟩
    change homQpgDiag k ∣ homQpgLocal k i * b.val
    exact (Dvd.intro _ rfl).trans (dvd_mul_right _ _)

/-- Extension of the chart ideal to the overlap, in either ordering.
Take T to be the displayed join or the same join with factors reversed. -/
theorem hom_qsc_map_kernel (i j : I₄) {T : Subalgebra k (HomQpgLaurent k)}
    (hT : T = homQpgOverlap k i j) (h : homQpgChart k i ≤ T) :
    Ideal.map (Subalgebra.inclusion h) (RingHom.ker ((homQpgRestrict k).comp
      (homQpgChart k i).val)) = RingHom.ker ((homQpgRestrict k).comp T.val) := by
  subst T
  rw [hom_qsc_kernel, Ideal.map_span, Set.image_singleton, hom_qsc_overlap_kernel]

/-- In the overlap ring, each coordinate stays fixed or becomes its inverse.
Formulate inversion by multiplication so no field is needed on the overlap. -/
theorem hom_qsc_transition (i j : I₄) :
    let L := Subalgebra.inclusion (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)
    let R := Subalgebra.inclusion (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)
    (if i.1 = j.1 then L (homQscU k i) = R (homQscU k j)
      else L (homQscU k i) * R (homQscU k j) = 1) ∧
    (if i.2 = j.2 then L (homQscV k i) = R (homQscV k j)
      else L (homQscV k i) * R (homQscV k j) = 1) := by
  have hs : ∀ c d : Fin 2, c ≠ d → homQpgSign c + homQpgSign d = 0 := by decide
  intro L R
  constructor
  · split
    next h =>
      apply Subtype.ext
      change AddMonoidAlgebra.single (homQpgSign i.1, 0) (1 : k) =
        AddMonoidAlgebra.single (homQpgSign j.1, 0) 1
      rw [h]
    next h =>
      apply Subtype.ext
      change AddMonoidAlgebra.single (homQpgSign i.1, 0) (1 : k) *
        AddMonoidAlgebra.single (homQpgSign j.1, 0) 1 = 1
      simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, hs _ _ h]
  · split
    next h =>
      apply Subtype.ext
      change AddMonoidAlgebra.single (0, homQpgSign i.2) (1 : k) =
        AddMonoidAlgebra.single (0, homQpgSign j.2) 1
      rw [h]
    next h =>
      apply Subtype.ext
      change AddMonoidAlgebra.single (0, homQpgSign i.2) (1 : k) *
        AddMonoidAlgebra.single (0, homQpgSign j.2) 1 = 1
      simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def, hs _ _ h]

section Localization

variable {k} (A : Subalgebra k (HomQpgLaurent k))

/-- Clear a power of s in the ambient Laurent ring. This also works when A
is already an overlap. -/
def homQscClear (s : A) : Subalgebra k (HomQpgLaurent k) where
  carrier := {z | ∃ n : ℕ, z * s.val ^ n ∈ A}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [pow_add, mul_mul_mul_comm]; exact A.mul_mem hn hm⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [add_mul, pow_add, ← mul_assoc, mul_comm (s.val ^ n), ← mul_assoc]
    exact A.add_mem (A.mul_mem hn (A.pow_mem s.property m)) (A.mul_mem hm (A.pow_mem s.property n))
  algebraMap_mem' c := ⟨0, by rw [pow_zero, mul_one]; exact A.algebraMap_mem c⟩

/-- Both generators on j become regular on i after just one multiplication.
This is the identity/inversion transition on each factor. -/
theorem hom_qsc_clear (i j : I₄) (h : homQpgChart k i ≤ A) :
    A ⊔ homQpgChart k j ≤ homQscClear A (Subalgebra.inclusion h (homQscDen k i j)) := by
  have hs : ∀ c d : Fin 2,
      HomQpgSide c c (((d : ℕ) : ℤ) - (c : ℕ)) ∧
      HomQpgSide c c (homQpgSign d + (((d : ℕ) : ℤ) - (c : ℕ))) := by
    unfold HomQpgSide homQpgSign
    decide
  refine sup_le (fun x hx => ⟨0, by rwa [pow_zero, mul_one]⟩) (Algebra.adjoin_le ?_)
  intro x hx
  refine ⟨1, ?_⟩
  change x * (homQscDen k i j : HomQpgLaurent k) ^ 1 ∈ A
  rw [pow_one, hom_qsc_den, hom_qpg_mono_val]
  apply h
  rw [← hom_qpg_overlap_self, hom_qpg_overlap_eq]
  rcases Set.mem_insert_iff.1 hx with rfl | hx
  · rw [AddMonoidAlgebra.single_mul_single, one_mul, hom_qpg_cone_single one_ne_zero]
    simp only [Prod.fst_add, Prod.snd_add, zero_add]
    exact ⟨(hs _ _).2, (hs _ _).1⟩
  · rw [Set.mem_singleton_iff] at hx
    rw [hx, AddMonoidAlgebra.single_mul_single, one_mul, hom_qpg_cone_single one_ne_zero]
    simp only [Prod.fst_add, Prod.snd_add, zero_add]
    exact ⟨(hs _ _).1, (hs _ _).2⟩

/-- Localization for the specific inclusion of two subalgebras. -/
def HomQscLoc {B : Subalgebra k (HomQpgLaurent k)} (h : A ≤ B) (s : A) : Prop :=
  letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
  IsLocalization.Away s B

theorem hom_qsc_of_clear {B : Subalgebra k (HomQpgLaurent k)}
    (h : A ≤ B) (s : A) (t : B) (hi : s.val * t.val = 1) (hc : B ≤ homQscClear A s) :
    HomQscLoc A h s := by
  unfold HomQscLoc
  letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
  refine IsLocalization.Away.mk s (isUnit_of_mul_eq_one _ t (Subtype.ext hi)) ?_ ?_
  · intro y
    obtain ⟨n, hn⟩ : ∃ n : ℕ, y.val * s.val ^ n ∈ A := hc y.property
    exact ⟨n, ⟨_, hn⟩, Subtype.ext rfl⟩
  · intro a b hab
    have he := Subalgebra.inclusion_injective h hab
    exact ⟨0, by rw [he]⟩

/-- Adding chart j amounts to localization at the explicit denominator
from chart i. Taking A to be chart i or a pair gives both levels. -/
theorem hom_qsc_localization (i j : I₄) (h : homQpgChart k i ≤ A) :
    HomQscLoc A (show A ≤ A ⊔ homQpgChart k j from le_sup_left)
      (Subalgebra.inclusion h (homQscDen k i j)) := by
  have h' : homQpgChart k j ≤ A ⊔ homQpgChart k j := le_sup_right
  refine hom_qsc_of_clear A (B := A ⊔ homQpgChart k j) le_sup_left _
    ⟨(homQscDen k j i).val, h' (homQscDen k j i).property⟩ ?_ (hom_qsc_clear A i j h)
  change (homQscDen k i j).val * (homQscDen k j i).val = 1
  exact hom_qsc_inv k i j

end Localization

section Schemes
variable {k} {A B C : Subalgebra k (HomQpgLaurent k)}

/-- Contravariant scheme arrow associated to restriction. -/
def homQscRes (h : A ≤ B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom)

theorem hom_qsc_comp (h : A ≤ B) (g : B ≤ C) :
    homQscRes g ≫ homQscRes h = homQscRes (h.trans g) := by
  unfold homQscRes
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem hom_qsc_id (h : A ≤ A) : homQscRes h = 𝟙 _ := by
  change Spec.map (𝟙 (CommRingCat.of A)) = _
  rw [Spec.map_id]

/-- On a chart the image of diagonal restriction is generated by the
two corresponding powers of t. On mixed charts this includes t and t⁻¹. -/
theorem hom_qsc_diagonal_range (i : I₄) :
    ((homQpgRestrict k).comp (homQpgChart k i).val).range = Algebra.adjoin k
      {AddMonoidAlgebra.single (homQpgSign i.1) 1,
        AddMonoidAlgebra.single (homQpgSign i.2) 1} := by
  rw [AlgHom.range_comp, Subalgebra.range_val, homQpgChart, AlgHom.map_adjoin,
    Set.image_insert_eq, Set.image_singleton, hom_qpg_restrict_single, hom_qpg_restrict_single,
    add_zero, zero_add]

/-- The closed affine subscheme obtained by restricting to the diagonal. -/
theorem hom_qsc_closed (i : I₄) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom
      ((homQpgRestrict k).comp (homQpgChart k i).val).rangeRestrict.toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ (AlgHom.rangeRestrict_surjective _)

theorem hom_qsc_open_of_loc (h : A ≤ B) (s : A) (hs : HomQscLoc A h s) :
    IsOpenImmersion (homQscRes h) := by
  letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsLocalization.Away s B := hs
  exact IsOpenImmersion.of_isLocalization (S := B) s

theorem hom_qsc_open (i j : I₄) (h : homQpgChart k i ≤ A) :
    IsOpenImmersion (homQscRes (show A ≤ A ⊔ homQpgChart k j from le_sup_left)) :=
  hom_qsc_open_of_loc _ _ (hom_qsc_localization A i j h)

end Schemes

set_option maxHeartbeats 650000 in
theorem hom_qsc_base_change {R S T P : Subalgebra k (HomQpgLaurent k)}
    (a : R ≤ S) (b : R ≤ T) (c : S ≤ P) (d : T ≤ P)
    (s : R) (ht : HomQscLoc R b s) (hp : HomQscLoc S c (Subalgebra.inclusion a s)) :
    IsPullback (homQscRes c) (homQscRes d) (homQscRes a) (homQscRes b) := by
  letI : Algebra R S := (Subalgebra.inclusion a).toRingHom.toAlgebra
  letI : Algebra R T := (Subalgebra.inclusion b).toRingHom.toAlgebra
  letI : Algebra R P := (Subalgebra.inclusion (a.trans c)).toRingHom.toAlgebra
  letI : Algebra S P := (Subalgebra.inclusion c).toRingHom.toAlgebra
  letI : Algebra T P := (Subalgebra.inclusion d).toRingHom.toAlgebra
  haveI : IsScalarTower R S P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R T P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization.Away s T := ht
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S (.powers s)) P := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact hp
  haveI := Algebra.isPushout_of_isLocalization (.powers s) T S P
  exact isPullback_Spec_map_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R S T P)

/-- Each triple uses the subalgebra generated by its three charts. -/
def homQscTriple (i j l : I₄) : Subalgebra k (HomQpgLaurent k) :=
  homQpgOverlap k i j ⊔ homQpgChart k l

theorem hom_qsc_third (i j l : I₄) :
    homQpgOverlap k i l ≤ homQscTriple k i j l :=
  sup_le (le_sup_left.trans le_sup_left) le_sup_right

/-- The triple is the actual intersection of the two principal opens
inside the affine scheme for i. -/
theorem hom_qsc_pullback (i j l : I₄) :
    IsPullback
      (homQscRes (show homQpgOverlap k i j ≤ homQscTriple k i j l from le_sup_left))
      (homQscRes (hom_qsc_third k i j l))
      (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left))
      (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i l from le_sup_left)) := by
  refine hom_qsc_base_change k _ _ _ _ (homQscDen k i l) ?_ ?_
  · exact hom_qsc_localization (homQpgChart k i) i l le_rfl
  · exact hom_qsc_localization (homQpgOverlap k i j) i l le_sup_left

/-- Rotate the three charts by first expressing their intersection
as the spectrum of the triple ring. -/
theorem hom_qsc_rotate_le (i j l : I₄) :
    homQscTriple k j l i ≤ homQscTriple k i j l := by
  unfold homQscTriple homQpgOverlap
  exact le_of_eq (by ac_rfl)

def homQscRotate (i j l : I₄) :=
  (hom_qsc_pullback k i j l).isoPullback.inv ≫
  homQscRes (hom_qsc_rotate_le k i j l) ≫
  (hom_qsc_pullback k j l i).isoPullback.hom

theorem hom_qsc_cycle (i j l : I₄) :
    homQscRotate k i j l ≫ homQscRotate k j l i ≫ homQscRotate k l i j = 𝟙 _ := by
  unfold homQscRotate
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (homQscRes _) (homQscRes _), hom_qsc_comp,
    ← Category.assoc (homQscRes _) (homQscRes _), hom_qsc_comp, hom_qsc_id,
    Category.id_comp, Iso.inv_hom_id]

theorem hom_qsc_glue_face (i j l : I₄) :
    homQscRotate k i j l ≫ pullback.snd _ _ = pullback.fst _ _ ≫
      homQscRes (show homQpgOverlap k j i ≤ homQpgOverlap k i j from le_of_eq (sup_comm _ _)) := by
  unfold homQscRotate
  rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd, hom_qsc_comp,
    ← (hom_qsc_pullback k i j l).isoPullback_inv_fst, Category.assoc, hom_qsc_comp]

theorem hom_qsc_self (i : I₄) :
    IsIso (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i i from le_sup_left)) := by
  refine ⟨homQscRes (le_of_eq (hom_qpg_overlap_self (k := k) i)), ?_, ?_⟩ <;>
    rw [hom_qsc_comp, hom_qsc_id]

/-- Actual scheme gluing data. We use ULift to match the universe of k. -/
def homQscGlue : Scheme.GlueData.{u} where
  J := ULift.{u} I₄
  U i := Spec (.of (homQpgChart k i.down))
  V x := Spec (.of (homQpgOverlap k x.1.down x.2.down))
  f i j := homQscRes le_sup_left
  f_open i j := hom_qsc_open i.down j.down le_rfl
  f_mono i j := by
    haveI := hom_qsc_open (k := k) (A := homQpgChart k i.down) i.down j.down le_rfl
    infer_instance
  f_id i := hom_qsc_self k i.down
  t i j := homQscRes (le_of_eq (sup_comm _ _))
  t_id _ := hom_qsc_id _
  t' i j l := homQscRotate k i.down j.down l.down
  t_fac i j l := hom_qsc_glue_face k i.down j.down l.down
  cocycle i j l := hom_qsc_cycle k i.down j.down l.down

/-- Open cover of the scheme so constructed. -/
def homQscCover : (homQscGlue k).glued.OpenCover :=
  (homQscGlue k).openCover

section Comparison

variable (F : Type u) [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

/-- Comparison with the image under the Laurent inclusion. -/
def homQscModel (A : Subalgebra k (HomQpgLaurent k)) :
    A ≃ₐ[k] A.map (homQpgIncl k F) :=
  A.equivMapOfInjective _ (hom_qpg_incl_injective k F)

/-- On the scheme side the inverse ring map gives the arrow to the model. -/
def homQscToModel (A : Subalgebra k (HomQpgLaurent k)) :
    Spec (.of A) ≅ Spec (.of (A.map (homQpgIncl k F))) :=
  (Scheme.Spec.mapIso (homQscModel k F A).toRingEquiv.toCommRingCatIso.op).symm

/-- Naturality on every face, in particular every pair-to-triple restriction. -/
theorem hom_qsc_square {A B : Subalgebra k (HomQpgLaurent k)} (h : A ≤ B) :
    homQscRes h ≫ (homQscToModel k F A).hom =
      (homQscToModel k F B).hom ≫
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
          (Subalgebra.map_mono (f := homQpgIncl k F) h)).toRingHom) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  change Spec.map (CommRingCat.ofHom (homQscModel k F B).toRingEquiv.toRingHom) ≫
    homQscRes h = _ ≫ Spec.map (CommRingCat.ofHom (homQscModel k F A).toRingEquiv.toRingHom)
  unfold homQscRes
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rfl

def homQscChartIso (i : I₄) : homQpgChart k i ≃ₐ[k] (homQpgX4 k F).ring i i :=
  (Subalgebra.equivOfEq _ _ (hom_qpg_overlap_self i).symm).trans
    (homQscModel k F (homQpgOverlap k i i))

def homQscPairIso (i j : I₄) : homQpgOverlap k i j ≃ₐ[k] (homQpgX4 k F).ring i j :=
  homQscModel k F (homQpgOverlap k i j)

theorem hom_qsc_model_equation (i : I₄) :
    (homQscChartIso k F i (homQscEq k i) : F) = homQpgLocalF k F i :=
  (hom_qpg_localF_val i).symm

/-- #48 indexes only pairs, so we form the triple by adjoining both pair rings. -/
def homQscTripleIso (i j l : I₄) : homQscTriple k i j l ≃ₐ[k]
    ↥((homQpgX4 k F).ring i j ⊔ (homQpgX4 k F).ring i l) :=
  (homQscModel k F (homQscTriple k i j l)).trans (Subalgebra.equivOfEq _ _ (by
    change _ = (homQpgOverlap k i j).map (homQpgIncl k F) ⊔
      (homQpgOverlap k i l).map (homQpgIncl k F)
    rw [← Algebra.map_sup]
    have he : homQscTriple k i j l = homQpgOverlap k i j ⊔ homQpgOverlap k i l := by
      unfold homQscTriple homQpgOverlap
      exact le_antisymm (sup_le le_sup_left (le_sup_right.trans le_sup_right))
        (sup_le le_sup_left (hom_qsc_third k i j l))
    rw [he]))

theorem hom_qsc_natural {A B : Subalgebra k (HomQpgLaurent k)}
    (h : A ≤ B) (x : A) :
    homQscModel k F B (Subalgebra.inclusion h x) =
      Subalgebra.inclusion (Subalgebra.map_mono (f := homQpgIncl k F) h)
        (homQscModel k F A x) := by
  apply Subtype.ext
  simp only [homQscModel, Subalgebra.coe_equivMapOfInjective_apply, Subalgebra.coe_inclusion]

/-- The map out of actual sections on a chart, pair or triple. -/
def homQscSections (A : Subalgebra k (HomQpgLaurent k)) :
    Γ(Spec (.of A), ⊤) ≅ CommRingCat.of (A.map (homQpgIncl k F)) :=
  Scheme.ΓSpecIso (.of A) ≪≫ (homQscModel k F A).toRingEquiv.toCommRingCatIso

theorem hom_qsc_sections {A B : Subalgebra k (HomQpgLaurent k)} (h : A ≤ B) :
    (homQscRes h).appTop ≫ (homQscSections k F B).hom =
      (homQscSections k F A).hom ≫ CommRingCat.ofHom
        (Subalgebra.inclusion (Subalgebra.map_mono (f := homQpgIncl k F) h)).toRingHom := by
  unfold homQscSections homQscRes
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, Scheme.ΓSpecIso_naturality,
    Category.assoc, Category.assoc]
  exact congrArg (fun f => (Scheme.ΓSpecIso (.of A)).hom ≫ f) (by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact hom_qsc_natural k F h x)

/-- The two legs of a pair coincide with the model's left and right
inclusions. We use the self-overlap as the chart, as in #48. -/
theorem hom_qsc_pair (i j : I₄)
    (a : homQpgOverlap k i i) (b : homQpgOverlap k j j) :
    let L : homQpgOverlap k i i ≤ homQpgOverlap k i j :=
      (hom_qpg_overlap_self i).le.trans le_sup_left
    let R : homQpgOverlap k j j ≤ homQpgOverlap k i j :=
      (hom_qpg_overlap_self j).le.trans le_sup_right
    homQscPairIso k F i j (Subalgebra.inclusion L a) =
      Subalgebra.inclusion ((homQpgX4 k F).left i j) (homQscPairIso k F i i a) ∧
    homQscPairIso k F i j (Subalgebra.inclusion R b) =
      Subalgebra.inclusion ((homQpgX4 k F).right i j) (homQscPairIso k F j j b) := by
  intro L R
  exact ⟨hom_qsc_natural k F L a, hom_qsc_natural k F R b⟩

/-- Both restrictions to the triple are exactly the inclusions of
the two #48 rings into the image of the triple ring. -/
theorem hom_qsc_triple (i j l : I₄) (a : homQpgOverlap k i j) (b : homQpgOverlap k i l) :
    let L : homQpgOverlap k i j ≤ homQscTriple k i j l := le_sup_left
    let R : homQpgOverlap k i l ≤ homQscTriple k i j l := hom_qsc_third k i j l
    homQscModel k F (homQscTriple k i j l) (Subalgebra.inclusion L a) =
      Subalgebra.inclusion (Subalgebra.map_mono (f := homQpgIncl k F) L)
        (homQscPairIso k F i j a) ∧
    homQscModel k F (homQscTriple k i j l) (Subalgebra.inclusion R b) =
      Subalgebra.inclusion (Subalgebra.map_mono (f := homQpgIncl k F) R)
        (homQscPairIso k F i l b) := by
  intro L R
  exact ⟨hom_qsc_natural k F L a, hom_qsc_natural k F R b⟩

end Comparison
end
end Manin
