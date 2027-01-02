import Manin.HomQuadricGlobalCanonical
import Manin.HomQuadricSchemeMetric

/-!
# The induced height on the split quadric

We compute the fibers of the glued lines in #76 by
the universal property for sections near a field-valued point. We prove
the signed tensor comparison, the pointwise linear action, the induced
max metric and the product formula for the global section. A common
finite-type model supplies the lattice at every finite place. The last section
gives a conditional application to independently defined sheaves. The local
comparisons for the relative Kähler determinant and diagonal ideal remain open.
-/

/-! ## Field-valued points of the product -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
variable {i j : I₄} {p q : Fin 2 → K}

omit [Algebra k K] in
theorem hom_qip_ratio (p : Fin 2 → K) (c a : Fin 2) (h : c ≠ a) :
    (p 1 / p 0) ^ homQpgSign c = p a / p c := by
  fin_cases c <;> fin_cases a
  · exact (h rfl).elim
  · exact zpow_one _
  · exact (zpow_neg_one _).trans (inv_div _ _)
  · exact (h rfl).elim

/-- Evaluate either homogeneous coordinate in the row frame, including zero values. -/
theorem hom_qip_u (hi : HomQpgOn i p q) (a : Fin 2) :
    homQsmEval k hi (if i.1 = a then 1 else homQscU k i) = p a / p i.1 := by
  split
  next ha => rw [map_one, ← ha, div_self hi.1]
  next ha =>
    exact (hom_qpg_value_single p q (homQpgSign i.1, 0) (1 : k)).trans (by
      simp only [one_smul, zpow_zero, mul_one]
      exact hom_qip_ratio p i.1 a ha)

theorem hom_qip_v (hi : HomQpgOn i p q) (a : Fin 2) :
    homQsmEval k hi (if i.2 = a then 1 else homQscV k i) = q a / q i.2 := by
  split
  next ha => rw [map_one, ← ha, div_self hi.2]
  next ha =>
    exact (hom_qpg_value_single p q (0, homQpgSign i.2) (1 : k)).trans (by
      simp only [one_smul, zpow_zero, one_mul]
      exact hom_qip_ratio q i.2 a ha)

theorem hom_qip_den (hi : HomQpgOn i p q) (j : I₄) :
    homQsmEval k hi (homQscDen k i j) = homQcmT i j p q := by
  rw [homQscDen, map_mul, hom_qip_u, hom_qip_v, homQcmT]

theorem hom_qip_ext {A : Type u} [CommRing A] [Algebra k A]
    (e : MvPolynomial (Fin 2) k ≃ₐ[k] A) (f g : A →ₐ[k] K)
    (hu : f (e (MvPolynomial.X 0)) = g (e (MvPolynomial.X 0)))
    (hv : f (e (MvPolynomial.X 1)) = g (e (MvPolynomial.X 1))) : f = g := by
  have h : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro a
    fin_cases a
    · exact hu
    · exact hv
  apply AlgHom.ext
  intro z
  obtain ⟨y, rfl⟩ := e.surjective z
  exact DFunLike.congr_fun h y

/-- Every algebra hom on the chart is the evaluation on two normalized rows. -/
theorem hom_qip_eval (f : homQpgChart k i →ₐ[k] K) :
    ∃ (p q : Fin 2 → K) (hi : HomQpgOn i p q), f = homQsmEval k hi := by
  let p := fun a : Fin 2 => if i.1 = a then (1 : K) else f (homQscU k i)
  let q := fun a : Fin 2 => if i.2 = a then (1 : K) else f (homQscV k i)
  have hi : HomQpgOn i p q := by simp [HomQpgOn, p, q]
  refine ⟨p, q, hi, ?_⟩
  obtain ⟨e, hu, hv⟩ := hom_qsc_polynomial k i
  have hd : ∀ c : Fin 2, c ≠ c + 1 := by decide
  refine hom_qip_ext k e _ _ ?_ ?_
  · rw [hu]
    have ht := hom_qip_u k hi (i.1 + 1)
    rw [if_neg (hd i.1), show p (i.1 + 1) = f (homQscU k i) from if_neg (hd i.1),
      show p i.1 = 1 from if_pos rfl, div_one] at ht
    exact ht.symm
  · rw [hv]
    have ht := hom_qip_v k hi (i.2 + 1)
    rw [if_neg (hd i.2), show q (i.2 + 1) = f (homQscV k i) from if_neg (hd i.2),
      show q i.2 = 1 from if_pos rfl, div_one] at ht
    exact ht.symm

theorem hom_qip_lift {X : Scheme.{u}} {A : Type u} [CommRing A] [Algebra k A]
    (x : Spec (.of K) ⟶ X) (s : X ⟶ Spec (.of k))
    (hx : x ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (c : Spec (.of A) ⟶ X) [IsOpenImmersion c]
    (hc : c ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (hi : x.base default ∈ Set.range c.base) :
    ∃ f : A →ₐ[k] K, x = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ c := by
  have h : Set.range x.base ⊆ Set.range c.base := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z default]
    exact hi
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift c x h)
  have he : Spec.map φ ≫ c = x := by rw [hφ, IsOpenImmersion.lift_fac]
  rw [← he, Category.assoc, hc, ← Spec.map_comp, Spec.map_injective.eq_iff] at hx
  let f : A →ₐ[k] K :=
    { φ.hom with
      commutes' := fun a => CategoryTheory.congr_fun hx a }
  exact ⟨f, he.symm⟩

/-- The row model covers all K-points of the actual product over k. -/
theorem hom_qip_exists (x : Spec (.of K) ⟶ homQpsX k)
    (hx : x ≫ homQpsStructure k = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    ∃ (i : I₄) (p q : Fin 2 → K) (hi : HomQpgOn i p q), x = homQsmPoint k hi := by
  obtain ⟨i, hi⟩ := hom_qps_cover k (x.base default)
  obtain ⟨f, hf⟩ := hom_qip_lift k (A := homQpgChart k i) x _ hx (homQpsChart k i)
    (hom_qps_chart_base k i) hi
  obtain ⟨p, q, hp, rfl⟩ := hom_qip_eval k f
  exact ⟨i, p, q, hp, hf⟩

/-- Admissibility agrees exactly with membership in the scheme chart. -/
theorem hom_qip_mem (hi : HomQpgOn i p q) (j : I₄) (z : Spec (.of K)) :
    (homQsmPoint k hi).base z ∈ homQgcOpen k j ↔ HomQpgOn j p q := by
  constructor
  · intro hm
    have h := hom_qps_intersection k i j
      (PrimeSpectrum.comap (homQsmEval k hi).toRingHom z) hm
    rw [hom_qps_pair_range] at h
    change PrimeSpectrum.comap (homQsmEval k hi).toRingHom z ∈
      PrimeSpectrum.basicOpen (homQscDen k i j) at h
    rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
      Ideal.eq_bot_of_prime z.asIdeal, Ideal.mem_bot] at h
    change homQsmEval k hi (homQscDen k i j) ≠ 0 at h
    rw [hom_qip_den, homQcmT] at h
    exact ⟨fun hp => h (by rw [hp, zero_div, zero_mul]),
      fun hq => h (by rw [hq, zero_div, mul_zero])⟩
  · intro hj
    rw [hom_qsm_point k hi hj]
    exact ⟨PrimeSpectrum.comap (homQsmEval k hj).toRingHom z, rfl⟩

omit [Algebra k K] in
theorem hom_qip_row {c : Fin 2} (hp : p c ≠ 0) (hq : q c ≠ 0)
    (h : ∀ a, p a / p c = q a / q c) : ∃ s : Kˣ, q = (s : K) • p := by
  refine ⟨Units.mk0 (q c / p c) (div_ne_zero hq hp), funext fun a => ?_⟩
  change q a = (q c / p c) * p a
  rw [div_mul_eq_mul_div, eq_div_iff hp, mul_comm (q c)]
  exact ((div_eq_div_iff hp hq).mp (h a)).symm

theorem hom_qip_cancel {X : Scheme.{u}} {A : Type u} [CommRing A] [Algebra k A]
    (c : Spec (.of A) ⟶ X) [Mono c] (f g : A →ₐ[k] K)
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ c =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ c) : f = g := by
  rw [cancel_mono, Spec.map_injective.eq_iff] at h
  exact AlgHom.ext fun a => CategoryTheory.congr_fun h a

/-- Equality of scheme-valued points forces independent rescaling of both rows. -/
theorem hom_qip_scale {p' q' : Fin 2 → K} (hi : HomQpgOn i p q) (hj : HomQpgOn j p' q')
    (h : homQsmPoint k hi = homQsmPoint k hj) :
    ∃ s t : Kˣ, p' = (s : K) • p ∧ q' = (t : K) • q := by
  have hi' : HomQpgOn i p' q' := by
    rw [← hom_qip_mem k hj i default, ← h, hom_qip_mem]
    exact hi
  rw [hom_qsm_point k hj hi'] at h
  have he := hom_qip_cancel k (homQpsChart k i) (homQsmEval k hi) (homQsmEval k hi') h
  obtain ⟨s, hs⟩ := hom_qip_row hi.1 hi'.1 fun a => by
    rw [← hom_qip_u k hi, ← hom_qip_u k hi', he]
  obtain ⟨t, ht⟩ := hom_qip_row hi.2 hi'.2 fun a => by
    rw [← hom_qip_v k hi, ← hom_qip_v k hi', he]
  exact ⟨s, t, hs, ht⟩

end
end Manin

/-! ## The simultaneous right action on points -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Matrix
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2

/-- All scheme-valued points over the specified embedding of k in K. -/
abbrev HomQipOver (k K : Type u) [Field k] [Field K] [Algebra k K] :=
  {x : Spec (.of K) ⟶ homQpsX k //
    x ≫ homQpsStructure k = Spec.map (CommRingCat.ofHom (algebraMap k K))}

section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    {i j : I₄} {p q : Fin 2 → K}

/-- The graph of the simultaneous right action, described by rows. -/
def HomQipMoves (x : Spec (.of K) ⟶ homQpsX k) (g : SpecialLinearGroup (Fin 2) K)
    (y : Spec (.of K) ⟶ homQpsX k) : Prop :=
  ∃ (p q : Fin 2 → K) (i j : I₄) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)),
    x = homQsmPoint k hi ∧ y = homQsmPoint k hj

omit [Algebra k K] in
theorem hom_qip_target (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q) :
    ∃ j, HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1) := by
  have h (r : Fin 2 → K) (c : Fin 2) (hc : r c ≠ 0) : ∃ d, (r ᵥ* g.1) d ≠ 0 := by
    by_contra! hz
    have he : r ᵥ* g.1 = 0 := funext hz
    exact hc (by rw [← hom_ohc_vec_cancel r g, he, zero_vecMul]; rfl)
  obtain ⟨a, ha⟩ := h p i.1 hi.1
  obtain ⟨b, hb⟩ := h q i.2 hi.2
  exact ⟨(a,b), ha, hb⟩

theorem hom_qip_rescale {p' q' : Fin 2 → K} (hi : HomQpgOn i p q) (hj : HomQpgOn j p' q')
    (s t : Kˣ) (hp : p' = (s : K) • p) (hq : q' = (t : K) • q) :
    homQsmPoint k hj = homQsmPoint k hi := by
  subst p' q'
  exact hom_qsm_point_scale k s t hi hj

theorem hom_qip_moves_unique {x y z : Spec (.of K) ⟶ homQpsX k}
    (g : SpecialLinearGroup (Fin 2) K) (hy : HomQipMoves k x g y) (hz : HomQipMoves k x g z) :
    y = z := by
  obtain ⟨p, q, i, j, hi, hj, hx, rfl⟩ := hy
  obtain ⟨p', q', l, m, hl, hm, hx', rfl⟩ := hz
  obtain ⟨s, t, hp, hq⟩ := hom_qip_scale k hi hl (hx.symm.trans hx')
  exact (hom_qip_rescale k hj hm s t (by rw [hp, vecMul_smul]) (by rw [hq, vecMul_smul])).symm

theorem hom_qip_right_exists (x : Spec (.of K) ⟶ homQpsX k)
    (hx : x ≫ homQpsStructure k = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (g : SpecialLinearGroup (Fin 2) K) :
    ∃! y : HomQipOver k K, HomQipMoves k x g y.val := by
  obtain ⟨i, p, q, hi, he⟩ := hom_qip_exists k x hx
  obtain ⟨j, hj⟩ := hom_qip_target g hi
  let y : HomQipOver k K := ⟨homQsmPoint k hj, hom_qsm_base k hj⟩
  have hy : HomQipMoves k x g y.val := ⟨p, q, i, j, hi, hj, he, rfl⟩
  exact ⟨y, hy, fun _ hz => Subtype.ext (hom_qip_moves_unique k g hz hy)⟩

def homQipRight (x : HomQipOver k K) (g : SpecialLinearGroup (Fin 2) K) : HomQipOver k K :=
  (hom_qip_right_exists k x.val x.property g).exists.choose

theorem hom_qip_moves (x : HomQipOver k K) (g : SpecialLinearGroup (Fin 2) K) :
    HomQipMoves k x.val g (homQipRight k x g).val :=
  (hom_qip_right_exists k x.val x.property g).exists.choose_spec

/-- The unique action on points can be computed in any source and target charts. -/
theorem hom_qip_right (x : HomQipOver k K) (g : SpecialLinearGroup (Fin 2) K)
    (hi : HomQpgOn i p q) (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (hx : x.val = homQsmPoint k hi) :
    (homQipRight k x g).val = homQsmPoint k hj :=
  hom_qip_moves_unique k g (hom_qip_moves k x g) ⟨p, q, i, j, hi, hj, hx, rfl⟩

theorem hom_qip_right_one (x : HomQipOver k K) : homQipRight k x 1 = x := by
  obtain ⟨i, p, q, hi, hx⟩ := hom_qip_exists k x.val x.property
  have hj : HomQpgOn i (p ᵥ* (1 : SpecialLinearGroup (Fin 2) K).1)
      (q ᵥ* (1 : SpecialLinearGroup (Fin 2) K).1) := by
    simpa only [SpecialLinearGroup.coe_one, vecMul_one] using hi
  apply Subtype.ext
  rw [hom_qip_right k x 1 hi hj hx]
  simpa only [SpecialLinearGroup.coe_one, vecMul_one] using hx.symm

theorem hom_qip_right_mul (x : HomQipOver k K) (g h : SpecialLinearGroup (Fin 2) K) :
    homQipRight k (homQipRight k x g) h = homQipRight k x (g * h) := by
  obtain ⟨p, q, i, j, hi, hj, hx, hy⟩ := hom_qip_moves k x g
  obtain ⟨l, hl⟩ := hom_qip_target h hj
  have hm : HomQpgOn l (p ᵥ* (g * h).1) (q ᵥ* (g * h).1) := by
    simpa only [SpecialLinearGroup.coe_mul, vecMul_vecMul] using hl
  apply Subtype.ext
  rw [hom_qip_right k _ h hj hl hy, hom_qip_right k x (g * h) hi hm hx]
  simp only [SpecialLinearGroup.coe_mul, vecMul_vecMul]

/-- Right action as a left action of the opposite group. -/
def homQipAction (K : Type u) [Field K] [Algebra k K] :
    MulAction (SpecialLinearGroup (Fin 2) K)ᵐᵒᵖ (HomQipOver k K) where
  smul g x := homQipRight k x g.unop
  one_smul x := hom_qip_right_one k x
  mul_smul g h x := (hom_qip_right_mul k x h.unop g.unop).symm

end
end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
variable {X : Scheme.{u}} {O : I₄ → X.Opens} {K : Type u} [Field K]
    (T : HomQgcLaw O) (x : Spec (.of K) ⟶ X) {i j : I₄} {U V W : X.Opens}

/-! ## The fiber as linear functionals on sections of the dual near a point -/

def HomQihOn (W : X.Opens) := Set.range x.base ⊆ (W : Set X)

theorem hom_qih_inf (a : HomQihOn x U) (b : HomQihOn x V) : HomQihOn x (U ⊓ V) :=
  fun _ hp => ⟨a hp, b hp⟩

theorem hom_qih_up (a : HomQihOn x V) (h : V ≤ W) : HomQihOn x W :=
  fun _ hp => h (a hp)

def homQihEval (a : HomQihOn x W) : Γ(X,W) →+* K :=
  (x.appLE W ⊤ (fun z _ => a ⟨z,rfl⟩) ≫ (Scheme.ΓSpecIso (.of K)).hom).hom

theorem hom_qih_eval_res (h : V ≤ W) (a : HomQihOn x V) (r : Γ(X,W)) :
    homQihEval x a (homQgcRes h r) = homQihEval x (hom_qih_up x a h) r :=
  CategoryTheory.congr_fun (x.map_appLE_assoc (U := V) (V := ⊤) (fun p _ => a ⟨p,rfl⟩)
    (homOfLE h).op (Scheme.ΓSpecIso (.of K)).hom) r

/-- A vector acts on sections of the dual on every neighborhood. Scalar
action is through the given point, and shrinking a representative is immaterial. -/
def homQihProbes :
    Submodule K (∀ W : {W : X.Opens // HomQihOn x W}, HomQgcSec (homQgcDual T) W.val → K) where
  carrier := {z |
    (∀ (W : X.Opens) (a : HomQihOn x W) s t, z ⟨W,a⟩ (s+t) = z ⟨W,a⟩ s + z ⟨W,a⟩ t) ∧
    (∀ (W : X.Opens) (a : HomQihOn x W) (r : Γ(X,W)) s,
      z ⟨W,a⟩ (r • s) = homQihEval x a r * z ⟨W,a⟩ s) ∧
    ∀ (W V : X.Opens) (h : V ≤ W) (a : HomQihOn x V) s,
      z ⟨V,a⟩ (homQgcRestrict (homQgcDual T) h s) = z ⟨W,hom_qih_up x a h⟩ s}
  zero_mem' := by
    exact ⟨fun _ _ _ _ => (zero_add _).symm, fun _ _ _ _ => (mul_zero _).symm,
      fun _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨fa,fs,fn'⟩ ⟨ga,gs,gn⟩
    refine ⟨?_,?_,?_⟩
    · intro W a s t
      simp only [Pi.add_apply, fa, ga, add_add_add_comm (f ⟨W,a⟩ s) (f ⟨W,a⟩ t)]
    · intro W a r s
      simp only [Pi.add_apply, fs, gs, mul_add]
    · intro W V h a s
      simp only [Pi.add_apply, fn', gn]
  smul_mem' := by
    rintro r f ⟨fa,fs,fn'⟩
    refine ⟨?_,?_,?_⟩
    · intro W a s t
      simp only [Pi.smul_apply, smul_eq_mul, fa, mul_add]
    · intro W a q s
      simp only [Pi.smul_apply, smul_eq_mul, fs]
      exact mul_left_comm _ _ _
    · intro W V h a s
      simp only [Pi.smul_apply, fn']

abbrev HomQihFiber := ↥(homQihProbes T x)

def homQihVector (a : HomQihOn x (O i)) (v : K) : HomQihFiber T x :=
  ⟨fun w s => homQihEval x (hom_qih_inf x w.property a) (s.val i) * v, by
    refine ⟨?_,?_,?_⟩
    · intro W b s t
      exact (congrArg (· * v) (map_add (homQihEval x (hom_qih_inf x b a))
        (s.val i) (t.val i))).trans (add_mul _ _ _)
    · intro W b r s
      change homQihEval x (hom_qih_inf x b a) ((r • s).val i) * v = _
      rw [hom_qgc_smul, map_mul, hom_qih_eval_res, mul_assoc]
    · intro W V h b s
      exact congrArg (· * v) (hom_qih_eval_res x (inf_le_inf h le_rfl)
        (hom_qih_inf x b a) (s.val i))⟩

def homQihDualFrame (i : I₄) : HomQgcSec (homQgcDual T) (O i) :=
  (homQgcLocal (homQgcDual T) (le_refl (O i))).symm 1

theorem hom_qih_expand (s : HomQgcSec (homQgcDual T) W) (i : I₄) :
    homQgcRestrict (homQgcDual T) (show W ⊓ O i ≤ W from inf_le_left) s =
      s.val i • homQgcRestrict (homQgcDual T) inf_le_right (homQihDualFrame T i) := by
  apply (homQgcLocal (homQgcDual T) (show W ⊓ O i ≤ O i from inf_le_right)).injective
  rw [hom_qgc_coord, hom_qgc_id, map_smul, hom_qgc_local_res _ le_rfl inf_le_right,
    homQihDualFrame, LinearEquiv.apply_symm_apply, map_one, smul_eq_mul, mul_one]

theorem hom_qih_action (a : HomQihOn x (O i)) (z : HomQihFiber T x)
    (b : HomQihOn x W) (s : HomQgcSec (homQgcDual T) W) :
    z.val ⟨W,b⟩ s = homQihEval x (hom_qih_inf x b a) (s.val i) *
      z.val ⟨O i,a⟩ (homQihDualFrame T i) := by
  rw [← z.property.2.2 W _ inf_le_left (hom_qih_inf x b a) s, hom_qih_expand,
    z.property.2.1, z.property.2.2]

def homQihCoord (a : HomQihOn x (O i)) : HomQihFiber T x ≃ₗ[K] K where
  toFun z := z.val ⟨O i,a⟩ (homQihDualFrame T i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := homQihVector T x a
  left_inv z := Subtype.ext (funext fun w => funext fun s =>
    (hom_qih_action T x a z w.property s).symm)
  right_inv v := by
    change homQihEval x (hom_qih_inf x a a) ((homQihDualFrame T i).val i) * v = v
    rw [← hom_qih_eval_res x (le_inf le_rfl le_rfl) a]
    change homQihEval x a (homQgcLocal (homQgcDual T) le_rfl (homQihDualFrame T i)) * v = _
    rw [homQihDualFrame, LinearEquiv.apply_symm_apply, map_one, one_mul]

theorem hom_qih_local (a : HomQihOn x (O i)) (z : HomQihFiber T x)
    (b : HomQihOn x W) (h : W ≤ O i) (s : HomQgcSec (homQgcDual T) W) :
    z.val ⟨W,b⟩ s = homQihEval x b (homQgcLocal (homQgcDual T) h s) * homQihCoord T x a z := by
  rw [hom_qih_action T x a z b s, ← hom_qih_eval_res x (le_inf le_rfl h) b]
  rfl

theorem hom_qih_change (a : HomQihOn x (O i)) (b : HomQihOn x (O j)) (z : HomQihFiber T x) :
    homQihCoord T x b z = homQihEval x (hom_qih_inf x a b)
      (T.t (O i ⊓ O j) i j inf_le_left inf_le_right) * homQihCoord T x a z := by
  let s := (homQgcLocal (homQgcDual T) (show O i ⊓ O j ≤ O j from inf_le_right)).symm 1
  have hs : homQgcLocal (homQgcDual T) inf_le_right s = 1 := LinearEquiv.apply_symm_apply _ _
  have e := (hom_qih_local T x b z (hom_qih_inf x a b) inf_le_right s).symm.trans
    (hom_qih_local T x a z (hom_qih_inf x a b) inf_le_left s)
  rw [hom_qgc_change _ inf_le_right inf_le_left, hs, mul_one, map_one, one_mul] at e
  exact e

/-- Evaluate a section on a neighborhood in a chart through the point. -/
def homQihSection (a : HomQihOn x (O i)) (b : HomQihOn x W) (s : HomQgcSec T W) :
    HomQihFiber T x :=
  (homQihCoord T x a).symm (homQihEval x (hom_qih_inf x b a) (s.val i))

theorem hom_qih_section_value (a : HomQihOn x (O i)) (b : HomQihOn x W) (s : HomQgcSec T W)
    (c : HomQihOn x (O j)) :
    homQihCoord T x c (homQihSection T x a b s) = homQihEval x (hom_qih_inf x b c) (s.val j) := by
  rw [hom_qih_change T x a c, homQihSection, LinearEquiv.apply_symm_apply]
  let d := hom_qih_inf x b (hom_qih_inf x a c)
  have e := congrArg (homQihEval x d) (s.property _ inf_le_left i j
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
  rw [map_mul, hom_qih_eval_res, hom_qih_eval_res,
    ← T.res (show W ⊓ (O i ⊓ O j) ≤ O i ⊓ O j from inf_le_right)
      i j inf_le_left inf_le_right, hom_qih_eval_res] at e
  exact e.symm

theorem hom_qih_section_independent (a : HomQihOn x (O i)) (b : HomQihOn x W)
    (s : HomQgcSec T W) (c : HomQihOn x (O j)) :
    homQihSection T x a b s = homQihSection T x c b s :=
  (homQihCoord T x c).injective ((hom_qih_section_value T x a b s c).trans
    (hom_qih_section_value T x c b s c).symm)

theorem hom_qih_section_res (a : HomQihOn x (O i)) (h : V ≤ W) (b : HomQihOn x V)
    (s : HomQgcSec T W) :
    homQihSection T x a b (homQgcRestrict T h s) = homQihSection T x a (hom_qih_up x b h) s := by
  apply (homQihCoord T x a).injective
  rw [hom_qih_section_value, hom_qih_section_value]
  exact hom_qih_eval_res x (inf_le_inf h le_rfl) (hom_qih_inf x b a) (s.val i)

theorem hom_qih_section_local (a : HomQihOn x (O i)) (b : HomQihOn x W)
    (s : HomQgcSec T W) (h : W ≤ O j) :
    homQihCoord T x (hom_qih_up x b h) (homQihSection T x a b s) =
      homQihEval x b (homQgcLocal T h s) := by
  rw [hom_qih_section_value]
  exact (hom_qih_eval_res x (le_inf le_rfl h) b (s.val j)).symm

/-- The signed global comparison on fibers in a chosen chart. -/
def homQihGlobal (a : HomQihOn x (O i)) : HomQihFiber (homQgcTwist T) x ≃ₗ[K] HomQihFiber T x :=
  (homQihCoord (homQgcTwist T) x a).trans
    ((LinearEquiv.smulOfUnit (homQcsEps K i)).trans (homQihCoord T x a).symm)

theorem hom_qih_global_self (a : HomQihOn x (O i)) (z : HomQihFiber (homQgcTwist T) x) :
    homQihCoord T x a (homQihGlobal T x a z) =
      (homQcsEps K i : K) * homQihCoord (homQgcTwist T) x a z :=
  LinearEquiv.apply_symm_apply _ _

theorem hom_qih_global (a : HomQihOn x (O i)) (b : HomQihOn x (O j))
    (z : HomQihFiber (homQgcTwist T) x) :
    homQihCoord T x b (homQihGlobal T x a z) =
      (homQcsEps K j : K) * homQihCoord (homQgcTwist T) x b z := by
  rw [hom_qih_change T x a b, hom_qih_global_self, hom_qih_change (homQgcTwist T) x a b]
  simp only [homQgcTwist, homQgcE, map_mul, hom_qgc_sign, mul_assoc]
  rw [← mul_assoc (homQcsEps K j : K), hom_qcs_eps, one_mul, mul_left_comm]

theorem hom_qih_global_independent (a : HomQihOn x (O i)) (b : HomQihOn x (O j)) :
    homQihGlobal T x a = homQihGlobal T x b := by
  apply LinearEquiv.ext
  intro z
  apply (homQihCoord T x b).injective
  rw [hom_qih_global, hom_qih_global]

theorem hom_qih_global_section (a : HomQihOn x (O i)) (b : HomQihOn x W)
    (s : HomQgcSec (homQgcTwist T) W) :
    homQihGlobal T x a (homQihSection (homQgcTwist T) x a b s) =
      homQihSection T x a b ((homQgcIso T).hom.val.app (op W) s) := by
  apply (homQihCoord T x a).injective
  rw [hom_qih_global, hom_qih_section_value, hom_qih_section_value]
  change _ = homQihEval x (hom_qih_inf x b a) (homQgcE _ i * s.val i)
  rw [map_mul, homQgcE, hom_qgc_sign]

/-! ## Universal property of the fiber -/

/-- Compatible maps from local sections with scalars acting by the point. -/
structure HomQihGerms (M : Type*) [AddCommMonoid M] [Module K M] where
  app (W : X.Opens) : HomQihOn x W → HomQgcSec T W → M
  add (W : X.Opens) (a : HomQihOn x W) (s t : HomQgcSec T W) :
    app W a (s + t) = app W a s + app W a t
  smul (W : X.Opens) (a : HomQihOn x W) (r : Γ(X,W)) (s : HomQgcSec T W) :
    app W a (r • s) = homQihEval x a r • app W a s
  res (W V : X.Opens) (h : V ≤ W) (a : HomQihOn x V) (s : HomQgcSec T W) :
    app V a (homQgcRestrict T h s) = app W (hom_qih_up x a h) s

def homQihGerms (a : HomQihOn x (O i)) : HomQihGerms T x (HomQihFiber T x) where
  app _ := homQihSection T x a
  add W b s t := by
    apply (homQihCoord T x a).injective
    rw [hom_qih_section_value, map_add, hom_qih_section_value, hom_qih_section_value]
    exact map_add _ _ _
  smul W b r s := by
    apply (homQihCoord T x a).injective
    rw [hom_qih_section_value, map_smul, hom_qih_section_value, hom_qgc_smul, map_mul,
      hom_qih_eval_res, smul_eq_mul]
  res _ _ h b s := hom_qih_section_res T x a h b s

def homQihGenerator (i : I₄) : HomQgcSec T (O i) :=
  (homQgcLocal T (le_refl (O i))).symm 1

theorem hom_qih_generator (a : HomQihOn x (O i)) (z : HomQihFiber T x) :
    homQihCoord T x a z • homQihSection T x a a (homQihGenerator T i) = z := by
  apply (homQihCoord T x a).injective
  rw [map_smul, hom_qih_section_local T x a a _ le_rfl, homQihGenerator,
    LinearEquiv.apply_symm_apply, map_one, smul_eq_mul, mul_one]

/-- The fiber represents evaluation-linear, restriction-compatible maps into
arbitrary K-modules. Only the proof chooses a generator. -/
theorem hom_qih_universal (a : HomQihOn x (O i))
    {M : Type*} [AddCommMonoid M] [Module K M] (f : HomQihGerms T x M) :
    ∃! g : HomQihFiber T x →ₗ[K] M, ∀ (W : X.Opens) (b : HomQihOn x W) (s : HomQgcSec T W),
      g ((homQihGerms T x a).app W b s) = f.app W b s := by
  refine ⟨(homQihCoord T x a).toLinearMap.smulRight (f.app (O i) a (homQihGenerator T i)), ?_, ?_⟩
  · intro W b s
    change homQihCoord T x a (homQihSection T x a b s) • f.app (O i) a (homQihGenerator T i) = _
    have h : homQgcRestrict T (show W ⊓ O i ≤ W from inf_le_left) s =
        s.val i • homQgcRestrict T inf_le_right (homQihGenerator T i) :=
      hom_qih_expand (homQgcDual T) s i
    rw [hom_qih_section_value, ← f.res W _ inf_le_left (hom_qih_inf x b a) s, h, f.smul, f.res]
  · intro g hg
    apply LinearMap.ext
    intro z
    change g z = homQihCoord T x a z • f.app (O i) a (homQihGenerator T i)
    rw [← hg (O i) a (homQihGenerator T i), ← map_smul]
    exact congrArg g (hom_qih_generator T x a z).symm

/-- Testing the value of a section against a section of the dual computes the
evaluation of the sheaf pairing on that neighborhood. -/
theorem hom_qih_pair (cover : iSup O = ⊤) (a : HomQihOn x (O i)) (b : HomQihOn x W)
    (s : HomQgcSec T W) (t : HomQgcSec (homQgcDual T) W) :
    (homQihSection T x a b s).val ⟨W,b⟩ t = homQihEval x b (homQgcPair T cover t s) := by
  rw [← hom_qih_eval_res x inf_le_left (hom_qih_inf x b a), hom_qgc_pair_chart, map_mul]
  rfl

end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
variable {X : Scheme.{u}} {O : I₄ → X.Opens} {K L : Type u} [Field K] [Field L]
    (T : HomQgcLaw O) (x : Spec (.of K) ⟶ X) (r : K →+* L) {i j : I₄} {W : X.Opens}

/-! ## Extension of the point's field -/

theorem hom_qih_extension_on (a : HomQihOn x W) :
    HomQihOn (Spec.map (CommRingCat.ofHom r) ≫ x) W := by
  rintro _ ⟨p,rfl⟩
  exact a ⟨(Spec.map (CommRingCat.ofHom r)).base p,rfl⟩

theorem hom_qih_extension_eval (a : HomQihOn x W) (y : Γ(X,W)) :
    homQihEval (Spec.map (CommRingCat.ofHom r) ≫ x) (hom_qih_extension_on x r a) y =
      r (homQihEval x a y) := by
  let f := Spec.map (CommRingCat.ofHom r)
  have h : f.appLE ⊤ ⊤ le_rfl = f.appTop := f.appLE_eq_app
  have e : (f ≫ x).appLE W ⊤ (fun p _ => a ⟨f.base p,rfl⟩) ≫ (Scheme.ΓSpecIso (.of L)).hom =
      (x.appLE W ⊤ (fun p _ => a ⟨p,rfl⟩) ≫ (Scheme.ΓSpecIso (.of K)).hom) ≫
        CommRingCat.ofHom r := by
    rw [← Scheme.appLE_comp_appLE f x W ⊤ ⊤ (fun p _ => a ⟨p,rfl⟩) le_rfl,
      h, Category.assoc, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact CategoryTheory.congr_fun e y

/-- Base change of vectors is semilinear relative to the field homomorphism. -/
def homQihExtension (a : HomQihOn x (O i)) :
    HomQihFiber T x →ₛₗ[r] HomQihFiber T (Spec.map (CommRingCat.ofHom r) ≫ x) where
  toFun z := (homQihCoord T _ (hom_qih_extension_on x r a)).symm (r (homQihCoord T x a z))
  map_add' z w := by rw [map_add, map_add, map_add]
  map_smul' c z := by rw [map_smul, smul_eq_mul, map_mul, ← smul_eq_mul, map_smul]

theorem hom_qih_extension_self (a : HomQihOn x (O i)) (z : HomQihFiber T x) :
    homQihCoord T _ (hom_qih_extension_on x r a) (homQihExtension T x r a z) =
      r (homQihCoord T x a z) :=
  LinearEquiv.apply_symm_apply _ _

theorem hom_qih_extension_coord (a : HomQihOn x (O i)) (b : HomQihOn x (O j))
    (z : HomQihFiber T x) :
    homQihCoord T _ (hom_qih_extension_on x r b) (homQihExtension T x r a z) =
      r (homQihCoord T x b z) := by
  rw [hom_qih_change T _ (hom_qih_extension_on x r a) (hom_qih_extension_on x r b),
    hom_qih_extension_self, hom_qih_change T x a b, map_mul,
    hom_qih_extension_eval x r (hom_qih_inf x a b)]

theorem hom_qih_extension_independent (a : HomQihOn x (O i)) (b : HomQihOn x (O j)) :
    homQihExtension T x r a = homQihExtension T x r b := by
  apply LinearMap.ext
  intro z
  apply (homQihCoord T _ (hom_qih_extension_on x r b)).injective
  rw [hom_qih_extension_coord T x r a b, hom_qih_extension_coord T x r b b]

theorem hom_qih_extension_injective (a : HomQihOn x (O i)) :
    Function.Injective (homQihExtension T x r a) := by
  intro z w h
  have e := congrArg (homQihCoord T _ (hom_qih_extension_on x r a)) h
  rw [hom_qih_extension_self, hom_qih_extension_self] at e
  exact (homQihCoord T x a).injective (r.injective e)

theorem hom_qih_extension_section (a : HomQihOn x (O i)) (b : HomQihOn x W)
    (s : HomQgcSec T W) :
    homQihExtension T x r a (homQihSection T x a b s) =
      homQihSection T _ (hom_qih_extension_on x r a) (hom_qih_extension_on x r b) s := by
  apply (homQihCoord T _ (hom_qih_extension_on x r a)).injective
  rw [hom_qih_extension_self, hom_qih_section_value, hom_qih_section_value,
    hom_qih_extension_eval x r (hom_qih_inf x b a)]

theorem hom_qih_extension_global (a : HomQihOn x (O i)) (z : HomQihFiber (homQgcTwist T) x) :
    homQihExtension T x r a (homQihGlobal T x a z) =
      homQihGlobal T _ (hom_qih_extension_on x r a) (homQihExtension (homQgcTwist T) x r a z) := by
  apply (homQihCoord T _ (hom_qih_extension_on x r a)).injective
  rw [hom_qih_extension_self, hom_qih_global_self, hom_qih_global_self,
    hom_qih_extension_self, map_mul, hom_qgc_sign]

open scoped TensorProduct

/-- The semilinear extension induces a linear isomorphism after tensoring. -/
def homQihBaseChange (a : HomQihOn x (O i)) :
    letI := r.toAlgebra
    (L ⊗[K] HomQihFiber T x) ≃ₗ[L] HomQihFiber T (Spec.map (CommRingCat.ofHom r) ≫ x) :=
  letI := r.toAlgebra
  ((LinearEquiv.baseChange K L _ _ (homQihCoord T x a)).trans
    (TensorProduct.AlgebraTensorModule.rid K L L)).trans
      (homQihCoord T _ (hom_qih_extension_on x r a)).symm

theorem hom_qih_baseChange (a : HomQihOn x (O i)) (c : L) (z : HomQihFiber T x) :
    letI := r.toAlgebra
    homQihBaseChange T x r a (c ⊗ₜ[K] z) = c • homQihExtension T x r a z := by
  letI := r.toAlgebra
  apply (homQihCoord T _ (hom_qih_extension_on x r a)).injective
  rw [homQihBaseChange, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    map_smul, hom_qih_extension_self, smul_eq_mul]
  change homQihCoord T x a z • c = _
  rw [Algebra.smul_def, mul_comm]
  rfl

theorem hom_qih_baseChange_independent (a : HomQihOn x (O i)) (b : HomQihOn x (O j)) :
    homQihBaseChange T x r a = homQihBaseChange T x r b := by
  letI := r.toAlgebra
  apply LinearEquiv.ext
  intro w
  induction w using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, LinearEquiv.map_zero]
  | tmul c z =>
    rw [hom_qih_baseChange, hom_qih_baseChange, hom_qih_extension_independent T x r a b]
  | add _ _ ha hb => rw [LinearEquiv.map_add, LinearEquiv.map_add, ha, hb]

end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
variable {X : Scheme.{u}} {K : Type u} [Field K] (x : Spec (.of K) ⟶ X)
/-! ## From sections on neighborhoods to the polynomial chart evaluation -/

theorem hom_qih_ι {W : X.Opens} (a : HomQihOn x W)
    (f : Spec (.of K) ⟶ W.toScheme) (hf : f ≫ W.ι = x) :
    W.topIso.hom ≫ CommRingCat.ofHom (homQihEval x a) =
      f.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom := by
  subst x
  have h : W.topIso.hom ≫ W.ι.appLE W ⊤ W.ι_preimage_self.ge = 𝟙 _ := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom, ← Functor.map_comp]
    exact X.presheaf.map_id _
  have h' : f.appLE ⊤ ⊤ le_rfl = f.appTop := f.appLE_eq_app (U := ⊤)
  change W.topIso.hom ≫ (f ≫ W.ι).appLE W ⊤ _ ≫ _ = _
  rw [← Scheme.appLE_comp_appLE f W.ι W ⊤ ⊤ W.ι_preimage_self.ge le_rfl,
    ← Category.assoc, ← Category.assoc, h, Category.id_comp, h']

theorem hom_qih_eval_spec {W : X.Opens} (a : HomQihOn x W)
    {A : Type u} [CommRing A] (p : W.toScheme ⟶ Spec (.of A)) (r : A →+* K)
    (f : Spec (.of K) ⟶ W.toScheme) (hf : f ≫ W.ι = x)
    (hp : f ≫ p = Spec.map (CommRingCat.ofHom r)) (b : A) :
    homQihEval x a (homQgcEval p b) = r b := by
  have h : (Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop ≫ W.topIso.hom ≫
      CommRingCat.ofHom (homQihEval x a) = CommRingCat.ofHom r := by
    rw [hom_qih_ι x a f hf, ← Category.assoc p.appTop, ← Scheme.comp_appTop, hp,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  exact CategoryTheory.congr_fun h b

section Rows
variable (k : Type u) [Field k] [Algebra k K] {p q : Fin 2 → K} {i j : I₄}
    {x : Spec (.of K) ⟶ homQpsX k}

theorem hom_qih_on (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) :
    HomQihOn x (homQgcOpen k i) := by
  subst x
  rintro _ ⟨z,rfl⟩
  exact ⟨(Spec.map (CommRingCat.ofHom (homQsmEval k hi).toRingHom)).base z, rfl⟩

theorem hom_qih_value (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi)
    {W : (homQpsX k).Opens} (a : HomQihOn x W) (b : W ≤ homQgcOpen k i)
    (y : homQpgChart k i) :
    homQihEval x a (homQgcValue b y) = homQsmEval k hi y := by
  let f := IsOpenImmersion.lift W.ι x (by rw [W.range_ι]; exact a)
  have hf : f ≫ W.ι = x := IsOpenImmersion.lift_fac _ _ _
  refine hom_qih_eval_spec x a (homQgcLift b) (homQsmEval k hi).toRingHom f hf ?_ y
  rw [← cancel_mono (homQpsChart k i), Category.assoc, hom_qgc_lift, hf]
  exact hx

theorem hom_qih_jac (hi : HomQpgOn i p q) (hj : HomQpgOn j p q)
    (hx : x = homQsmPoint k hi) {W : (homQpsX k).Opens} (a : HomQihOn x W)
    (b : W ≤ homQgcOpen k i) (c : W ≤ homQgcOpen k j) :
    homQihEval x a ((homQgcJacob k).t W i j b c) = homQcmJ i j p q := by
  have h : homQcmJ i j p q = (homQcsEps K i).val * (homQcsEps K j).val *
      (homQsmEval k hj (homQscDen k j i)) ^ 2 := by
    rw [← hom_qsm_jac k hi hj, hom_qcs_jac_val, map_mul, map_mul, map_pow, hom_qsm_sign,
      hom_qsm_sign]
    rfl
  have hh := hom_qih_value k hj (hx.trans (hom_qsm_point k hi hj)) a c (homQscDen k j i)
  let r := homQihEval x a
  have ht (z : Γ(homQpsX k,W)) :
      r ((homQcsEps Γ(homQpsX k,W) j).val * (homQcsEps Γ(homQpsX k,W) i).val * z ^ 2) =
        (homQcsEps K i).val * (homQcsEps K j).val * r z ^ 2 := by
    rw [map_mul, map_mul, map_pow, hom_qgc_sign, hom_qgc_sign, mul_comm (homQcsEps K i).val]
  rw [h, ← hh]
  exact ht (homQgcValue c (homQscDen k j i))

end Rows
end
end Manin

/-! ## Frames of the glued Jacobian line -/

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section

section Metric
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    {x y w : Spec (.of K) ⟶ homQpsX k}
    {p q : Fin 2 → K} {i j l m : I₄} {α : K →*₀ ℝ}

/-- The fiber of the glued Jacobian line, without a choice of coordinates. -/
abbrev HomQihAnti (x : Spec (.of K) ⟶ homQpsX k) := HomQihFiber (homQgcJacob k) x

def homQihFrame (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) :
    HomQihAnti k x ≃ₗ[K] K :=
  homQihCoord (homQgcJacob k) x (i := i) (hom_qih_on k hi hx)

theorem hom_qih_frame (hi : HomQpgOn i p q) (hj : HomQpgOn j p q)
    (hx : x = homQsmPoint k hi) (hx' : x = homQsmPoint k hj) (z : HomQihAnti k x) :
    homQihFrame k hj hx' z = homQcmJ i j p q * homQihFrame k hi hx z := by
  unfold homQihFrame
  rw [hom_qih_change (homQgcJacob k) x (hom_qih_on k hi hx) (hom_qih_on k hj hx'),
    hom_qih_jac k hi hj hx]

def homQihNorm (α : K →*₀ ℝ) (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi)
    (z : HomQihAnti k x) : ℝ :=
  homQcmAnti α i p q (homQihFrame k hi hx z)

theorem hom_qih_norm_change (h0 : ∀ a, 0 ≤ α a) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j p q) (hx : x = homQsmPoint k hi) (hx' : x = homQsmPoint k hj)
    (z : HomQihAnti k x) :
    homQihNorm k α hj hx' z = homQihNorm k α hi hx z := by
  rw [homQihNorm, homQihNorm, hom_qcm_anti_change h0 hi hj,
    hom_qih_frame k hi hj hx hx', mul_comm (homQcmJ i j p q),
    mul_inv_cancel_right₀ (hom_qcm_j_ne hi hj)]

/-! ## The simultaneous right action on the actual fibers -/

theorem hom_qih_jac_ne (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) :
    homQsmJac i j g p q ≠ 0 := by
  rw [hom_qsm_jac_action, homQsmFactor]
  exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    (pow_ne_zero _ (div_ne_zero (mul_ne_zero hi.1 hi.2) (mul_ne_zero hj.1 hj.2)))

def homQihAct (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) : HomQihAnti k x ≃ₗ[K] HomQihAnti k y :=
  ((homQihFrame k hi hx).trans
    (LinearEquiv.smulOfNeZero K K _ (hom_qih_jac_ne g hi hj))).trans
    (homQihFrame k hj hy).symm

theorem hom_qih_act (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) (z : HomQihAnti k x) :
    homQihFrame k hj hy (homQihAct k g hi hj hx hy z) =
      homQsmJac i j g p q * homQihFrame k hi hx z := by
  rw [homQihAct, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

end Metric
end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section

section Metric
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    {x y w : Spec (.of K) ⟶ homQpsX k}
    {p q : Fin 2 → K} {i j l m : I₄} {α : K →*₀ ℝ}

theorem hom_qih_act_frame (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) (hl : HomQpgOn l p q)
    (hm : HomQpgOn m (p ᵥ* g.1) (q ᵥ* g.1)) (hx' : x = homQsmPoint k hl)
    (hy' : y = homQsmPoint k hm) :
    homQihAct k g hi hj hx hy = homQihAct k g hl hm hx' hy' := by
  have hl' : HomQpgOn l (p ᵥ* (1 : SpecialLinearGroup (Fin 2) K).1)
      (q ᵥ* (1 : SpecialLinearGroup (Fin 2) K).1) := by
    simpa only [SpecialLinearGroup.coe_one, vecMul_one] using hl
  have he := (hom_qsm_comp i m 1 g hl').2
  have hf := (hom_qsm_comp i m g 1 hj).2
  rw [one_mul, SpecialLinearGroup.coe_one, vecMul_one, vecMul_one, (hom_qsm_identity _ _ _ _).2] at he
  rw [mul_one, (hom_qsm_identity _ _ _ _).2] at hf
  apply LinearEquiv.ext
  intro z
  apply (homQihFrame k hm hy').injective
  rw [hom_qih_frame k hj hm hy hy', hom_qih_act, hom_qih_act, hom_qih_frame k hi hl hx hx',
    ← mul_assoc, mul_comm (homQcmJ _ _ _ _), ← hf, he, mul_comm (homQcmJ _ _ _ _), mul_assoc]

theorem hom_qih_act_one (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* (1 : SpecialLinearGroup (Fin 2) K).1)
      (q ᵥ* (1 : SpecialLinearGroup (Fin 2) K).1)) (hx : x = homQsmPoint k hi)
    (hy : x = homQsmPoint k hj) :
    homQihAct k 1 hi hj hx hy = LinearEquiv.refl K _ := by
  apply LinearEquiv.ext
  intro z
  apply (homQihFrame k hj hy).injective
  rw [hom_qih_act, (hom_qsm_identity _ _ _ _).2, LinearEquiv.refl_apply]
  simp only [SpecialLinearGroup.coe_one, vecMul_one] at hj hy ⊢
  exact (hom_qih_frame k hi hj hx hy z).symm

theorem hom_qih_frame_same {p' q' : Fin 2 → K} (hi : HomQpgOn i p q)
    (hi' : HomQpgOn i p' q') (hx : x = homQsmPoint k hi) (hx' : x = homQsmPoint k hi') :
    homQihFrame k hi hx = homQihFrame k hi' hx' := by
  unfold homQihFrame
  exact congrArg (homQihCoord (i := i) (homQgcJacob k) x)
    (Subsingleton.elim (hom_qih_on k hi hx) (hom_qih_on k hi' hx'))

theorem hom_qih_act_comp (g h : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (hl : HomQpgOn l ((p ᵥ* g.1) ᵥ* h.1) ((q ᵥ* g.1) ᵥ* h.1))
    (hm : HomQpgOn l (p ᵥ* (g*h).1) (q ᵥ* (g*h).1))
    (hx : x = homQsmPoint k hi) (hy : y = homQsmPoint k hj)
    (hw : w = homQsmPoint k hl) (hw' : w = homQsmPoint k hm) :
    (homQihAct k g hi hj hx hy).trans (homQihAct k h hj hl hy hw) =
      homQihAct k (g*h) hi hm hx hw' := by
  apply LinearEquiv.ext
  intro z
  apply (homQihFrame k hm hw').injective
  have hs := hom_qih_act k h hj hl hy hw (homQihAct k g hi hj hx hy z)
  rw [hom_qih_act k g hi hj hx hy z] at hs
  have ht := hom_qih_act k (g*h) hi hm hx hw' z
  rw [(hom_qsm_comp i l g h hj).2, mul_assoc, mul_left_comm] at ht
  exact (DFunLike.congr_fun (hom_qih_frame_same k hm hl hw' hw) _).trans (hs.trans ht.symm)

end Metric
end
end Manin

/-! ## The global section and the affine tensor isomorphism -/

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section

section Section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    {x : Spec (.of K) ⟶ homQpsX k} {p q : Fin 2 → K} {i j : I₄}

/-- The squared local diagonal equations as a section of the glued line. -/
def homQihDiagonal : HomQgcSec (homQgcDiv k 2) ⊤ :=
  ⟨fun i => homQgcValue (show ⊤ ⊓ homQgcOpen k i ≤ homQgcOpen k i from inf_le_right)
    (homQscEq k i) ^ 2, by
    intro V e i j a b
    rw [map_pow, map_pow, hom_qgc_value_res, hom_qgc_value_res, hom_qgc_equation b a, mul_pow]
    rfl⟩

/-- A single global section of the glued Jacobian line. -/
def homQihSigma : HomQgcSec (homQgcJacob k) ⊤ :=
  (homQgcIsoApp (homQgcDiv k 2) ⊤).symm (homQihDiagonal k)

theorem hom_qih_sigma_global :
    (homQgcGlobal k).hom.val.app (op ⊤) (homQihSigma k) = homQihDiagonal k :=
  (homQgcIsoApp (homQgcDiv k 2) ⊤).apply_symm_apply _

def homQihAt (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) :
    HomQihFiber (homQgcJacob k) x :=
  homQihSection (W := ⊤) (homQgcJacob k) x (hom_qih_on k hi hx) (fun _ _ => trivial) (homQihSigma k)

theorem hom_qih_at (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) :
    homQihCoord (homQgcJacob k) x (hom_qih_on k hi hx) (homQihAt k hi hx) =
    homQsmValue k hi (homQsmSigma k i) := by
  rw [homQihAt, hom_qih_section_value, hom_qsm_coeff]
  let W := (⊤ : (homQpsX k).Opens) ⊓ homQgcOpen k i
  have h : (homQihSigma k).val i =
      (homQcsEps Γ(homQpsX k,W) i).val *
        (homQgcValue (show W ≤ homQgcOpen k i from inf_le_right) (homQscEq k i)) ^ 2 := rfl
  rw [h, map_mul, hom_qgc_sign, map_pow, hom_qih_value k hi hx, hom_qsm_eq]
  rfl

variable {A : Type u} [CommRing A] [Algebra k A] {I : Ideal A}

/-- Commutation with extension of both dual modules, and the specified section. -/
def HomQihTensor (r : A →ₐ[k] K) (b : HomQcsLine k A) (c : HomQcsPrincipal I)
    (e : HomQcsEquiv k I) (l : HomQcsDual k A) (a : HomQihOn x (homQgcOpen k i))
    (s : HomQihFiber (homQgcJacob k) x) : Prop :=
  letI := r.toRingHom.toAlgebra
  let B := (homQsmCoord K b).trans (homQihCoord (homQgcTwist (homQgcDiv k 2)) x a).symm
  let C := (homQsmCoord K c).trans (homQihCoord (homQgcDiv k 2) x a).symm
  (∀ z, homQihGlobal (homQgcDiv k 2) x a (B z) =
    C (LinearEquiv.baseChange A K _ _ e z)) ∧ B ((1 : K) ⊗ₜ[A] l) = s

theorem hom_qih_tensor_aux (r : A →ₐ[k] K) (b : HomQcsLine k A) (c : HomQcsPrincipal I)
    (e : HomQcsEquiv k I) (l : HomQcsDual k A) (a : HomQihOn x (homQgcOpen k i))
    (s : HomQihFiber (homQgcJacob k) x)
    (he : ∀ t, e t (c 1) = (homQcsEps A i).val * t (b 1))
    (hs : homQihCoord (homQgcJacob k) x a s = r (l (b 1))) :
    HomQihTensor k r b c e l a s := by
  letI := r.toRingHom.toAlgebra
  constructor
  · intro z
    apply (homQihCoord (homQgcDiv k 2) x a).injective
    rw [hom_qih_global_self, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hom_qsm_tensor _ _ _ _ _ he,
      mul_comm]
    exact congrArg (homQsmCoord K b z * ·) (hom_qsm_sign k r i).symm
  · apply (homQihCoord (homQgcJacob k) x a).injective
    erw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hom_qsm_coord, one_mul, hs]
    rfl

/-- The diagram commutes on the entire fiber, including points on the diagonal. -/
theorem hom_qih_tensor (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) :
    HomQihTensor k (homQsmEval k hi) (homQcsFrame k i) (homQcsIdealFrame k i 2)
      (homQcsAnti k i) (homQsmSigma k i) (hom_qih_on k hi hx) (homQihAt k hi hx) :=
  hom_qih_tensor_aux k _ _ _ _ _ _ _ (hom_qcs_anti k i) (hom_qih_at k hi hx)

end Section
end
end Manin

/-! ## Local isometry and equivariance -/

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped TensorProduct RightActions
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
section Isometry
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    {x y : Spec (.of K) ⟶ homQpsX k} {p q : Fin 2 → K} {i j : I₄} {α : K →*₀ ℝ}

theorem hom_qih_isometry (h0 : ∀ a, 0 ≤ α a) (hi : HomQpgOn i p q)
    (hx : x = homQsmPoint k hi) (z : HomQihAnti k x) :
    homQihNorm k α hi hx z = homQcmNorm α 2 i p q
      (homQihCoord (homQgcDiv k 2) x (hom_qih_on k hi hx)
        (homQihGlobal (homQgcDiv k 2) x (hom_qih_on k hi hx) z)) := by
  rw [homQihNorm, hom_qcm_isometry h0, hom_qih_global_self, hom_qsm_sign_inv, mul_comm]
  rfl

theorem hom_qih_equivariant (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) (z : HomQihAnti k x) :
    homQihCoord (homQgcDiv k 2) y (hom_qih_on k hj hy)
        (homQihGlobal (homQgcDiv k 2) y (hom_qih_on k hj hy) (homQihAct k g hi hj hx hy z)) =
      homQsmFactor i j g p q ^ 2 * homQihCoord (homQgcDiv k 2) x (hom_qih_on k hi hx)
        (homQihGlobal (homQgcDiv k 2) x (hom_qih_on k hi hx) z) := by
  rw [hom_qih_global_self, hom_qih_global_self]
  change (homQccOrientation K j : K) * homQihFrame k hj hy (homQihAct k g hi hj hx hy z) =
    _ * ((homQccOrientation K i : K) * homQihFrame k hi hx z)
  rw [hom_qih_act, mul_comm (homQccOrientation K j : K), mul_comm (homQccOrientation K i : K)]
  simpa only [hom_qsm_sign_inv] using hom_qsm_equivariant i j g p q (homQihFrame k hi hx z)

theorem hom_qih_scaled (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) (a : K) :
    homQihFrame k hi hx (a • homQihAt k hi hx) = a * homQsmValue k hi (homQsmSigma k i) := by
  rw [map_smul, smul_eq_mul, homQihFrame, hom_qih_at k hi hx]

theorem hom_qih_invariant (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) (a : K) :
    homQihAct k g hi hj hx hy (a • homQihAt k hi hx) = a • homQihAt k hj hy := by
  apply (homQihFrame k hj hy).injective
  rw [hom_qih_act, hom_qih_scaled, hom_qih_scaled, hom_qsm_invariant k g hi hj]

theorem hom_qih_norm_at (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) (a : K) :
    homQihNorm k α hi hx (a • homQihAt k hi hx) = homQsmNorm k α hi a := by
  rw [homQihNorm, hom_qih_scaled, hom_qsm_norm]

theorem hom_qih_local_norm (h0 : ∀ a, 0 ≤ α a) (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi)
    (a : K) : homQihNorm k α hi hx (a • homQihAt k hi hx) =
      α a * (α (homQpgDet p q) / (homOhcMax α p * homOhcMax α q)) ^ 2 :=
  (hom_qih_norm_at k hi hx a).trans (hom_qsm_local k h0 hi a)

theorem hom_qih_translated (h0 : ∀ a, 0 ≤ α a) (g : SpecialLinearGroup (Fin 2) K)
    (hi : HomQpgOn i p q) (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (hx : x = homQsmPoint k hi) (hy : y = homQsmPoint k hj) (hd : homQpgDet p q ≠ 0)
    (a : K) :
    homQihNorm k α hj hy (homQihAct k g hi hj hx hy (a • homQihAt k hi hx)) =
      homQcmSigma α (homQpgPoint p q hd <• g) a := by
  rw [homQihNorm, hom_qih_act, hom_qih_scaled, hom_qsm_translated k g hi hj hd h0]

end Isometry

/-! ## Norms of the global section at the completions -/

section Adeles
open Filter Function
variable {k : Type u} [Field k] {I : Type*} {K : I → Type u} [∀ v, Field (K v)]
    (Pl : HomOhcPlaces k K)

def homQihPlace (a : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) : ℝ :=
  letI := (Pl.emb v).toAlgebra
  let h := (hom_qsm_rows (Pl.nonneg v) (y.1 v)).choose_spec.1
  homQihNorm k (Pl.abs v) h rfl (Pl.emb v a • homQihAt k h rfl)

theorem hom_qih_place (a : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) :
    homQihPlace Pl a y v = homQsmPlace Pl a y v := by
  letI := (Pl.emb v).toAlgebra
  exact hom_qih_norm_at k (α := Pl.abs v) (hom_qsm_rows (Pl.nonneg v) (y.1 v)).choose_spec.1
    rfl (Pl.emb v a)

def homQihHeight (a : kˣ) (y : HomOhcAdelicQuadric Pl) : ℝ :=
  -∑ᶠ v, Real.log (homQihPlace Pl a y v)

theorem hom_qih_height (a : kˣ) (y : HomOhcAdelicQuadric Pl) :
    homQihHeight Pl a y = 2 * homOhcQuadricBoundary Pl y () := by
  simp only [homQihHeight, hom_qih_place]
  exact hom_qsm_height Pl a y

theorem hom_qih_rescale (a b : kˣ) (y : HomOhcAdelicQuadric Pl) :
    homQihHeight Pl a y = homQihHeight Pl b y := by
  rw [hom_qih_height, hom_qih_height]

theorem hom_qih_product (a : kˣ) (y : HomOhcAdelicQuadric Pl) :
    (support fun v => Real.log (homQihPlace Pl a y v)).Finite ∧
    HasProd (fun v => (homQihPlace Pl a y v)⁻¹)
      (Real.exp (2 * homOhcQuadricBoundary Pl y ())) := by
  simp only [hom_qih_place]
  exact ⟨hom_qsm_finite Pl a y, hom_qsm_product Pl a y⟩

end Adeles
section
variable (k : Type u) [Field k] [NumberField k]

theorem hom_qih_number_field (a : kˣ) (y : HomOhcAdelicQuadric (homOhcNumberField k)) :
    homQihHeight (homOhcNumberField k) a y = homQihHeight (homOhcNumberField k) 1 y ∧
    homQihHeight (homOhcNumberField k) a y = 2 * homOhcQuadricBoundary (homOhcNumberField k) y () ∧
    HasProd (fun v => (homQihPlace (homOhcNumberField k) a y v)⁻¹)
      (Real.exp (2 * homOhcQuadricBoundary (homOhcNumberField k) y ())) :=
  ⟨hom_qih_rescale _ _ _ _, hom_qih_height _ _ _, (hom_qih_product _ _ _).2⟩

end
end
end Manin

/-! ## Independence of representatives -/

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section

section Metric
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    {x y w : Spec (.of K) ⟶ homQpsX k}
    {p q : Fin 2 → K} {i j l m : I₄} {α : K →*₀ ℝ}

variable {p' q' : Fin 2 → K}

/-- Equality on all common points, even for unrelated initial presentations. -/
theorem hom_qih_norm (h0 : ∀ a, 0 ≤ α a) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j p' q') (hx : x = homQsmPoint k hi) (hx' : x = homQsmPoint k hj)
    (z : HomQihAnti k x) :
    homQihNorm k α hj hx' z = homQihNorm k α hi hx z := by
  obtain ⟨s,t,rfl,rfl⟩ := hom_qip_scale k hi hj (hx.symm.trans hx')
  have hj' : HomQpgOn j p q := ⟨(mul_ne_zero_iff.mp hj.1).2, (mul_ne_zero_iff.mp hj.2).2⟩
  have he := hx.trans (hom_qsm_point k hi hj')
  rw [← hom_qih_norm_change k h0 hi hj' hx he z, homQihNorm, homQihNorm,
    hom_qih_frame_same k hj hj' hx' he, homQcmAnti, homQcmAnti, homQcmTop, homQcmTop,
    (hom_qcm_rescale h0 j p q s t).1]

theorem hom_qih_act_rows (g : SpecialLinearGroup (Fin 2) K)
    (hi : HomQpgOn i p q) (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (hl : HomQpgOn l p' q') (hm : HomQpgOn m (p' ᵥ* g.1) (q' ᵥ* g.1))
    (hx : x = homQsmPoint k hi) (hy : y = homQsmPoint k hj)
    (hx' : x = homQsmPoint k hl) (hy' : y = homQsmPoint k hm) :
    homQihAct k g hi hj hx hy = homQihAct k g hl hm hx' hy' := by
  obtain ⟨s,t,rfl,rfl⟩ := hom_qip_scale k hi hl (hx.symm.trans hx')
  have hl' : HomQpgOn l p q := ⟨(mul_ne_zero_iff.mp hl.1).2, (mul_ne_zero_iff.mp hl.2).2⟩
  have hm' : HomQpgOn m (p ᵥ* g.1) (q ᵥ* g.1) := by
    have H := hm
    rw [vecMul_smul, vecMul_smul] at H
    exact ⟨(mul_ne_zero_iff.mp H.1).2, (mul_ne_zero_iff.mp H.2).2⟩
  have ex := hx.trans (hom_qsm_point k hi hl')
  have ey := hy.trans (hom_qsm_point k hj hm')
  have hscale : homQsmJac l m g ((s : K) • p) ((t : K) • q) = homQsmJac l m g p q := by
    rw [hom_qsm_jac_action, hom_qsm_jac_action, homQsmFactor, homQsmFactor,
      vecMul_smul, vecMul_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm (s : K) _ (t : K), mul_mul_mul_comm (s : K) _ (t : K),
      mul_div_mul_left _ _ (mul_ne_zero s.ne_zero t.ne_zero)]
  rw [hom_qih_act_frame k g hi hj hx hy hl' hm' ex ey]
  apply LinearEquiv.ext
  intro z
  apply (homQihFrame k hm hy').injective
  have r := hom_qih_act k g hl hm hx' hy' z
  rw [hscale, hom_qih_frame_same k hl hl' hx' ex] at r
  exact (DFunLike.congr_fun (hom_qih_frame_same k hm hm' hy' ey) _).trans
    ((hom_qih_act k g hl' hm' ex ey z).trans r.symm)

def homQihCartierAct (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) :
    HomQihFiber (homQgcDiv k 2) x ≃ₗ[K] HomQihFiber (homQgcDiv k 2) y :=
  ((homQihGlobal (homQgcDiv k 2) x (hom_qih_on k hi hx)).symm.trans
    (homQihAct k g hi hj hx hy)).trans (homQihGlobal (homQgcDiv k 2) y (hom_qih_on k hj hy))

theorem hom_qih_cartier_act (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) (z : HomQihFiber (homQgcDiv k 2) x) :
    homQihCoord (homQgcDiv k 2) y (hom_qih_on k hj hy) (homQihCartierAct k g hi hj hx hy z) =
      homQsmFactor i j g p q ^ 2 * homQihCoord (homQgcDiv k 2) x (hom_qih_on k hi hx) z := by
  have e := hom_qih_equivariant k g hi hj hx hy
    ((homQihGlobal (homQgcDiv k 2) x (hom_qih_on k hi hx)).symm z)
  rw [LinearEquiv.apply_symm_apply] at e
  exact e

end Metric
end
end Manin

/-! ## Integral coordinates and maximizing charts -/

namespace Manin
noncomputable section
open NumberField IsDedekindDomain
universe u
local notation "I₄" => Fin 2 × Fin 2

section
variable {K : Type u} [Field K] {α : K →*₀ ℝ}

theorem hom_qip_max (h0 : ∀ a, 0 ≤ α a) (p : Fin 2 → K) (c : Fin 2) (hc : p c ≠ 0)
    (h : ∀ d, α (p d / p c) ≤ 1) : α (p c) = homOhcMax α p := by
  have hl (d : Fin 2) : α (p d) ≤ α (p c) := by
    have hd := h d
    rwa [map_div₀, div_le_one₀ (lt_of_le_of_ne (h0 _) ((map_ne_zero α).mpr hc).symm)] at hd
  exact le_antisymm (hom_ohc_le_max p c) (max_le (hl 0) (hl 1))

variable (k : Type u) [Field k] [Algebra k K] {i : I₄} {p q : Fin 2 → K}

theorem hom_qip_max_iff (h0 : ∀ a, 0 ≤ α a) (hi : HomQpgOn i p q) :
    (α (homQsmEval k hi (homQscU k i)) ≤ 1 ∧ α (homQsmEval k hi (homQscV k i)) ≤ 1) ↔
    (α (p i.1) = homOhcMax α p ∧ α (q i.2) = homOhcMax α q) := by
  constructor
  · rintro ⟨hu, hv⟩
    constructor
    · apply hom_qip_max h0 p i.1 hi.1
      intro d
      rw [← hom_qip_u k hi]
      split
      · rw [map_one, map_one]
      · exact hu
    · apply hom_qip_max h0 q i.2 hi.2
      intro d
      rw [← hom_qip_v k hi]
      split
      · rw [map_one, map_one]
      · exact hv
  · rintro ⟨hp, hq⟩
    have hd : ∀ c : Fin 2, c ≠ c + 1 := by decide
    have hu := hom_qsm_integral_row h0 hi.1 hp (i.1 + 1)
    have hv := hom_qsm_integral_row h0 hi.2 hq (i.2 + 1)
    rw [← hom_qip_u k hi, if_neg (hd i.1)] at hu
    rw [← hom_qip_v k hi, if_neg (hd i.2)] at hv
    exact ⟨hu, hv⟩
end

section
variable (k : Type u) [Field k] [NumberField k]

/-- The ring of integers, as a subring of the given field. -/
abbrev homQipS : Subring k := (integralClosure ℤ k).toSubring

theorem hom_qip_fraction : IsFractionRing (homQipS k) k :=
  inferInstanceAs (IsFractionRing (𝓞 k) k)

variable (v : HeightOneSpectrum (𝓞 k))

theorem hom_qip_emb (a : homQipS k) :
    homOhcEmb k (.inr v) a ∈ v.adicCompletionIntegers k :=
  HeightOneSpectrum.coe_algebraMap_mem (𝓞 k) k v (show 𝓞 k from a)

theorem hom_qip_mem_iff (a : HomOhcCompletion k (.inr v)) :
    a ∈ v.adicCompletionIntegers k ↔ homOhcAbs k (.inr v) a ≤ 1 :=
  (Valued.toNormedField.norm_le_one_iff (x := (show v.adicCompletion k from a))).symm

/-- At every finite place, integrality of the two affine coordinates is equivalent
to the two chosen row entries attaining the maxima. Ties are allowed. -/
theorem hom_qip_integral {i : I₄} {p q : Fin 2 → HomOhcCompletion k (.inr v)}
    (hi : HomQpgOn i p q) :
    letI := (homOhcEmb k (.inr v)).toAlgebra
    (homQsmEval k hi (homQscU k i) ∈ v.adicCompletionIntegers k ∧
      homQsmEval k hi (homQscV k i) ∈ v.adicCompletionIntegers k) ↔
    (homOhcAbs k (.inr v) (p i.1) = homOhcMax (homOhcAbs k (.inr v)) p ∧
      homOhcAbs k (.inr v) (q i.2) = homOhcMax (homOhcAbs k (.inr v)) q) := by
  letI := (homOhcEmb k (.inr v)).toAlgebra
  exact (and_congr (hom_qip_mem_iff k v _) (hom_qip_mem_iff k v _)).trans
    (hom_qip_max_iff k ((homOhcNumberField k).nonneg (.inr v)) hi)

end
end
end Manin

/-! ## The metric on each fiber -/

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite Matrix NumberField IsDedekindDomain
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
section MetricOnPoints
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (x : HomQipOver k K) {p q : Fin 2 → K} {i j : I₄} {α : K →*₀ ℝ}

/-- The induced metric is defined without a frame parameter. -/
def homQihMetric (α : K →*₀ ℝ) : HomQihAnti k x.val → ℝ :=
  let h := hom_qip_exists k x.val x.property
  homQihNorm k α h.choose_spec.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.choose_spec

theorem hom_qih_metric (h0 : ∀ a, 0 ≤ α a) (hi : HomQpgOn i p q)
    (hx : x.val = homQsmPoint k hi) (z : HomQihAnti k x.val) :
    homQihMetric k x α z = homQihNorm k α hi hx z :=
  hom_qih_norm k h0 hi _ hx (hom_qip_exists k x.val x.property).choose_spec.choose_spec.choose_spec.choose_spec z

/-- The linear map on the fiber above any point over k. -/
def homQihRight (g : SpecialLinearGroup (Fin 2) K) :
    HomQihAnti k x.val ≃ₗ[K] HomQihAnti k (homQipRight k x g).val :=
  let h := (hom_qip_moves k x g).choose_spec.choose_spec.choose_spec.choose_spec
  homQihAct k g h.choose h.choose_spec.choose h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2

theorem hom_qih_right (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x.val = homQsmPoint k hi)
    (hy : (homQipRight k x g).val = homQsmPoint k hj) :
    homQihRight k x g = homQihAct k g hi hj hx hy := by
  let h := (hom_qip_moves k x g).choose_spec.choose_spec.choose_spec.choose_spec
  exact hom_qih_act_rows k g h.choose h.choose_spec.choose hi hj
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2 hx hy

theorem hom_qih_max_chart (h0 : ∀ a, 0 ≤ α a) :
    ∃ (i : I₄) (p q : Fin 2 → K) (hi : HomQpgOn i p q), x.val = homQsmPoint k hi ∧
      α (p i.1) = homOhcMax α p ∧ α (q i.2) = homOhcMax α q := by
  obtain ⟨j,p,q,hj,hx⟩ := hom_qip_exists k x.val x.property
  obtain ⟨c,hc,hp⟩ := hom_qsm_max h0 p (fun h => hj.1 (by rw [h]; rfl))
  obtain ⟨d,hd,hq⟩ := hom_qsm_max h0 q (fun h => hj.2 (by rw [h]; rfl))
  exact ⟨(c,d),p,q,⟨hc,hd⟩,hx.trans (hom_qsm_point k hj _),hp,hq⟩

theorem hom_qih_max_norm (h0 : ∀ a, 0 ≤ α a) (hi : HomQpgOn i p q)
    (hx : x.val = homQsmPoint k hi) (hp : α (p i.1) = homOhcMax α p)
    (hq : α (q i.2) = homOhcMax α q) (z : HomQihAnti k x.val) :
    homQihMetric k x α z = α (homQihFrame k hi hx z) := by
  have hw : homQcmWeight α i p q = 1 := by
    rw [homQcmWeight, map_mul, ← hp, ← hq]
    exact div_self (mul_ne_zero ((map_ne_zero α).mpr hi.1) ((map_ne_zero α).mpr hi.2))
  rw [hom_qih_metric k x h0 hi hx, homQihNorm, homQcmAnti, homQcmTop, hw, map_one, one_pow,
    inv_one, one_mul, inv_one, mul_one]

end MetricOnPoints
end
end Manin

/-! ## Composition of the fiber maps -/

namespace Manin
open AlgebraicGeometry CategoryTheory Matrix
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
section Transport
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    {x y w : Spec (.of K) ⟶ homQpsX k}
    {p q : Fin 2 → K} {i j : I₄}

/-- Transport along the graph of the right action. Its endpoints are
explicit so the functorial identities need no dependent casts. -/
def homQihMove (g : SpecialLinearGroup (Fin 2) K) (H : HomQipMoves k x g y) :
    HomQihAnti k x ≃ₗ[K] HomQihAnti k y :=
  let h := H.choose_spec.choose_spec.choose_spec.choose_spec
  homQihAct k g h.choose h.choose_spec.choose h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2

theorem hom_qih_move (g : SpecialLinearGroup (Fin 2) K) (H : HomQipMoves k x g y)
    (hi : HomQpgOn i p q) (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (hx : x = homQsmPoint k hi) (hy : y = homQsmPoint k hj) :
    homQihMove k g H = homQihAct k g hi hj hx hy := by
  let h := H.choose_spec.choose_spec.choose_spec.choose_spec
  exact hom_qih_act_rows k g h.choose h.choose_spec.choose hi hj
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2 hx hy

theorem hom_qih_move_one (H : HomQipMoves k x 1 x) :
    homQihMove k 1 H = LinearEquiv.refl K _ := by
  obtain ⟨p,q,i,j,hi,hj,hx,hy⟩ := id H
  exact (hom_qih_move k 1 H hi hj hx hy).trans (hom_qih_act_one k hi hj hx hy)

theorem hom_qih_move_mul (g h : SpecialLinearGroup (Fin 2) K)
    (G : HomQipMoves k x g y) (H : HomQipMoves k y h w) (P : HomQipMoves k x (g*h) w) :
    (homQihMove k g G).trans (homQihMove k h H) = homQihMove k (g*h) P := by
  obtain ⟨p,q,i,j,hi,hj,hx,hy⟩ := id G
  obtain ⟨l,hl⟩ := hom_qip_target h hj
  have hm : HomQpgOn l (p ᵥ* (g*h).1) (q ᵥ* (g*h).1) := by
    simpa only [vecMul_vecMul, SpecialLinearGroup.coe_mul] using hl
  have hw : w = homQsmPoint k hl :=
    hom_qip_moves_unique k h H ⟨_,_,j,l,hj,hl,hy,rfl⟩
  have hw' : w = homQsmPoint k hm :=
    hom_qip_moves_unique k (g*h) P ⟨p,q,i,l,hi,hm,hx,rfl⟩
  rw [hom_qih_move k g G hi hj hx hy, hom_qih_move k h H hj hl hy hw,
    hom_qih_move k (g*h) P hi hm hx hw']
  exact hom_qih_act_comp k g h hi hj hl hm hx hy hw hw'

theorem hom_qih_move_right (x : HomQipOver k K) (g : SpecialLinearGroup (Fin 2) K) :
    homQihMove k g (hom_qip_moves k x g) = homQihRight k x g := rfl

end Transport

/-- The place factor is the induced metric computed with any representatives
of this projection, in any admissible chart. -/
theorem hom_qih_place_metric {k : Type u} [Field k] {I : Type*} {K : I → Type u}
    [∀ v, Field (K v)] (Pl : HomOhcPlaces k K) (a : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I)
    {i : I₄} {p q : Fin 2 → K v} (hi : HomQpgOn i p q)
    (hd : homQpgDet p q ≠ 0) (hy : homQpgPoint p q hd = y.1 v) :
    letI := (Pl.emb v).toAlgebra
    ∀ (x : HomQipOver k (K v)) (hx : x.val = homQsmPoint k hi),
      homQihMetric k x (Pl.abs v) (Pl.emb v a • homQihAt k hi hx) = homQihPlace Pl a y v := by
  letI := (Pl.emb v).toAlgebra
  intro x hx
  rw [hom_qih_metric k x (Pl.nonneg v) hi hx, hom_qih_norm_at, hom_qsm_matrix k (Pl.nonneg v) hi hd,
    hy, hom_qih_place, hom_qsm_place]

end
end Manin

/-! ## Four integral charts and their gluing -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u w
local notation "I₄" => Fin 2 × Fin 2

section IntegralModel
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] (S : Subring k)
local instance homQimAlg : Algebra S (HomQpgLaurent k) := inferInstance
local instance homQimRing (A : Subalgebra S (HomQpgLaurent k)) : CommRing A := A.toCommRing
local instance homQimAlgSub (A : Subalgebra S (HomQpgLaurent k)) : Algebra S A := A.algebra
local instance homQimMul (A : Subalgebra S (HomQpgLaurent k)) : Mul A := (homQimRing S A).toMul
local instance homQimAdd (A : Subalgebra S (HomQpgLaurent k)) : Add A := (homQimRing S A).toAdd
local instance homQimMonoid (A : Subalgebra S (HomQpgLaurent k)) : CommMonoid A :=
  (homQimRing S A).toCommMonoid

/-- The integral models of all four charts, inside the common Laurent algebra. -/
def homQimChart (i : I₄) : Subalgebra S (HomQpgLaurent k) := Algebra.adjoin S
  {(homQscU k i).val, (homQscV k i).val}

def homQimU (i : I₄) : homQimChart S i :=
  ⟨(homQscU k i).val, Algebra.subset_adjoin (Set.mem_insert _ _)⟩

def homQimV (i : I₄) : homQimChart S i :=
  ⟨(homQscV k i).val, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

def homQimOverlap (i j : I₄) := homQimChart S i ⊔ homQimChart S j

def homQimDen (i j : I₄) : homQimChart S i :=
  (if i.1 = j.1 then 1 else homQimU S i) * (if i.2 = j.2 then 1 else homQimV S i)

theorem hom_qim_den (i j : I₄) : (homQimDen S i j).val = (homQscDen k i j).val := by
  simp only [homQimDen, homQscDen, Subalgebra.coe_mul, apply_ite Subtype.val,
    Subalgebra.coe_one, homQimU, homQimV]

theorem hom_qim_le (i : I₄) : homQimChart S i ≤ (homQpgChart k i).restrictScalars S := by
  refine Algebra.adjoin_le ?_
  intro x hx
  rcases Set.mem_insert_iff.1 hx with rfl | hx
  · exact (homQscU k i).property
  · rw [Set.mem_singleton_iff] at hx
    exact hx.symm ▸ (homQscV k i).property

def homQimBase (i : I₄) : homQimChart S i →+* homQpgChart k i :=
  (Subalgebra.inclusion (hom_qim_le S i)).toRingHom

theorem hom_qim_finite (i : I₄) : Algebra.FiniteType S (homQimChart S i) := by
  rw [← Subalgebra.fg_iff_finiteType]
  classical
  exact ⟨{(homQscU k i).val, (homQscV k i).val}, by simp [homQimChart]⟩

theorem hom_qim_induction (i : I₄) (P : homQimChart S i → Prop)
    (hu : P (homQimU S i)) (hv : P (homQimV S i))
    (hc : ∀ s : S, P (algebraMap S (homQimChart S i) s))
    (ha : ∀ x y, P x → P y → P (x + y))
    (hm : ∀ x y, P x → P y → P (x * y)) (x : homQimChart S i) : P x := by
  rcases x with ⟨x,hx⟩
  refine Algebra.adjoin_induction (R := S)
    (s := {(homQscU k i).val, (homQscV k i).val}) (p := fun x hx => P ⟨x,hx⟩)
      ?_ hc (fun _ _ _ _ => ha _ _) (fun _ _ _ _ => hm _ _) hx
  intro y hy
  rcases Set.mem_insert_iff.1 hy with rfl | hy
  · exact hu
  · rw [Set.mem_singleton_iff] at hy
    subst y
    exact hv

theorem hom_qim_integral {K : Type w} [Field K] [Algebra k K] {i : I₄} {p q : Fin 2 → K}
    (hi : HomQpgOn i p q) (D : Subring K)
    (hc : ∀ s : S, algebraMap k K s.val ∈ D)
    (hu : homQsmEval k hi (homQscU k i) ∈ D)
    (hv : homQsmEval k hi (homQscV k i) ∈ D) :
    ∀ x, homQsmEval k hi (homQimBase S i x) ∈ D := by
  refine hom_qim_induction S i _ hu hv ?_ ?_ ?_
  · intro s
    change homQsmEval k hi (algebraMap k (homQpgChart k i) s.val) ∈ D
    rw [AlgHom.commutes]
    exact hc s
  · intro x y hx hy
    rw [RingHom.map_add, map_add]
    exact D.add_mem hx hy
  · intro x y hx hy
    rw [RingHom.map_mul, map_mul]
    exact D.mul_mem hx hy

def homQimPair (i j : I₄) : homQimOverlap S i j →+* homQpgOverlap k i j :=
  (Subalgebra.inclusion (show homQimOverlap S i j ≤ (homQpgOverlap k i j).restrictScalars S from
    sup_le ((hom_qim_le S i).trans (fun _ h => (show homQpgChart k i ≤ homQpgOverlap k i j from
      le_sup_left) h)) ((hom_qim_le S j).trans (fun _ h =>
      (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right) h)))).toRingHom

def homQimL (i j : I₄) : homQimChart S i →ₐ[S] homQimOverlap S i j := Subalgebra.inclusion le_sup_left
def homQimR (i j : I₄) : homQimChart S j →ₐ[S] homQimOverlap S i j := Subalgebra.inclusion le_sup_right

def homQimPairUnit {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    {A B C : Subalgebra R T} (h : A ≤ C) (g : B ≤ C) (x : A) (y : B)
    (hxy : x.val * y.val = 1) : Cˣ :=
  ⟨Subalgebra.inclusion h x, Subalgebra.inclusion g y, Subtype.ext hxy,
    Subtype.ext ((mul_comm _ _).trans hxy)⟩

def homQimUnit (i j : I₄) : HomQcsUnits (homQimOverlap S i j) :=
  homQimPairUnit (show homQimChart S i ≤ homQimOverlap S i j from le_sup_left)
    (show homQimChart S j ≤ homQimOverlap S i j from le_sup_right)
    (homQimDen S i j) (homQimDen S j i) (by rw [hom_qim_den, hom_qim_den, hom_qsc_inv])

def homQimJac (i j : I₄) : HomQcsUnits (homQimOverlap S i j) :=
  homQcsSigned i j (homQimUnit S i j)

theorem hom_qim_sign_map {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (i j : I₄) (a : Aˣ) (b : Bˣ) (h : f a.inv = b.inv) :
    f (homQcsSigned i j a).val = (homQcsSigned i j b).val := by
  change f ((homQcsEps _ i).val * (homQcsEps _ j).val * a.inv ^ 2) = _
  rw [map_mul, map_mul, map_pow, hom_qgc_sign, hom_qgc_sign, h]
  rfl

/-! The four-chart gluing of #64 over the coefficient subring. -/
section Localization

variable {S} (A : Subalgebra S (HomQpgLaurent k))

/-- Clear a power of s in the ambient Laurent ring. This also works when A
is already an overlap. -/
def homQimClear (s : A) : Subalgebra S (HomQpgLaurent k) where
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
theorem hom_qim_clear (i j : I₄) (h : homQimChart S i ≤ A) :
    A ⊔ homQimChart S j ≤ homQimClear A (Subalgebra.inclusion h (homQimDen S i j)) := by
  have hu := (homQimU S i).property
  have hv := (homQimV S i).property
  have ht := hom_qsc_transition k i j
  refine sup_le (fun x hx => ⟨0, by rwa [pow_zero, mul_one]⟩) (Algebra.adjoin_le ?_)
  intro x hx
  refine ⟨1, ?_⟩
  change x * (homQimDen S i j).val ^ 1 ∈ A
  rw [pow_one, hom_qim_den]
  apply h
  have hx' : (homQscU k j).val * (if i.1 = j.1 then 1 else (homQscU k i).val) ∈
      homQimChart S i := by
    have t := ht.1
    split_ifs at t ⊢
    · rw [mul_one, ← show (homQscU k i).val = (homQscU k j).val from congrArg Subtype.val t]
      exact hu
    · rw [mul_comm, show (homQscU k i).val * (homQscU k j).val = 1 from congrArg Subtype.val t]
      exact (homQimChart S i).one_mem
  have hy' : (homQscV k j).val * (if i.2 = j.2 then 1 else (homQscV k i).val) ∈
      homQimChart S i := by
    have t := ht.2
    split_ifs at t ⊢
    · rw [mul_one, ← show (homQscV k i).val = (homQscV k j).val from congrArg Subtype.val t]
      exact hv
    · rw [mul_comm, show (homQscV k i).val * (homQscV k j).val = 1 from congrArg Subtype.val t]
      exact (homQimChart S i).one_mem
  simp only [homQscDen, Subalgebra.coe_mul, apply_ite Subtype.val, Subalgebra.coe_one]
  rcases Set.mem_insert_iff.1 hx with rfl | hx
  · rw [← mul_assoc]
    exact (homQimChart S i).mul_mem hx' (by split <;> [exact (homQimChart S i).one_mem; exact hv])
  · rw [Set.mem_singleton_iff] at hx
    rw [hx, mul_left_comm]
    exact (homQimChart S i).mul_mem (by split <;> [exact (homQimChart S i).one_mem; exact hu]) hy'

/-- Localization for the specific inclusion of two subalgebras. -/
def HomQimLoc {B : Subalgebra S (HomQpgLaurent k)} (h : A ≤ B) (s : A) : Prop :=
  letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
  IsLocalization.Away s B

theorem hom_qim_of_clear {B : Subalgebra S (HomQpgLaurent k)}
    (h : A ≤ B) (s : A) (t : B) (hi : s.val * t.val = 1) (hc : B ≤ homQimClear A s) :
    HomQimLoc A h s := by
  unfold HomQimLoc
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
theorem hom_qim_localization (i j : I₄) (h : homQimChart S i ≤ A) :
    HomQimLoc A (show A ≤ A ⊔ homQimChart S j from le_sup_left)
      (Subalgebra.inclusion h (homQimDen S i j)) := by
  have h' : homQimChart S j ≤ A ⊔ homQimChart S j := le_sup_right
  refine hom_qim_of_clear A (B := A ⊔ homQimChart S j) le_sup_left _
    ⟨(homQimDen S j i).val, h' (homQimDen S j i).property⟩ ?_ (hom_qim_clear A i j h)
  change (homQimDen S i j).val * (homQimDen S j i).val = 1
  rw [hom_qim_den, hom_qim_den, hom_qsc_inv]

end Localization

section Schemes
variable {S} {A B C : Subalgebra S (HomQpgLaurent k)}

/-- Contravariant scheme arrow associated to restriction. -/
def homQimRes (h : A ≤ B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom)

theorem hom_qim_comp (h : A ≤ B) (g : B ≤ C) :
    homQimRes g ≫ homQimRes h = homQimRes (h.trans g) := by
  unfold homQimRes
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem hom_qim_id (h : A ≤ A) : homQimRes h = 𝟙 _ := by
  change Spec.map (𝟙 (CommRingCat.of A)) = _
  rw [Spec.map_id]

theorem hom_qim_open_of_loc (h : A ≤ B) (s : A) (hs : HomQimLoc A h s) :
    IsOpenImmersion (homQimRes h) := by
  letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsLocalization.Away s B := hs
  exact IsOpenImmersion.of_isLocalization (S := B) s

theorem hom_qim_open (i j : I₄) (h : homQimChart S i ≤ A) :
    IsOpenImmersion (homQimRes (show A ≤ A ⊔ homQimChart S j from le_sup_left)) :=
  hom_qim_open_of_loc _ _ (hom_qim_localization A i j h)

end Schemes

set_option maxHeartbeats 650000 in
theorem hom_qim_base_change {R D T P : Subalgebra S (HomQpgLaurent k)}
    (a : R ≤ D) (b : R ≤ T) (c : D ≤ P) (d : T ≤ P)
    (s : R) (ht : HomQimLoc R b s) (hp : HomQimLoc D c (Subalgebra.inclusion a s)) :
    IsPullback (homQimRes c) (homQimRes d) (homQimRes a) (homQimRes b) := by
  letI : Algebra R D := (Subalgebra.inclusion a).toRingHom.toAlgebra
  letI : Algebra R T := (Subalgebra.inclusion b).toRingHom.toAlgebra
  letI : Algebra R P := (Subalgebra.inclusion (a.trans c)).toRingHom.toAlgebra
  letI : Algebra D P := (Subalgebra.inclusion c).toRingHom.toAlgebra
  letI : Algebra T P := (Subalgebra.inclusion d).toRingHom.toAlgebra
  haveI : IsScalarTower R D P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R T P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization.Away s T := ht
  haveI : IsLocalization (Algebra.algebraMapSubmonoid D (.powers s)) P := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact hp
  haveI := Algebra.isPushout_of_isLocalization (.powers s) T D P
  exact isPullback_Spec_map_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout R D T P)

/-- Each triple uses the subalgebra generated by its three charts. -/
def homQimTriple (i j l : I₄) : Subalgebra S (HomQpgLaurent k) :=
  homQimOverlap S i j ⊔ homQimChart S l

theorem hom_qim_third (i j l : I₄) :
    homQimOverlap S i l ≤ homQimTriple S i j l :=
  sup_le (le_sup_left.trans le_sup_left) le_sup_right

/-- The triple is the actual intersection of the two principal opens
inside the affine scheme for i. -/
theorem hom_qim_pullback (i j l : I₄) :
    IsPullback
      (homQimRes (show homQimOverlap S i j ≤ homQimTriple S i j l from le_sup_left))
      (homQimRes (hom_qim_third S i j l))
      (homQimRes (show homQimChart S i ≤ homQimOverlap S i j from le_sup_left))
      (homQimRes (show homQimChart S i ≤ homQimOverlap S i l from le_sup_left)) := by
  refine hom_qim_base_change S _ _ _ _ (homQimDen S i l) ?_ ?_
  · exact hom_qim_localization (homQimChart S i) i l le_rfl
  · exact hom_qim_localization (homQimOverlap S i j) i l le_sup_left

/-- Rotate the three charts by first expressing their intersection
as the spectrum of the triple ring. -/
theorem hom_qim_rotate_le (i j l : I₄) :
    homQimTriple S j l i ≤ homQimTriple S i j l := by
  unfold homQimTriple homQimOverlap
  exact le_of_eq (by ac_rfl)

def homQimRotate (i j l : I₄) :=
  (hom_qim_pullback S i j l).isoPullback.inv ≫
  homQimRes (hom_qim_rotate_le S i j l) ≫
  (hom_qim_pullback S j l i).isoPullback.hom

theorem hom_qim_cycle (i j l : I₄) :
    homQimRotate S i j l ≫ homQimRotate S j l i ≫ homQimRotate S l i j = 𝟙 _ := by
  unfold homQimRotate
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (homQimRes _) (homQimRes _), hom_qim_comp,
    ← Category.assoc (homQimRes _) (homQimRes _), hom_qim_comp, hom_qim_id,
    Category.id_comp, Iso.inv_hom_id]

theorem hom_qim_glue_face (i j l : I₄) :
    homQimRotate S i j l ≫ pullback.snd _ _ = pullback.fst _ _ ≫
      homQimRes (show homQimOverlap S j i ≤ homQimOverlap S i j from le_of_eq (sup_comm _ _)) := by
  unfold homQimRotate
  rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd, hom_qim_comp,
    ← (hom_qim_pullback S i j l).isoPullback_inv_fst, Category.assoc, hom_qim_comp]

theorem hom_qim_self (i : I₄) :
    IsIso (homQimRes (show homQimChart S i ≤ homQimOverlap S i i from le_sup_left)) := by
  refine ⟨homQimRes (le_of_eq (sup_idem (homQimChart S i))), ?_, ?_⟩ <;>
    rw [hom_qim_comp, hom_qim_id]

/-- Actual scheme gluing data. We use ULift to match the universe of k. -/
def homQimGlue : Scheme.GlueData.{u} where
  J := ULift.{u} I₄
  U i := Spec (.of (homQimChart S i.down))
  V x := Spec (.of (homQimOverlap S x.1.down x.2.down))
  f i j := homQimRes le_sup_left
  f_open i j := hom_qim_open i.down j.down le_rfl
  f_mono i j := by
    haveI := hom_qim_open (S := S) (A := homQimChart S i.down) i.down j.down le_rfl
    infer_instance
  f_id i := hom_qim_self S i.down
  t i j := homQimRes (le_of_eq (sup_comm _ _))
  t_id _ := hom_qim_id _
  t' i j l := homQimRotate S i.down j.down l.down
  t_fac i j l := hom_qim_glue_face S i.down j.down l.down
  cocycle i j l := hom_qim_cycle S i.down j.down l.down

/-- Open cover of the scheme so constructed. -/
def homQimCover : (homQimGlue S).glued.OpenCover :=
  (homQimGlue S).openCover

def homQimLocalBase (A : Subalgebra S (HomQpgLaurent k)) :
    Spec (.of A) ⟶ Spec (.of S) := Spec.map (CommRingCat.ofHom (algebraMap S A))

theorem hom_qim_res_base {A B : Subalgebra S (HomQpgLaurent k)} (h : A ≤ B) :
    homQimRes h ≫ homQimLocalBase S A = homQimLocalBase S B := by
  rw [homQimRes, homQimLocalBase, homQimLocalBase, ← Spec.map_comp]
  congr 1

def homQimStructure : (homQimGlue S).glued ⟶ Spec (.of S) := by
  fapply Multicoequalizer.desc
  · exact fun i => homQimLocalBase S (homQimChart S i.down)
  rintro ⟨i, j⟩
  change homQimRes le_sup_left ≫ homQimLocalBase S (homQimChart S i.down) =
    (homQimRes (show homQimOverlap S j.down i.down ≤ homQimOverlap S i.down j.down
      from le_of_eq (sup_comm _ _)) ≫ homQimRes le_sup_left) ≫
        homQimLocalBase S (homQimChart S j.down)
  rw [Category.assoc, hom_qim_res_base, hom_qim_res_base, hom_qim_res_base]
  rfl

theorem hom_qim_base_local (i : (homQimGlue S).J) :
    (homQimGlue S).ι i ≫ homQimStructure S = homQimLocalBase S (homQimChart S i.down) :=
  Multicoequalizer.π_desc _ _ _ _ _

theorem hom_qim_finite_type :
    LocallyOfFiniteType (homQimStructure S) ∧ QuasiCompact (homQimStructure S) := by
  constructor
  · apply IsLocalAtSource.of_openCover (P := @LocallyOfFiniteType) (homQimCover S)
    intro i
    change LocallyOfFiniteType ((homQimGlue S).ι i ≫ homQimStructure S)
    rw [hom_qim_base_local]
    exact HasRingHomProperty.Spec_iff.mpr
      (algebraMap_finiteType_iff_algebra_finiteType.mpr (hom_qim_finite S i.down))
  · apply (quasiCompact_over_affine_iff _).mpr
    haveI : Finite (homQimCover S).J := inferInstanceAs (Finite (ULift.{u} I₄))
    haveI : ∀ i, CompactSpace ((homQimCover S).obj i) :=
      fun i => inferInstanceAs (CompactSpace (Spec (.of (homQimChart S i.down))))
    exact (homQimCover S).compactSpace

abbrev homQimX := (homQimGlue S).glued

abbrev homQimIn (i : I₄) : Spec (.of (homQimChart S i)) ⟶ homQimX S :=
  (homQimGlue S).ι (ULift.up i)

theorem hom_qim_pair_pullback (i j : I₄) :
    IsPullback
      (homQimRes (show homQimChart S i ≤ homQimOverlap S i j from le_sup_left))
      (homQimRes (show homQimChart S j ≤ homQimOverlap S i j from le_sup_right))
      (homQimIn S i) (homQimIn S j) := by
  have h : IsPullback
      (homQimRes (show homQimChart S i ≤ homQimOverlap S i j from le_sup_left))
      (homQimRes (show homQimOverlap S j i ≤ homQimOverlap S i j from le_of_eq (sup_comm _ _)) ≫
        homQimRes le_sup_left)
      (homQimIn S i) (homQimIn S j) :=
    IsPullback.of_isLimit ((homQimGlue S).vPullbackConeIsLimit (ULift.up i) (ULift.up j))
  rw [hom_qim_comp] at h
  exact h

open scoped nonZeroDivisors

section Fiber
variable [IsFractionRing S k]

/-- Clearing scalar denominators, separate from localizing a coordinate on an overlap. -/
theorem hom_qim_scalar (i : I₄) (x : homQpgChart k i) :
    ∃ d : (↥S)⁰, x.val * algebraMap S (HomQpgLaurent k) d.val ∈ homQimChart S i := by
  let A := homQimChart S i
  obtain ⟨x,hx⟩ := x
  refine Algebra.adjoin_induction (R := k)
    (s := {(homQscU k i).val, (homQscV k i).val}) (p := fun x _ =>
      ∃ d : (↥S)⁰, x * algebraMap S (HomQpgLaurent k) d.val ∈ A) ?_ ?_ ?_ ?_ hx
  · intro y hy
    exact ⟨1, by rw [Submonoid.coe_one, map_one, mul_one]; exact Algebra.subset_adjoin hy⟩
  · intro c
    obtain ⟨⟨a,d⟩,h⟩ := IsLocalization.surj (nonZeroDivisors (↥S)) c
    have eq : c * algebraMap S k d.val = algebraMap S k a := h
    refine ⟨d, ?_⟩
    rw [IsScalarTower.algebraMap_apply S k (HomQpgLaurent k), ← map_mul, eq,
      ← IsScalarTower.algebraMap_apply]
    exact A.algebraMap_mem a
  · rintro y z _ _ ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c*d, ?_⟩
    rw [Submonoid.coe_mul, map_mul, add_mul, ← mul_assoc, mul_comm (algebraMap _ _ c.val),
      ← mul_assoc]
    exact A.add_mem (A.mul_mem hc (A.algebraMap_mem d.val)) (A.mul_mem hd (A.algebraMap_mem c.val))
  · rintro y z _ _ ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c*d, by rw [Submonoid.coe_mul, map_mul, mul_mul_mul_comm]; exact A.mul_mem hc hd⟩

/-- The affine generic fiber comparison uses the actual map to the #69 coordinates. -/
theorem hom_qim_generic (i : I₄) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (homQimBase S i))) (homQpsLocalBase k (homQpgChart k i))
      (homQimLocalBase S (homQimChart S i)) (Spec.map (CommRingCat.ofHom (algebraMap S k))) := by
  let A := homQimChart S i
  let B := homQpgChart k i
  letI : Algebra A B := (homQimBase S i).toAlgebra
  haveI : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors (↥S))) B := by
    constructor
    · rintro ⟨_,d,hd,rfl⟩
      exact (IsLocalization.map_units k (⟨d,hd⟩ : (↥S)⁰)).map (algebraMap k B)
    · intro x
      obtain ⟨d,hd⟩ := hom_qim_scalar S i x
      exact ⟨⟨⟨_,hd⟩,⟨_,d.val,d.property,rfl⟩⟩, Subtype.ext rfl⟩
    · intro x y h
      have h' : x = y := Subtype.ext (congrArg (fun b : B => b.val) h)
      exact ⟨1, by rw [h']⟩
  haveI := Algebra.isPushout_of_isLocalization (nonZeroDivisors (↥S)) k A B
  exact isPullback_Spec_map_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout (↥S) A k B)

end Fiber

local instance homQimMonoid' (A : Subalgebra S (HomQpgLaurent k)) : Monoid A :=
  (homQimRing S A).toMonoid
/-! Descent over the integral base by the same signed transition law as #76. -/
abbrev homQimA (i : I₄) := Spec (.of (homQimChart S i))
def homQimOpen (i : I₄) := (homQimIn S i).opensRange

theorem hom_qim_cover : iSup (homQimOpen S) = ⊤ := by
  apply top_unique
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨((homQimCover S).f x).down, (homQimCover S).covers x⟩

variable {S} {U V : (homQimX S).Opens} {i j l : I₄}

def homQimLift (a : U ≤ homQimOpen S i) : U.toScheme ⟶ homQimA S i :=
  IsOpenImmersion.lift (homQimIn S i) U.ι (by rw [U.range_ι]; exact a)

theorem hom_qim_lift (a : U ≤ homQimOpen S i) :
    homQimLift a ≫ homQimIn S i = U.ι := IsOpenImmersion.lift_fac _ _ _

def homQimValue (a : U ≤ homQimOpen S i) : homQimChart S i →+* Γ(homQimX S,U) :=
  homQgcEval (homQimLift a)

theorem hom_qim_value_res (a : U ≤ homQimOpen S i) (h : V ≤ U) (x : homQimChart S i) :
    homQgcRes h (homQimValue a x) = homQimValue (h.trans a) x := by
  have e : (homQimX S).homOfLE h ≫ homQimLift a = homQimLift (h.trans a) := by
    rw [← cancel_mono (homQimIn S i), Category.assoc, hom_qim_lift,
      Scheme.homOfLE_ι, hom_qim_lift]
  rw [homQimValue, hom_qgc_eval_res, e]
  rfl

theorem hom_qim_pair_value (a : U ≤ homQimOpen S i) (b : U ≤ homQimOpen S j) :
    ∃ f : homQimOverlap S i j →+* Γ(homQimX S,U),
      (∀ x, f (homQimL S i j x) = homQimValue a x) ∧
      (∀ y, f (homQimR S i j y) = homQimValue b y) := by
  let p := hom_qim_pair_pullback S i j
  let w := (hom_qim_lift a).trans (hom_qim_lift b).symm
  let t := p.lift (homQimLift a) (homQimLift b) w
  refine ⟨homQgcEval t, fun x => ?_, fun y => ?_⟩
  · exact (hom_qgc_eval_map (homQimL S i j).toRingHom t x).trans
      (congrArg (fun q => homQgcEval q x) (p.lift_fst _ _ w))
  · exact (hom_qgc_eval_map (homQimR S i j).toRingHom t y).trans
      (congrArg (fun q => homQgcEval q y) (p.lift_snd _ _ w))

theorem hom_qim_pair_eq {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    {A B C : Subalgebra R T}
    (h : A ≤ C) (g : B ≤ C) (x : A) (y : B) (z : A) (he : x.val = z.val * y.val) :
    Subalgebra.inclusion h x = Subalgebra.inclusion h z * Subalgebra.inclusion g y :=
  Subtype.ext he

theorem hom_qim_on_den (a : U ≤ homQimOpen S i) (b : U ≤ homQimOpen S j) (l : I₄) :
    homQimValue a (homQimDen S i j) * homQimValue b (homQimDen S j l) =
      homQimValue a (homQimDen S i l) :=
  (hom_qim_pair_value a b).elim fun f h =>
    (hom_qgc_product (homQimL S i j) (homQimR S i j) f (homQimValue a) (homQimValue b) h.1 h.2
      (homQimDen S i l) (homQimDen S i j) (homQimDen S j l)
      (hom_qim_pair_eq (show homQimChart S i ≤ homQimOverlap S i j from le_sup_left)
        (show homQimChart S j ≤ homQimOverlap S i j from le_sup_right)
        (homQimDen S i l) (homQimDen S j l) (homQimDen S i j)
        (by rw [hom_qim_den, hom_qim_den, hom_qim_den, hom_qgc_mono]))).symm

def homQimDiv (S : Subring k) (n : ℕ) : HomQgcLaw (homQimOpen S) where
  t _ i j _ b := homQimValue b (homQimDen S j i) ^ n
  res _ _ _ _ _ := by rw [map_pow, hom_qim_value_res]
  self _ i _ := by simp only [homQimDen, if_true, one_mul, map_one, one_pow]
  tri _ i j l _ b c := by rw [← mul_pow, hom_qim_on_den c b i]

theorem hom_qim_jac_val (S : Subring k) (i j : I₄) :
    (homQimJac S i j).val =
      (homQcsEps (homQimOverlap S i j) i).val * (homQcsEps (homQimOverlap S i j) j).val *
        (homQimR S i j (homQimDen S j i)) ^ 2 := rfl

def homQimJacob (S : Subring k) := homQgcTwist (homQimDiv S 2)

theorem hom_qim_jacobian (a : U ≤ homQimOpen S i) (b : U ≤ homQimOpen S j)
    (f : homQimOverlap S i j →+* Γ(homQimX S,U))
    (hf : ∀ y, f (homQimR S i j y) = homQimValue b y) :
    (homQimJacob S).t U i j a b = f (homQimJac S i j).val := by
  rw [hom_qim_jac_val, map_mul, map_mul, map_pow, hf, hom_qgc_sign, hom_qgc_sign,
    mul_comm (homQcsEps _ i).val]
  rfl

def homQimAnti (S : Subring k) : (homQimX S).Modules :=
  homQgcSheaf (homQimJacob S)

def homQimCartier (S : Subring k) (n : ℕ) : (homQimX S).Modules :=
  homQgcSheaf (homQimDiv S n)

def homQimGlobal (S : Subring k) : homQimAnti S ≅ homQimCartier S 2 :=
  homQgcIso (homQimDiv S 2)

theorem hom_qim_face {R K T : Type u} [CommRing R] [CommRing K] [CommRing T]
    [Algebra R K] [Algebra R T] [Algebra K T] [IsScalarTower R K T]
    {A C : Subalgebra R T} {B D : Subalgebra K T}
    (l : A ≤ C) (r : B ≤ D) (m : C ≤ D.restrictScalars R)
    (x : A) (y : B) (h : x.val = y.val) :
    (Subalgebra.inclusion m).toRingHom (Subalgebra.inclusion l x) = Subalgebra.inclusion r y :=
  Subtype.ext h

theorem hom_qim_pair_den (S : Subring k) (i j : I₄) :
    homQimPair S i j (homQimR S i j (homQimDen S j i)) =
      homQcsR k i j (homQscDen k j i) :=
  hom_qim_face (show homQimChart S j ≤ homQimOverlap S i j from le_sup_right)
    (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)
    (show homQimOverlap S i j ≤ (homQpgOverlap k i j).restrictScalars S from
      fun x hx => (homQimPair S i j ⟨x,hx⟩).property)
    (homQimDen S j i) (homQscDen k j i) (hom_qim_den S j i)

theorem hom_qim_jac (S : Subring k) (i j : I₄) :
    homQimPair S i j (homQimJac S i j).val = (homQcsJac k i j).val := by
  exact hom_qim_sign_map (homQimPair S i j) i j (homQimUnit S i j) (homQcsUnit k i j)
    (hom_qim_pair_den S i j)

end IntegralModel
end
end Manin

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
local notation "I₄" => Fin 2 × Fin 2

/-! ## The global generic fiber of the integral model -/

section Generic
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] homQimAlg homQimRing homQimAlgSub homQimMul homQimAdd homQimMonoid
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 700000
variable {k : Type u} [Field k] (S : Subring k)

theorem hom_qim_pull_range {X Y Z P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y}
    {i : X ⟶ Z} {f : Y ⟶ Z} [IsOpenImmersion i] (h : IsPullback p q i f)
    (x : Y) (hx : f.base x ∈ Set.range i.base) : x ∈ Set.range q.base := by
  obtain ⟨z,hz⟩ := (IsOpenImmersion.range_pullback_snd_of_left i f).ge hx
  refine ⟨h.isoPullback.inv.base z, ?_⟩
  rw [← Scheme.comp_base_apply, h.isoPullback_inv_snd, hz]

theorem hom_qim_pair_range (i j : I₄) :
    Set.range (homQimRes (show homQimChart S i ≤ homQimOverlap S i j from le_sup_left)).base =
      (PrimeSpectrum.basicOpen (homQimDen S i j)).1 := by
  letI := (Subalgebra.inclusion
    (show homQimChart S i ≤ homQimOverlap S i j from le_sup_left)).toRingHom.toAlgebra
  haveI : IsLocalization.Away (homQimDen S i j) (homQimOverlap S i j) :=
    hom_qim_localization (homQimChart S i) i j le_rfl
  exact PrimeSpectrum.localization_away_comap_range (homQimOverlap S i j) (homQimDen S i j)

theorem hom_qim_include {R K T : Type u} [CommRing R] [CommRing K] [CommRing T]
    [Algebra R K] [Algebra R T] [Algebra K T] [IsScalarTower R K T]
    {A : Subalgebra R T} {B : Subalgebra K T}
    (m : A ≤ B.restrictScalars R) (x : A) (y : B) (h : x.val = y.val) :
    (Subalgebra.inclusion m).toRingHom x = y := Subtype.ext h

theorem hom_qim_base_den (i j : I₄) :
    homQimBase S i (homQimDen S i j) = homQscDen k i j :=
  hom_qim_include (hom_qim_le S i) (homQimDen S i j) (homQscDen k i j) (hom_qim_den S i j)

abbrev homQimProj (i : I₄) : homQpsA k i ⟶ Spec (.of (homQimChart S i)) :=
  Spec.map (CommRingCat.ofHom (homQimBase S i))

theorem hom_qim_transfer {R K T : Type u} [CommRing R] [CommRing K] [CommRing T]
    [Algebra R K] [Algebra R T] [Algebra K T] [IsScalarTower R K T]
    {A C : Subalgebra R T} {B D : Subalgebra K T}
    (l : A ≤ C) (r : B ≤ D) (m : C ≤ D.restrictScalars R) (n : A ≤ B.restrictScalars R) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion r).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion n).toRingHom) =
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion m).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion l).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem hom_qim_proj_pair (i j : I₄) :
    homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left) ≫
      homQimProj S i ≫ homQimIn S i =
    homQscRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right) ≫
      homQimProj S j ≫ homQimIn S j := by
  let g := Spec.map (CommRingCat.ofHom (homQimPair S i j))
  have e (l : I₄) (h : homQpgChart k l ≤ homQpgOverlap k i j)
      (a : homQimChart S l ≤ homQimOverlap S i j) :
      homQscRes h ≫ homQimProj S l = g ≫ homQimRes a :=
    hom_qim_transfer a h
      (show homQimOverlap S i j ≤ (homQpgOverlap k i j).restrictScalars S from
        fun x hx => (homQimPair S i j ⟨x,hx⟩).property) (hom_qim_le S l)
  rw [← Category.assoc, ← Category.assoc, e i _ le_sup_left, e j _ le_sup_right,
    Category.assoc, Category.assoc, (hom_qim_pair_pullback S i j).w]


abbrev homQimGeneric :=
  pullback (homQimStructure S) (Spec.map (CommRingCat.ofHom (algebraMap S k)))

theorem hom_qim_in_over (i : I₄) :
    homQimIn S i ≫ homQimStructure S = homQimLocalBase S (homQimChart S i) :=
  hom_qim_base_local S (ULift.up i)

variable [IsFractionRing S k]

def homQimGenericIn (i : I₄) : homQpsA k i ⟶ homQimGeneric S :=
  pullback.lift (homQimProj S i ≫ homQimIn S i) (homQpsLocalBase k (homQpgChart k i))
    (by rw [Category.assoc, hom_qim_in_over]; exact (hom_qim_generic S i).w)

theorem hom_qim_generic_fst (i : I₄) :
    homQimGenericIn S i ≫ pullback.fst _ _ = homQimProj S i ≫ homQimIn S i :=
  pullback.lift_fst _ _ _

theorem hom_qim_generic_snd (i : I₄) :
    homQimGenericIn S i ≫ pullback.snd _ _ = homQpsLocalBase k (homQpgChart k i) :=
  pullback.lift_snd _ _ _

theorem hom_qim_generic_open (i : I₄) :
    IsPullback (homQimProj S i) (homQimGenericIn S i) (homQimIn S i)
      (pullback.fst (homQimStructure S) (Spec.map (CommRingCat.ofHom (algebraMap S k)))) := by
  refine IsPullback.of_bot ?_ (hom_qim_generic_fst S i).symm (IsPullback.of_hasPullback _ _)
  rw [hom_qim_generic_snd, hom_qim_in_over]
  exact hom_qim_generic S i

theorem hom_qim_generic_pair (i j : I₄) :
    homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left) ≫ homQimGenericIn S i =
    homQscRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right) ≫ homQimGenericIn S j := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hom_qim_generic_fst, hom_qim_generic_fst]
    exact hom_qim_proj_pair S i j
  · rw [Category.assoc, Category.assoc, hom_qim_generic_snd, hom_qim_generic_snd,
      hom_qps_res_base, hom_qps_res_base]

theorem hom_qim_generic_intersection (i j : I₄) (x : homQpsA k i)
    (hx : (homQimGenericIn S i).base x ∈ Set.range (homQimGenericIn S j).base) :
    x ∈ Set.range (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).base := by
  obtain ⟨y,hy⟩ := hx
  have e := congrArg (pullback.fst (homQimStructure S)
    (Spec.map (CommRingCat.ofHom (algebraMap S k)))).base hy
  rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply, hom_qim_generic_fst,
    hom_qim_generic_fst, Scheme.comp_base_apply, Scheme.comp_base_apply] at e
  have h := hom_qim_pull_range (hom_qim_pair_pullback S i j).flip ((homQimProj S i).base x)
    ⟨(homQimProj S j).base y,e⟩
  rw [hom_qim_pair_range] at h
  rw [hom_qps_pair_range]
  change PrimeSpectrum.comap (homQimBase S i) x ∈ PrimeSpectrum.basicOpen (homQimDen S i j) at h
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at h
  rw [hom_qim_base_den] at h
  exact h

theorem hom_qim_generic_compat (i j : (homQscGlue k).J) :
    (homQscGlue k).t i j ≫ (homQscGlue k).f j i ≫ homQimGenericIn S j.down =
      (homQscGlue k).f i j ≫ homQimGenericIn S i.down := by
  change homQscRes (show homQpgOverlap k j.down i.down ≤ homQpgOverlap k i.down j.down
    from le_of_eq (sup_comm _ _)) ≫ homQscRes le_sup_left ≫ homQimGenericIn S j.down =
    homQscRes le_sup_left ≫ homQimGenericIn S i.down
  rw [← Category.assoc, hom_qsc_comp]
  exact (hom_qim_generic_pair S i.down j.down).symm

theorem hom_qim_generic_exists :
    ∃ e : (homQscGlue k).glued ≅ homQimGeneric S,
      ∀ i : (homQscGlue k).J, (homQscGlue k).ι i ≫ e.hom = homQimGenericIn S i.down := by
  let p : ∀ i : (homQscGlue k).J, (homQscGlue k).U i ⟶ homQimGeneric S :=
    fun i => homQimGenericIn S i.down
  haveI : ∀ i, IsOpenImmersion (p i) := fun i =>
    MorphismProperty.of_isPullback (hom_qim_generic_open S i.down) inferInstance
  refine hom_qps_glue (homQscGlue k) p (hom_qim_generic_compat S) ?_ ?_
  · intro x
    let y := (pullback.fst (homQimStructure S) (Spec.map (CommRingCat.ofHom (algebraMap S k)))).base x
    let i := (homQimCover S).f y
    exact ⟨i, hom_qim_pull_range (hom_qim_generic_open S i.down) x ((homQimCover S).covers y)⟩
  · exact fun i j => hom_qim_generic_intersection S i.down j.down

/-- The product over the field as the generic fiber of the integral gluing. -/
def homQimGenericIso : homQpsX k ≅ homQimGeneric S :=
  (homQpsIso k).symm ≪≫ (hom_qim_generic_exists S).choose

theorem hom_qim_generic_chart (i : I₄) :
    homQpsChart k i ≫ (homQimGenericIso S).hom = homQimGenericIn S i := by
  rw [← hom_qps_iso_chart, homQimGenericIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact (hom_qim_generic_exists S).choose_spec (ULift.up i)

theorem hom_qim_generic_over :
    (homQimGenericIso S).hom ≫ pullback.snd _ _ = homQpsStructure k := by
  rw [← cancel_epi (homQpsIso k).hom]
  apply (homQscGlue k).openCover.hom_ext
  intro i
  change homQpsIn k i.down ≫ _ = homQpsIn k i.down ≫ _
  rw [← Category.assoc, ← Category.assoc _ (homQpsIso k).hom, hom_qps_iso_chart,
    ← Category.assoc, hom_qim_generic_chart, hom_qim_generic_snd, hom_qps_chart_base]

def homQimSpecialize : homQpsX k ⟶ homQimX S :=
  (homQimGenericIso S).hom ≫ pullback.fst _ _

theorem hom_qim_specialize (i : I₄) :
    homQpsChart k i ≫ homQimSpecialize S = homQimProj S i ≫ homQimIn S i := by
  rw [homQimSpecialize, ← Category.assoc, hom_qim_generic_chart, hom_qim_generic_fst]

theorem hom_qim_global_square :
    IsPullback (homQimSpecialize S) (homQpsStructure k) (homQimStructure S)
      (Spec.map (CommRingCat.ofHom (algebraMap S k))) := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ (homQimGenericIso S) rfl (hom_qim_generic_over S)
  rw [homQimSpecialize, Category.assoc, pullback.condition, ← Category.assoc, hom_qim_generic_over]

theorem hom_qim_chart_square (i : I₄) :
    IsPullback (homQimProj S i) (homQpsChart k i) (homQimIn S i) (homQimSpecialize S) := by
  refine IsPullback.of_bot ?_ (hom_qim_specialize S i).symm (hom_qim_global_square S)
  rw [hom_qps_chart_base, hom_qim_in_over]
  exact hom_qim_generic S i

theorem hom_qim_preimage (i : I₄) :
    homQimSpecialize S ⁻¹ᵁ (homQimIn S i).opensRange = homQgcOpen k i := by
  apply TopologicalSpace.Opens.ext
  apply Set.Subset.antisymm
  · exact hom_qim_pull_range (hom_qim_chart_square S i)
  · rintro _ ⟨x,rfl⟩
    exact ⟨(homQimProj S i).base x, congrArg (fun f : homQpsA k i ⟶ homQimX S => f.base x)
      (hom_qim_specialize S i).symm⟩

theorem hom_qim_eval_resLE {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (e : V ≤ f ⁻¹ᵁ U) {A : Type u} [CommRing A] (p : U.toScheme ⟶ Spec (.of A)) (a : A) :
    f.appLE U V e (homQgcEval p a) = homQgcEval (f.resLE U V e ≫ p) a := by
  have h : U.topIso.hom ≫ f.appLE U V e = (f.resLE U V e).appTop ≫ V.topIso.hom :=
    (arrowResLEAppIso f U V e).hom.w
  have h' : (Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop ≫ U.topIso.hom ≫ f.appLE U V e =
      (Scheme.ΓSpecIso (.of A)).inv ≫ (f.resLE U V e ≫ p).appTop ≫ V.topIso.hom := by
    rw [h, Scheme.comp_appTop, Category.assoc]
  exact CategoryTheory.congr_fun h' a

theorem hom_qim_generic_value {U : (homQimX S).Opens} {V : (homQpsX k).Opens}
    (e : V ≤ homQimSpecialize S ⁻¹ᵁ U) {i : I₄} (a : V ≤ homQgcOpen k i)
    (p : U.toScheme ⟶ Spec (.of (homQimChart S i))) (hp : p ≫ homQimIn S i = U.ι)
    (b : homQimChart S i) :
    (homQimSpecialize S).appLE U V e (homQgcEval p b) = homQgcValue a (homQimBase S i b) := by
  have h : (homQimSpecialize S).resLE U V e ≫ p = homQgcLift a ≫ homQimProj S i := by
    rw [← cancel_mono (homQimIn S i), Category.assoc, hp, Scheme.Hom.resLE_comp_ι,
      Category.assoc, ← hom_qim_specialize, ← Category.assoc, hom_qgc_lift]
  rw [hom_qim_eval_resLE, homQgcValue, hom_qgc_eval_map, h]

end Generic
end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
section Pull
variable {X Y : Scheme.{u}} {O : I₄ → Y.Opens} {P : I₄ → X.Opens}
    (f : X ⟶ Y) (T : HomQgcLaw O) (R : HomQgcLaw P) {i j : I₄}
    {U U' : Y.Opens} {V V' : X.Opens}

/-- Extend the coefficients of a local section along the actual map of schemes. -/
def homQihPull (e : V ≤ f ⁻¹ᵁ U) (a : U ≤ O i) (b : V ≤ P i) :
    HomQgcSec T U →ₛₗ[(f.appLE U V e).hom] HomQgcSec R V where
  toFun s := (homQgcLocal R b).symm (f.appLE U V e (homQgcLocal T a s))
  map_add' s t := by rw [map_add, map_add, map_add]
  map_smul' r s := by
    rw [map_smul, smul_eq_mul, map_mul]
    exact (map_smul (homQgcLocal R b).symm _ _)

theorem hom_qih_pull (e : V ≤ f ⁻¹ᵁ U) (a : U ≤ O i) (b : V ≤ P i) (s : HomQgcSec T U) :
    homQgcLocal R b (homQihPull f T R e a b s) = f.appLE U V e (homQgcLocal T a s) :=
  LinearEquiv.apply_symm_apply _ _

theorem hom_qih_pull_generator (e : P i ≤ f ⁻¹ᵁ O i) :
    homQihPull f T R e le_rfl le_rfl (homQihGenerator T i) = homQihGenerator R i := by
  apply (homQgcLocal R (le_refl (P i))).injective
  rw [hom_qih_pull, homQihGenerator, homQihGenerator, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, map_one]

theorem hom_qih_pull_change (e : V ≤ f ⁻¹ᵁ U) (a : U ≤ O i) (b : V ≤ P i)
    (c : U ≤ O j) (d : V ≤ P j) (h : f.appLE U V e (T.t U i j a c) = R.t V i j b d) :
    homQihPull f T R e a b = homQihPull f T R e c d := by
  apply LinearMap.ext
  intro s
  apply (homQgcLocal R d).injective
  rw [hom_qih_pull f T R e c d, hom_qgc_change R b d, hom_qih_pull, hom_qgc_change T a c,
    map_mul, h]

theorem hom_qih_pull_res (e : V ≤ f ⁻¹ᵁ U) (a : U ≤ O i) (b : V ≤ P i)
    (h : U' ≤ U) (g : V' ≤ V) (e' : V' ≤ f ⁻¹ᵁ U') (s : HomQgcSec T U) :
    homQgcRestrict R g (homQihPull f T R e a b s) =
      homQihPull f T R e' (h.trans a) (g.trans b) (homQgcRestrict T h s) := by
  apply (homQgcLocal R (g.trans b)).injective
  rw [hom_qgc_local_res, hom_qih_pull, hom_qih_pull, hom_qgc_local_res]
  exact CategoryTheory.congr_fun ((f.appLE_map e (homOfLE g).op).trans
    (f.map_appLE e' (homOfLE h).op).symm) _

theorem hom_qih_pull_iso (e : V ≤ f ⁻¹ᵁ U) (a : U ≤ O i) (b : V ≤ P i)
    (s : HomQgcSec (homQgcTwist T) U) :
    homQihPull f T R e a b ((homQgcIso T).hom.val.app (op U) s) =
      (homQgcIso R).hom.val.app (op V)
        (homQihPull f (homQgcTwist T) (homQgcTwist R) e a b s) := by
  apply (homQgcLocal R b).injective
  rw [hom_qih_pull, hom_qgc_iso_local, hom_qgc_iso_local, hom_qih_pull, map_mul]
  exact congrArg (· * _) (hom_qgc_sign (f.appLE U V e).hom i)

end Pull
end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] homQimAlg homQimRing homQimAlgSub homQimMul homQimAdd homQimMonoid
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section

/-! ## Integral points and lattices at every finite place -/

section Lattice
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (S : Subring k) (D : Subring K) (α : K →*₀ ℝ)
    {i j : I₄} {p q p' q' : Fin 2 → K}

/-- All elements of the same integral chart ring take integral values. -/
def HomQihIntegral (hi : HomQpgOn i p q) : Prop :=
  ∀ t, homQsmEval k hi (homQimBase S i t) ∈ D

variable (hc : ∀ s : S, algebraMap k K s.val ∈ D)
    (hd : ∀ a, a ∈ D ↔ α a ≤ 1) (h0 : ∀ a, 0 ≤ α a)

include hc hd h0 in
theorem hom_qih_integral (hi : HomQpgOn i p q) :
    HomQihIntegral k S D hi ↔ α (p i.1) = homOhcMax α p ∧ α (q i.2) = homOhcMax α q := by
  rw [← hom_qip_max_iff k h0 hi, ← hd, ← hd]
  constructor
  · intro h
    exact ⟨h (homQimU S i), h (homQimV S i)⟩
  · rintro ⟨hu,hv⟩
    exact hom_qim_integral S hi D hc hu hv

/-- Extending an evaluation to the valuation ring is exactly the
pointwise condition used here. Apply to the chart map and homQsmEval. -/
theorem hom_qih_lift {A B : Type u} [CommRing A] [CommRing B] [Algebra k B]
    (f : A →+* B) (r : B →ₐ[k] K) :
    (∀ t, r (f t) ∈ D) ↔ ∃ g : A →+* D, ∀ t, (g t : K) = r (f t) := by
  constructor
  · intro h
    exact ⟨(r.toRingHom.comp f).codRestrict D h, fun _ => rfl⟩
  · rintro ⟨g,hg⟩ t
    rw [← hg]
    exact (g t).property

variable (x : HomQipOver k K)

/-- Unit ball in the fiber of the glued line. -/
def homQihBall : Set (HomQihAnti k x.val) := {z | homQihMetric k x α z ≤ 1}

/-- The rank-one lattice generated by the dual wedge in the chosen chart. -/
def homQihSpan (hi : HomQpgOn i p q) (hx : x.val = homQsmPoint k hi) :
    Set (HomQihAnti k x.val) :=
  Set.range (fun a : D => (a : K) • (homQihFrame k hi hx).symm 1)

include hc hd h0 in
theorem hom_qih_lattice (hi : HomQpgOn i p q) (hx : x.val = homQsmPoint k hi)
    (h : HomQihIntegral k S D hi) :
    homQihSpan k D x hi hx = homQihBall k α x := by
  obtain ⟨hp,hq⟩ := (hom_qih_integral k S D α hc hd h0 hi).mp h
  ext z
  change (∃ a : D, (a : K) • (homQihFrame k hi hx).symm 1 = z) ↔ homQihMetric k x α z ≤ 1
  rw [hom_qih_max_norm k x h0 hi hx hp hq, ← hd]
  constructor
  · rintro ⟨a,rfl⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    exact a.property
  · intro hz
    refine ⟨⟨homQihFrame k hi hx z,hz⟩,(homQihFrame k hi hx).injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- Quantify over every point and every integral presentation, including ties. -/
def HomQihUniform : Prop :=
  ∀ x : HomQipOver k K,
    (∃ (i : I₄) (p q : Fin 2 → K) (hi : HomQpgOn i p q),
      x.val = homQsmPoint k hi ∧ HomQihIntegral k S D hi) ∧
    ∀ (i : I₄) (p q : Fin 2 → K) (hi : HomQpgOn i p q) (hx : x.val = homQsmPoint k hi),
      HomQihIntegral k S D hi → homQihSpan k D x hi hx = homQihBall k α x

include hc hd h0 in
theorem hom_qih_uniform : HomQihUniform k S D α := by
  intro x
  obtain ⟨j,r,s,hj,hx,hp,hq⟩ := hom_qih_max_chart k x h0
  exact ⟨⟨j,r,s,hj,hx,(hom_qih_integral k S D α hc hd h0 hj).mpr ⟨hp,hq⟩⟩,
    fun _ _ _ hi hy => hom_qih_lattice k S D α hc hd h0 x hi hy⟩

/-- For this model the exceptional set of finite places is empty. -/
theorem hom_qih_every_place [NumberField k] (v : HeightOneSpectrum (𝓞 k)) :
    letI := (homOhcEmb k (.inr v)).toAlgebra
    HomQihUniform k (homQipS k) (v.adicCompletionIntegers k).toSubring (homOhcAbs k (.inr v)) := by
  letI := (homOhcEmb k (.inr v)).toAlgebra
  exact hom_qih_uniform k (homQipS k) (v.adicCompletionIntegers k).toSubring
    (homOhcAbs k (.inr v)) (hom_qip_emb k v) (hom_qip_mem_iff k v)
    ((homOhcNumberField k).nonneg (.inr v))

end Lattice
end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] homQimAlg homQimRing homQimAlgSub homQimMul homQimAdd homQimMonoid
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (S : Subring k) (D : Subring K) {i j : I₄} {p q : Fin 2 → K}
    {x : Spec (.of K) ⟶ homQpsX k}

theorem hom_qih_model_point (hi : HomQpgOn i p q) :
    HomQihIntegral k S D hi ↔
      ∃ g : homQimChart S i →+* D, ∀ t, (g t : K) = homQsmEval k hi (homQimBase S i t) :=
  hom_qih_lift k D (homQimBase S i) (homQsmEval k hi)

/-- Restriction to the fiber of the generator on the generic chart.
Multiples by integral chart functions specialize through the integral point. -/
theorem hom_qih_generator_value (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi)
    (r : homQpgChart k i) :
    let a := hom_qih_on k hi hx
    homQihSection (homQgcJacob k) x a a
      (homQgcValue le_rfl r • homQihGenerator (homQgcJacob k) i) =
      homQsmEval k hi r • (homQihFrame k hi hx).symm 1 := by
  intro a
  apply (homQihCoord (homQgcJacob k) x a).injective
  rw [hom_qih_section_local _ _ a a _ le_rfl, map_smul, homQihGenerator,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, hom_qih_value k hi hx,
    map_smul, homQihFrame, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

theorem hom_qih_model_section (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi)
    (h : HomQihIntegral k S D hi) :
    ∃ g : homQimChart S i →+* D, ∀ t,
      let a := hom_qih_on k hi hx
      homQihSection (homQgcJacob k) x a a
        (homQgcValue le_rfl (homQimBase S i t) • homQihGenerator (homQgcJacob k) i) =
        (g t : K) • (homQihFrame k hi hx).symm 1 := by
  obtain ⟨g,hg⟩ := (hom_qih_model_point k S D hi).mp h
  refine ⟨g,fun t => ?_⟩
  rw [hg]
  exact hom_qih_generator_value k hi hx _

end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] homQimAlg homQimRing homQimAlgSub homQimMul homQimAdd homQimMonoid
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
variable {k : Type u} [Field k] (S : Subring k) [IsFractionRing S k]
    {U : (homQimX S).Opens} {V : (homQpsX k).Opens} {i j : I₄}

/-- The transitions on every pair of chart subopens agree after pullback. -/
theorem hom_qih_base_div (e : V ≤ homQimSpecialize S ⁻¹ᵁ U)
    (a : U ≤ homQimOpen S i) (b : V ≤ homQgcOpen k i)
    (c : U ≤ homQimOpen S j) (d : V ≤ homQgcOpen k j) (n : ℕ) :
    (homQimSpecialize S).appLE U V e ((homQimDiv S n).t U i j a c) =
      (homQgcDiv k n).t V i j b d := by
  change (homQimSpecialize S).appLE U V e (homQgcEval (homQimLift c) (homQimDen S j i) ^ n) =
    homQgcValue d (homQscDen k j i) ^ n
  rw [map_pow, hom_qim_generic_value S e d _ (hom_qim_lift c), hom_qim_base_den]

theorem hom_qih_twist_map {A B : Type u} [CommRing A] [CommRing B] (r : A →+* B)
    (i j : I₄) (z : A) (w : B) (h : r z = w) :
    r ((homQcsEps A j).val * (homQcsEps A i).val * z) =
      (homQcsEps B j).val * (homQcsEps B i).val * w := by
  rw [map_mul, map_mul, hom_qgc_sign, hom_qgc_sign, h]

theorem hom_qih_base_jac (e : V ≤ homQimSpecialize S ⁻¹ᵁ U)
    (a : U ≤ homQimOpen S i) (b : V ≤ homQgcOpen k i)
    (c : U ≤ homQimOpen S j) (d : V ≤ homQgcOpen k j) :
    (homQimSpecialize S).appLE U V e ((homQimJacob S).t U i j a c) =
      (homQgcJacob k).t V i j b d :=
  hom_qih_twist_map ((homQimSpecialize S).appLE U V e).hom i j _ _ (hom_qih_base_div S e a b c d 2)

theorem hom_qih_base_change_chart (e : V ≤ homQimSpecialize S ⁻¹ᵁ U)
    (a : U ≤ homQimOpen S i) (b : V ≤ homQgcOpen k i)
    (c : U ≤ homQimOpen S j) (d : V ≤ homQgcOpen k j) :
    homQihPull (homQimSpecialize S) (homQimJacob S) (homQgcJacob k) e a b =
      homQihPull (homQimSpecialize S) (homQimJacob S) (homQgcJacob k) e c d :=
  hom_qih_pull_change _ _ _ _ _ _ _ _ (hom_qih_base_jac S e a b c d)

theorem hom_qih_base_generator (i : I₄) :
    homQihPull (homQimSpecialize S) (homQimJacob S) (homQgcJacob k)
      (hom_qim_preimage S i).ge le_rfl le_rfl (homQihGenerator (homQimJacob S) i) =
      homQihGenerator (homQgcJacob k) i :=
  hom_qih_pull_generator _ _ _ _

/-- At every integral point the lattice is generated by the image of
the integral model's frame, including when the point lies on the diagonal. -/
theorem hom_qih_base_lattice {K : Type u} [Field K] [Algebra k K]
    (D : Subring K) (α : K →*₀ ℝ)
    (hc : ∀ s : S, algebraMap k K s.val ∈ D)
    (hd : ∀ a, a ∈ D ↔ α a ≤ 1) (h0 : ∀ a, 0 ≤ α a) (x : HomQipOver k K)
    {p q : Fin 2 → K} (hi : HomQpgOn i p q) (hx : x.val = homQsmPoint k hi)
    (h : HomQihIntegral k S D hi) :
    let a := hom_qih_on k hi hx
    let t := homQihPull (homQimSpecialize S) (homQimJacob S) (homQgcJacob k)
      (hom_qim_preimage S i).ge le_rfl le_rfl (homQihGenerator (homQimJacob S) i)
    Set.range (fun d : D => (d : K) • homQihSection (homQgcJacob k) x.val a a t) =
      homQihBall k α x := by
  intro a t
  have ht : homQihSection (homQgcJacob k) x.val a a t = (homQihFrame k hi hx).symm 1 := by
    apply (homQihCoord (homQgcJacob k) x.val a).injective
    dsimp only [t]
    rw [hom_qih_base_generator, hom_qih_section_local _ _ a a _ le_rfl,
      homQihGenerator, LinearEquiv.apply_symm_apply, map_one,
      homQihFrame, LinearEquiv.apply_symm_apply]
  simp only [ht]
  exact hom_qih_lattice k S D α hc hd h0 x hi hx h

end
end Manin

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2

/-! ## Recognition by frames on arbitrary subopens -/

section Recognition
variable {X : Scheme.{u}} {U : I₄ → X.Opens} {M : X.Modules} {V W T : X.Opens}
/-- A frame over a chart is an equivalence on *all* its subopens, natural
for restriction. This condition is imposed directly on a sheaf on X. -/
structure HomQidFrame (U : I₄ → X.Opens) (M : X.Modules) where
  coord : ∀ i (W : X.Opens), W ≤ U i → M.val.obj (op W) ≃ₗ[Γ(X,W)] Γ(X,W)
  natural : ∀ i (W V : X.Opens) hi (h : V ≤ W) s, homQgcRes h (coord i W hi s) =
    coord i V (h.trans hi) (M.val.map (homOfLE h).op s)

/-- Restrict a section along an inclusion of opens. -/
def homQidMap (M : X.Modules) (h : V ≤ W) (s : M.val.obj (op W)) : M.val.obj (op V) :=
  M.val.map (homOfLE h).op s

theorem hom_qid_comp (M : X.Modules) (h : V ≤ W) (e : T ≤ V) (s : M.val.obj (op W)) :
    homQidMap M e (homQidMap M h s) = homQidMap M (e.trans h) s := by
  change (M.val.presheaf.map (homOfLE h).op ≫ M.val.presheaf.map (homOfLE e).op).hom s = _
  rw [← M.val.presheaf.map_comp]
  rfl

theorem hom_qid_nat (a : HomQidFrame U M) (i : I₄) (hi : W ≤ U i) (h : V ≤ W)
    (s : M.val.obj (op W)) :
    a.coord i V (h.trans hi) (homQidMap M h s) = homQgcRes h (a.coord i W hi s) :=
  (a.natural i W V hi h s).symm

def homQidAb (M : X.Modules) : TopCat.Sheaf AddCommGrp.{u} X :=
  ⟨M.val.presheaf, M.isSheaf⟩

variable (a : HomQidFrame U M)

def HomQidMatches (c : HomQgcLaw U) (a : HomQidFrame U M) : Prop :=
  ∀ i j (W : X.Opens) hi hj s, a.coord j W hj s = c.t W i j hi hj * a.coord i W hi s

variable {c : HomQgcLaw U} (ha : HomQidMatches c a)
include ha in
theorem hom_qid_section (W : X.Opens) (s : M.val.obj (op W)) :
    (fun i => a.coord i (W ⊓ U i) inf_le_right (homQidMap M inf_le_left s)) ∈ homQgcMatch c W := by
  intro V h i j hi hj
  rw [← hom_qid_nat, ← hom_qid_nat, hom_qid_comp, hom_qid_comp]
  exact ha i j V hi hj _

def homQidEncode (ha : HomQidMatches c a) (W : X.Opens) :
    M.val.obj (op W) →ₗ[Γ(X,W)] HomQgcSec c W where
  toFun s := ⟨_,hom_qid_section a ha W s⟩
  map_add' s t := by
    refine Subtype.ext (funext fun i => ?_)
    simp only [homQidMap, map_add, Pi.add_apply]
    rfl
  map_smul' r s := by
    refine Subtype.ext (funext fun i => ?_)
    let h : W ⊓ U i ≤ W := inf_le_left
    change a.coord i _ inf_le_right (homQidMap M h (r • s)) =
      homQgcRes h r * a.coord i _ inf_le_right (homQidMap M h s)
    have he : homQidMap M h (r • s) = homQgcRes h r • homQidMap M h s :=
      M.val.map_smul (homOfLE h).op r s
    rw [he, map_smul, smul_eq_mul]

include ha in
theorem hom_qid_encode_res (h : V ≤ W) (s : M.val.obj (op W)) :
    homQidEncode a ha V (homQidMap M h s) =
      homQgcRestrict c h (homQidEncode a ha W s) := by
  refine Subtype.ext (funext fun i => ?_)
  change a.coord i _ inf_le_right (homQidMap M inf_le_left (homQidMap M h s)) =
    homQgcRes (inf_le_inf_right (U i) h) (a.coord i _ inf_le_right (homQidMap M inf_le_left s))
  rw [← hom_qid_nat, hom_qid_comp, hom_qid_comp]

include ha in
theorem hom_qid_bijective (hu : iSup U = ⊤) (W : X.Opens) :
    Function.Bijective (homQidEncode a ha W) := by
  have hc : W ≤ ⨆ i, W ⊓ U i := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu]; trivial)
    exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩
  constructor
  · intro s t h
    refine (homQidAb M).eq_of_locally_eq' _ _ (fun i => homOfLE inf_le_left) hc s t ?_
    intro i
    exact (a.coord i _ inf_le_right).injective
      (congrArg (fun v : HomQgcSec c W => v.1 i) h)
  · intro t
    let y (i : I₄) := (a.coord i (W ⊓ U i) inf_le_right).symm (t.1 i)
    have he (i : I₄) : a.coord i _ inf_le_right (y i) = t.1 i :=
      LinearEquiv.apply_symm_apply _ _
    have hs : TopCat.Presheaf.IsCompatible (homQidAb M).val (fun i => W ⊓ U i) y := by
      intro i j
      let V := (W ⊓ U i) ⊓ (W ⊓ U j)
      let hi : V ≤ U i := inf_le_left.trans inf_le_right
      let hj : V ≤ U j := inf_le_right.trans inf_le_right
      change homQidMap M (show V ≤ _ from inf_le_left) (y i) = homQidMap M inf_le_right (y j)
      apply (a.coord j V hj).injective
      rw [ha i j V hi hj (homQidMap M _ (y i)), hom_qid_nat, hom_qid_nat, he, he]
      exact (t.2 V (inf_le_left.trans inf_le_left) i j hi hj).symm
    obtain ⟨s,h,_⟩ := (homQidAb M).existsUnique_gluing' _ _ (fun _ => homOfLE inf_le_left) hc y hs
    refine ⟨s,Subtype.ext (funext fun i => ?_)⟩
    exact (congrArg (a.coord i _ inf_le_right) (h i)).trans (he i)

def homQidIso (ha : HomQidMatches c a) (hu : iSup U = ⊤) : M ≅ homQgcSheaf c := by
  let e : M.val ≅ homQgcPre c := PresheafOfModules.isoMk
    (fun W => (LinearEquiv.ofBijective (homQidEncode a ha W.unop)
      (hom_qid_bijective a ha hu W.unop)).toModuleIso) (by
    intro W V h
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ ?_
    intro s
    exact hom_qid_encode_res a ha h.unop.le s)
  exact ⟨⟨e.hom⟩, ⟨e.inv⟩, SheafOfModules.hom_ext e.hom_inv_id,
    SheafOfModules.hom_ext e.inv_hom_id⟩

theorem hom_qid_id (M : X.Modules) (s : M.val.obj (op W)) :
    homQidMap M le_rfl s = s := by
  change (M.val.presheaf.map (𝟙 (op W))).hom s = s
  rw [M.val.presheaf.map_id]
  rfl

include ha in
theorem hom_qid_local (hu : iSup U = ⊤) (i : I₄) (hi : W ≤ U i) (s : M.val.obj (op W)) :
    homQgcLocal c hi ((homQidIso a ha hu).hom.val.app (op W) s) = a.coord i W hi s := by
  change homQgcRes (le_inf le_rfl hi)
    (a.coord i (W ⊓ U i) inf_le_right (homQidMap M inf_le_left s)) = _
  rw [← hom_qid_nat, hom_qid_comp, hom_qid_id]

end Recognition
end
end Manin

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
universe u
local notation "I₄" => Fin 2 × Fin 2

/-! ## Transport from a sheaf of modules to its presentation by coordinates -/

section Universal
variable {X : Scheme.{u}} {O : I₄ → X.Opens} {K : Type u} [Field K] {i : I₄}
    (T : HomQgcLaw O) {M : X.Modules} (e : M ≅ homQgcSheaf T) (x : Spec (.of K) ⟶ X)

def homQiuApply (W : X.Opens) (s : M.val.obj (op W)) : HomQgcSec T W :=
  e.hom.val.app (op W) s

theorem hom_qiu_inverse (W : X.Opens) (s : HomQgcSec T W) :
    homQiuApply T e W (e.inv.val.app (op W) s) = s :=
  CategoryTheory.congr_fun
    (congrArg (fun p : homQgcSheaf T ⟶ homQgcSheaf T => p.val.app (op W)) e.inv_hom_id) s

theorem hom_qiu_apply_inv (W : X.Opens) (s : M.val.obj (op W)) :
    e.inv.val.app (op W) (homQiuApply T e W s) = s :=
  CategoryTheory.congr_fun (congrArg (fun p : M ⟶ M => p.val.app (op W)) e.hom_inv_id) s

/-- Maps on all neighborhoods of the point from the given module sheaf.
The ring of sections acts on the target via the point. -/
structure HomQiuGerms (M : X.Modules) (x : Spec (.of K) ⟶ X)
    (N : Type*) [AddCommMonoid N] [Module K N] where
  app (W : X.Opens) : HomQihOn x W → M.val.obj (op W) → N
  add (W : X.Opens) (a : HomQihOn x W) (s t : M.val.obj (op W)) :
    app W a (s + t) = app W a s + app W a t
  smul (W : X.Opens) (a : HomQihOn x W) (r : Γ(X,W)) (s : M.val.obj (op W)) :
    app W a ((show X.ringCatSheaf.val.obj (op W) from r) • s) = homQihEval x a r • app W a s
  res (W V : X.Opens) (h : V ≤ W) (a : HomQihOn x V) (s : M.val.obj (op W)) :
    app V a (M.val.map (homOfLE h).op s) = app W (hom_qih_up x a h) s

def homQiuGerms (a : HomQihOn x (O i)) : HomQiuGerms M x (HomQihFiber T x) where
  app W b s := homQihSection T x a b (homQiuApply T e W s)
  add W b s t := by
    have h : homQiuApply T e W (s + t) = homQiuApply T e W s + homQiuApply T e W t :=
      map_add (e.hom.val.app (op W)).hom s t
    rw [h]
    exact (homQihGerms T x a).add W b (homQiuApply T e W s) (homQiuApply T e W t)
  smul W b r s := by
    have h : homQiuApply T e W ((show X.ringCatSheaf.val.obj (op W) from r) • s) =
        r • homQiuApply T e W s :=
      map_smul (e.hom.val.app (op W)).hom (show X.ringCatSheaf.val.obj (op W) from r) s
    rw [h]
    exact (homQihGerms T x a).smul W b r (homQiuApply T e W s)
  res W V h b s := by
    have hs : homQiuApply T e V (M.val.map (homOfLE h).op s) =
        homQgcRestrict T h (homQiuApply T e W s) :=
      PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op s
    rw [hs, hom_qih_section_res]

variable {N : Type*} [AddCommMonoid N] [Module K N]

def homQiuPull (f : HomQiuGerms M x N) : HomQihGerms T x N where
  app W b s := f.app W b (e.inv.val.app (op W) s)
  add W b s t := by
    have h : e.inv.val.app (op W) (s + t) = e.inv.val.app (op W) s + e.inv.val.app (op W) t :=
      map_add (e.inv.val.app (op W)).hom s t
    rw [h, f.add]
  smul W b r s := by
    have h : e.inv.val.app (op W) (r • s) =
        (show X.ringCatSheaf.val.obj (op W) from r) • e.inv.val.app (op W) s :=
      map_smul (e.inv.val.app (op W)).hom (show X.ringCatSheaf.val.obj (op W) from r)
        (show (homQgcSheaf T).val.obj (op W) from s)
    rw [h, f.smul]
  res W V h b s := by
    have hs : e.inv.val.app (op V) (homQgcRestrict T h s) =
        M.val.map (homOfLE h).op (e.inv.val.app (op W) s) :=
      PresheafOfModules.naturality_apply e.inv.val (homOfLE h).op s
    rw [hs, f.res]

/-- The same fiber corepresents compatible evaluation-linear maps on
neighborhoods in the original module sheaf. -/
theorem hom_qiu_universal (a : HomQihOn x (O i)) (f : HomQiuGerms M x N) :
    ∃! g : HomQihFiber T x →ₗ[K] N, ∀ (W : X.Opens) (b : HomQihOn x W) (s : M.val.obj (op W)),
      g (homQihSection T x a b (homQiuApply T e W s)) = f.app W b s := by
  obtain ⟨g,hg,hu⟩ := hom_qih_universal T x a (homQiuPull T e x f)
  refine ⟨g, ?_, ?_⟩
  · intro W b s
    exact (hg W b (homQiuApply T e W s)).trans (congrArg (f.app W b) (hom_qiu_apply_inv T e W s))
  · intro l hl
    apply hu
    intro W b s
    have h := hl W b (e.inv.val.app (op W) s)
    rw [hom_qiu_inverse] at h
    exact h

end Universal
end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section

/-! ## Conditional comparison with independently defined module sheaves

Only restriction-compatible local coordinates and their transition laws
are inputs. Descent constructs the global comparison. By `hom_qiu_universal`
the fiber used in the metric represents evaluation for the original sheaf.
-/

section Comparison
variable (k : Type u) [Field k] {M N : (homQpsX k).Modules}
    (a : HomQidFrame (homQgcOpen k) M) (ha : HomQidMatches (homQgcJacob k) a)
    (b : HomQidFrame (homQgcOpen k) N) (hb : HomQidMatches (homQgcDiv k 2) b)

def homQidSigned : M ≅ N :=
  homQidIso a ha (hom_qgc_cover k) ≪≫ homQgcGlobal k ≪≫ (homQidIso b hb (hom_qgc_cover k)).symm

def homQidSigma : M.val.obj (op ⊤) :=
  (homQidIso a ha (hom_qgc_cover k)).inv.val.app (op ⊤) (homQihSigma k)

theorem hom_qid_sigma :
    homQiuApply (homQgcJacob k) (homQidIso a ha (hom_qgc_cover k)) ⊤
      (homQidSigma k a ha) = homQihSigma k :=
  hom_qiu_inverse _ _ _ _

theorem hom_qid_signed :
    (homQidSigned k a ha b hb).hom.val.app (op ⊤) (homQidSigma k a ha) =
      (homQidIso b hb (hom_qgc_cover k)).inv.val.app (op ⊤) (homQihDiagonal k) := by
  change (homQidIso b hb (hom_qgc_cover k)).inv.val.app (op ⊤)
    ((homQgcGlobal k).hom.val.app (op ⊤)
      (homQiuApply (homQgcJacob k) (homQidIso a ha (hom_qgc_cover k)) ⊤
        (homQidSigma k a ha))) = _
  rw [hom_qid_sigma, hom_qih_sigma_global]

variable {K : Type u} [Field K] [Algebra k K] {i : I₄} {p q : Fin 2 → K}
    {x : Spec (.of K) ⟶ homQpsX k}

def homQidAt (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) : HomQihAnti k x :=
  homQihSection (W := ⊤) (homQgcJacob k) x (hom_qih_on k hi hx) (fun _ _ => trivial)
    (homQiuApply (homQgcJacob k) (homQidIso a ha (hom_qgc_cover k)) ⊤ (homQidSigma k a ha))

theorem hom_qid_at (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) :
    homQidAt k a ha hi hx = homQihAt k hi hx := by
  rw [homQidAt, hom_qid_sigma]
  rfl

variable {I : Type*} {L : I → Type u} [∀ v, Field (L v)] (Pl : HomOhcPlaces k L)

def homQidPlace (c : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) : ℝ :=
  letI := (Pl.emb v).toAlgebra
  let h := (hom_qsm_rows (Pl.nonneg v) (y.1 v)).choose_spec.1
  homQihNorm k (Pl.abs v) h rfl (Pl.emb v c • homQidAt k a ha h rfl)

theorem hom_qid_place (c : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) :
    homQidPlace k a ha Pl c y v = homQihPlace Pl c y v := by
  simp only [homQidPlace, hom_qid_at, homQihPlace]

theorem hom_qid_number_field [NumberField k] (c : kˣ)
    (y : HomOhcAdelicQuadric (homOhcNumberField k)) :
    (-(∑ᶠ v, Real.log (homQidPlace k a ha (homOhcNumberField k) c y v))) =
      -(∑ᶠ v, Real.log (homQidPlace k a ha (homOhcNumberField k) 1 y v)) ∧
    (-(∑ᶠ v, Real.log (homQidPlace k a ha (homOhcNumberField k) c y v))) =
      2 * homOhcQuadricBoundary (homOhcNumberField k) y () ∧
    HasProd (fun v => (homQidPlace k a ha (homOhcNumberField k) c y v)⁻¹)
      (Real.exp (2 * homOhcQuadricBoundary (homOhcNumberField k) y ())) := by
  simp only [hom_qid_place]
  exact hom_qih_number_field k c y

end Comparison
end
end Manin
