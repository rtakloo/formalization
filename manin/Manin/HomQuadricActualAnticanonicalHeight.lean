import Manin.HomQuadricIntrinsicCanonical
import Manin.HomQuadricDiagonalIdeal

/-!
# The split quadric with the max metric on its anticanonical line

The two arguments to the frame recognition theorem are the affine Kähler
dual and the dual of the square of the actual diagonal ideal. We evaluate
their signed comparison on sections, test algebras and fibers and transport
the integral model. The height calculation uses continuous normalized place
values, including the squared modulus at a complex place.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Matrix
open scoped TensorProduct KaehlerDifferential RightActions
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2


section Comparison
variable (k : Type u) [Field k] {U V : (homQpsX k).Opens} {i : I₄}

/-- The signed isomorphism from the dual relative determinant to O(2Δ). -/
def homQahIso : homQicAnti k ≅ homQdiDual k 2 :=
  homQidSigned k (homQicAntiFrame k) (hom_qic_anti_matches k)
    (homQdiFrame k 2) (hom_qdi_matches k 2)

/-- The distinguished section of the dual determinant. -/
def homQahSigma : (homQicAnti k).val.obj (op ⊤) :=
  homQidSigma k (homQicAntiFrame k) (hom_qic_anti_matches k)

theorem hom_qah_section :
    (homQahIso k).hom.val.app (op ⊤) (homQahSigma k) = homQdiSection k 2 := by
  refine (hom_qid_signed k _ (hom_qic_anti_matches k) _ (hom_qdi_matches k 2)).trans ?_
  rw [← hom_qdi_section]
  exact hom_qiu_apply_inv _ (homQdiIso k 2) _ _

theorem hom_qah_res (h : V ≤ U) (s : (homQicAnti k).val.obj (op U)) :
    (homQahIso k).hom.val.app (op V) (homQidMap (homQicAnti k) h s) =
      homQidMap (homQdiDual k 2) h ((homQahIso k).hom.val.app (op U) s) :=
  PresheafOfModules.naturality_apply (homQahIso k).hom.val (homOfLE h).op s

theorem hom_qah_square (s : (homQicAnti k).val.obj (op U)) :
    homQiuApply (homQgcDiv k 2) (homQdiIso k 2) U ((homQahIso k).hom.val.app (op U) s) =
    (homQgcGlobal k).hom.val.app (op U)
      (homQiuApply (homQgcJacob k) (homQicAntiIso k) U s) :=
  hom_qiu_inverse _ (homQdiIso k 2) U _

theorem hom_qah_local (a : U ≤ homQgcOpen k i) (s : (homQicAnti k).val.obj (op U)) :
    (homQdiFrame k 2).coord i U a ((homQahIso k).hom.val.app (op U) s) =
      (homQcsEps Γ(homQpsX k,U) i).val * (homQicAntiFrame k).coord i U a s := by
  have e := congrArg (homQgcLocal (homQgcDiv k 2) a) (hom_qah_square k s)
  rw [hom_qgc_global_app k i a, hom_qgc_sign] at e
  exact (hom_qid_local _ (hom_qdi_matches k 2) (hom_qgc_cover k) i a _).symm.trans
    (e.trans (congrArg (_ * ·) (hom_qid_local _ (hom_qic_anti_matches k) (hom_qgc_cover k) i a s)))

theorem hom_qah_sigma (a : U ≤ homQgcOpen k i) :
    (homQicAntiFrame k).coord i U a (homQidMap (homQicAnti k) le_top (homQahSigma k)) =
      (homQcsEps Γ(homQpsX k,U) i).val * homQdiGen 2 a := by
  have h := hom_qah_local k a (homQidMap (homQicAnti k) le_top (homQahSigma k))
  rw [hom_qah_res, hom_qah_section, hom_qdi_section_coord] at h
  rw [h, ← mul_assoc, hom_qcs_eps, one_mul]

end Comparison

section Fibers
variable (k : Type u) [Field k] {K L : Type u} [Field K] [Field L]
    {x y : Spec (.of K) ⟶ homQpsX k} {i j : I₄} {p q : Fin 2 → K}

/-- Specialization of the global section by evaluation on germs of #86. -/
def homQahAt (a : HomQihOn x (homQgcOpen k i)) : HomQihAnti k x :=
  (homQiuGerms (homQgcJacob k) (homQicAntiIso k) x a).app ⊤
    (fun _ _ => trivial) (homQahSigma k)

theorem hom_qah_fiber (a : HomQihOn x (homQgcOpen k i))
    {W : (homQpsX k).Opens} (b : HomQihOn x W) (s : (homQicAnti k).val.obj (op W)) :
    homQihGlobal (homQgcDiv k 2) x a
      ((homQiuGerms (homQgcJacob k) (homQicAntiIso k) x a).app W b s) =
    (homQiuGerms (homQgcDiv k 2) (homQdiIso k 2) x a).app W b
      ((homQahIso k).hom.val.app (op W) s) := by
  simp only [homQiuGerms, hom_qah_square]
  exact hom_qih_global_section _ _ _ _ _

theorem hom_qah_at (a : HomQihOn x (homQgcOpen k i)) :
    homQihGlobal (homQgcDiv k 2) x a (homQahAt k a) = homQdiAt k 2 a := by
  unfold homQahAt
  rw [hom_qah_fiber, hom_qah_section]
  rfl

theorem hom_qah_extend (r : K →+* L) (a : HomQihOn x (homQgcOpen k i)) (c : L) :
    letI := r.toAlgebra
    homQihBaseChange (homQgcJacob k) x r a (c ⊗ₜ[K] homQahAt k a) =
      c • homQahAt k (hom_qih_extension_on x r a) :=
  hom_qic_baseChange (W := ⊤) k x r a c (fun _ _ => trivial) (homQahSigma k)

/-- The square for the isomorphism on arbitrary tensors in the two actual fibers. -/
theorem hom_qah_tensor {X : Scheme.{u}} {O : I₄ → X.Opens} (T : HomQgcLaw O)
    {x : Spec (.of K) ⟶ X} (r : K →+* L) (a : HomQihOn x (O i)) :
    letI := r.toAlgebra
    ∀ z : L ⊗[K] HomQihFiber (homQgcTwist T) x,
    homQihBaseChange T x r a
      (LinearEquiv.baseChange K L _ _ (homQihGlobal T x a) z) =
    homQihGlobal T _ (hom_qih_extension_on x r a)
      (homQihBaseChange (homQgcTwist T) x r a z) := by
  letI := r.toAlgebra
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero]
  | add _ _ ha hb => simp only [LinearEquiv.map_add, ha, hb]
  | tmul c z =>
    change homQihBaseChange _ _ _ _ (c ⊗ₜ[K] homQihGlobal T x a z) = _
    rw [hom_qih_baseChange, hom_qih_baseChange, hom_qih_extension_global, LinearEquiv.map_smul]

variable [Algebra k K]

theorem hom_qah_rows (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) :
    homQahAt k (hom_qih_on k hi hx) = homQihAt k hi hx :=
  hom_qid_at k _ (hom_qic_anti_matches k) hi hx

theorem hom_qah_equivariant (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) (z : HomQihAnti k x) :
    homQihGlobal (homQgcDiv k 2) y (hom_qih_on k hj hy) (homQihAct k g hi hj hx hy z) =
    homQihCartierAct k g hi hj hx hy
      (homQihGlobal (homQgcDiv k 2) x (hom_qih_on k hi hx) z) := by
  apply (homQihCoord (homQgcDiv k 2) y (hom_qih_on k hj hy)).injective
  rw [hom_qih_equivariant, hom_qih_cartier_act]

theorem hom_qah_invariant (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) :
    homQihAct k g hi hj hx hy (homQahAt k (hom_qih_on k hi hx)) =
      homQahAt k (hom_qih_on k hj hy) := by
  apply (homQihGlobal (homQgcDiv k 2) y (hom_qih_on k hj hy)).injective
  rw [hom_qah_equivariant, hom_qah_at, hom_qah_at, hom_qdi_invariant]

end Fibers

section ScalarExtension
attribute [local instance] homQicAlg
variable (k K : Type u) [Field k] [Field K] [Algebra k K] (i : I₄)

/-- On every subordinate affine, the coordinate used in the comparison
is evaluation on the actual ordered Kähler wedge. -/
theorem hom_qah_wedge {U : (homQpsX k).Opens} (a : U ≤ homQgcOpen k i)
    (hu : IsAffineOpen U) (s : HomQicSec (homQicAntiTriv k) U) :
    (homQicAntiFrame k).coord i U a s =
      (show Module.Dual Γ(homQpsX k,U) (HomQcsDet k Γ(homQpsX k,U)) from
        s.val (homQicIndex a U hu le_rfl))
      (homQcsWedge k (homQgcValue a (homQscU k i)) (homQgcValue a (homQscV k i))) := by
  rw [← hom_qic_frame a hu]
  exact (hom_qgc_id _).symm.trans (hom_qic_at (homQicAntiTriv k) a s 0 U hu le_rfl)

/-- Transport sections on a product chart along the structure-ring map
induced by K ⊗ₖ Aᵢ(k) ≃ Aᵢ(K), using the canonical frames on both sides. -/
def homQahBase {M : (homQpsX k).Modules} {N : (homQpsX K).Modules}
    (a : HomQidFrame (homQgcOpen k) M) (b : HomQidFrame (homQgcOpen K) N)
    (s : M.val.obj (op (homQgcOpen k i))) : N.val.obj (op (homQgcOpen K i)) :=
  (b.coord i _ le_rfl).symm (homQdiScalar k K i (a.coord i _ le_rfl s))

theorem hom_qah_base_iso (s : (homQicAnti k).val.obj (op (homQgcOpen k i))) :
    homQahBase k K i (homQdiFrame k 2) (homQdiFrame K 2)
      ((homQahIso k).hom.val.app (op (homQgcOpen k i)) s) =
    (homQahIso K).hom.val.app (op (homQgcOpen K i))
      (homQahBase k K i (homQicAntiFrame k) (homQicAntiFrame K) s) := by
  apply ((homQdiFrame K 2).coord i _ le_rfl).injective
  rw [hom_qah_local, homQahBase, homQahBase, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, hom_qah_local, map_mul, hom_qgc_sign]

theorem hom_qah_base_value (r : homQpgChart k i) :
    homQdiScalar k K i (homQgcValue le_rfl r) = homQgcValue le_rfl (homQdiBase k K i r) := by
  apply (homQdiChart K i).injective
  change homQdiChart K i ((homQdiChart K i).symm (homQdiBase k K i
    (homQdiChart k i (homQgcValue le_rfl r)))) = _
  rw [RingEquiv.apply_symm_apply, hom_qdi_chart_value, hom_qdi_chart_value]

theorem hom_qah_base_sigma :
    homQahBase k K i (homQicAntiFrame k) (homQicAntiFrame K)
      (homQidMap (homQicAnti k) le_top (homQahSigma k)) =
    homQidMap (homQicAnti K) le_top (homQahSigma K) := by
  apply ((homQicAntiFrame K).coord i _ le_rfl).injective
  rw [homQahBase, LinearEquiv.apply_symm_apply, hom_qah_sigma, hom_qah_sigma, map_mul,
    hom_qgc_sign, homQdiGen, homQdiGen, map_pow, hom_qah_base_value, hom_qdi_base_eq]

end ScalarExtension

section Action
variable {A R : Type u} [CommRing A] [CommRing R] [Algebra R A]
    {k : Type u} [Field k] [Algebra k A] {i : I₄}

/-- Ordered two-form relative to the parameter ring, which can have nilpotents. -/
def homQahWedge (R : Type u) [CommRing R] [Algebra R A] (x y : A) :
    ↥(⋀[A]^2 (Ω[A⁄R])) :=
  exteriorPower.ιMulti A 2 ![KaehlerDifferential.D R A x, KaehlerDifferential.D R A y]

theorem hom_qah_row (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) A) (x : A) :
    (homQdiRow c x ᵥ* g.1) d = g.1 c d + g.1 (1-c) d * x := by
  fin_cases c <;> simp [vecMul, dotProduct, Fin.sum_univ_two, homQdiRow] <;> ring

theorem hom_qah_minor (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) A) :
    g.1 c d * g.1 (1-c) (1-d) - g.1 c (1-d) * g.1 (1-c) d =
      (homQcsSign A c : A) * (homQcsSign A d : A) := by
  have h := g.2
  rw [det_fin_two] at h
  fin_cases c <;> fin_cases d <;> norm_num [homQcsSign] <;>
    first | linear_combination h | linear_combination -h

/-- Differentiate in the source direction only, keeping the matrix fixed over R.
Multiplication by the denominator clears the fraction without dividing by the determinant. -/
theorem hom_qah_slope (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) A)
    (hg : ∀ e l, KaehlerDifferential.D R A (g.1 e l) = 0)
    (x y : A) (u : Aˣ) (hu : (homQdiRow c x ᵥ* g.1) d = u.val)
    (hy : homQdiRow d y = fun e => (u⁻¹).val * (homQdiRow c x ᵥ* g.1) e) :
    KaehlerDifferential.D R A y =
      ((homQcsSign A c : A) * (homQcsSign A d : A) * (u⁻¹).val ^ 2) •
        KaehlerDifferential.D R A x := by
  have he : y = (u⁻¹).val * (homQdiRow c x ᵥ* g.1) (1-d) := by
    refine Eq.trans ?_ (congrFun hy (1-d))
    fin_cases d <;> simp [homQdiRow]
  have h (l : Fin 2) : KaehlerDifferential.D R A ((homQdiRow c x ᵥ* g.1) l) =
      g.1 (1-c) l • KaehlerDifferential.D R A x := by
    rw [hom_qah_row, map_add, Derivation.leibniz, hg, hg, smul_zero, add_zero, zero_add]
  have h₁ := (KaehlerDifferential.D R A).leibniz u.val y
  rw [he, ← mul_assoc, Units.mul_inv, one_mul, h, ← hu, h] at h₁
  rw [hu] at h₁
  have h₂ := congrArg ((u⁻¹).val • ·) h₁
  dsimp only at h₂
  rw [smul_add, smul_smul, smul_smul, Units.inv_mul, one_smul, smul_smul, smul_smul] at h₂
  rw [he, eq_sub_iff_add_eq.mpr h₂.symm, ← sub_smul, ← hom_qah_minor]
  congr 1
  rw [hom_qah_row] at hu
  rw [hom_qah_row]
  calc
    _ = ((u⁻¹).val * g.1 (1-c) (1-d)) * (u.val * (u⁻¹).val) -
        ((u⁻¹).val * ((u⁻¹).val * (g.1 c (1-d) + g.1 (1-c) (1-d) * x)) *
        g.1 (1-c) d) := by rw [Units.mul_inv, mul_one]
    _ = _ := by rw [← hu]; ring

/-- Simultaneous comparison on an arbitrary chart test. The first formula
uses the actual target coordinates of the right action. The second and third
are the two generators and the last is the commuting square on their duals. -/
theorem hom_qah_action (R : Type u) [CommRing R] [Algebra R A] (f : homQpgChart k i →ₐ[k] A)
    (g : SpecialLinearGroup (Fin 2) R) (j : I₄) (u v : Aˣ)
    (hu : (homQdiRow i.1 (f (homQscU k i)) ᵥ*
      (SpecialLinearGroup.map (algebraMap R A) g).1) j.1 = u.val)
    (hv : (homQdiRow i.2 (f (homQscV k i)) ᵥ*
      (SpecialLinearGroup.map (algebraMap R A) g).1) j.2 = v.val) :
    let G := SpecialLinearGroup.map (algebraMap R A) g
    let J := (homQcsSigned i j (u*v)).val
    ∃ t : homQpgChart k j →ₐ[k] A,
      homQdiRow j.1 (t (homQscU k j)) =
        (fun d => (u⁻¹).val * (homQdiRow i.1 (f (homQscU k i)) ᵥ* G.1) d) ∧
      homQdiRow j.2 (t (homQscV k j)) =
        (fun d => (v⁻¹).val * (homQdiRow i.2 (f (homQscV k i)) ᵥ* G.1) d) ∧
      homQahWedge R (t (homQscU k j)) (t (homQscV k j)) =
        J • homQahWedge R (f (homQscU k i)) (f (homQscV k i)) ∧
      t (homQscEq k j ^ 2) = ((u*v)⁻¹).val ^ 2 * f (homQscEq k i ^ 2) ∧
      ∀ z : A, (homQcsEps A j).val * (J * z) =
        ((u*v)⁻¹).val ^ 2 * ((homQcsEps A i).val * z) := by
  intro G J
  obtain ⟨t,h₁,h₂,he,_⟩ := hom_qdi_chart_action f G j u v hu hv
  refine ⟨t,h₁,h₂,?_,?_,fun z => (hom_qcs_compare i j (u*v) z (J*z)).mp rfl⟩
  · have hg (e l) : KaehlerDifferential.D R A (G.1 e l) = 0 :=
      Derivation.map_algebraMap (KaehlerDifferential.D R A) (g.1 e l)
    have hx := hom_qah_slope _ _ G hg _ _ u hu h₁
    have hy := hom_qah_slope _ _ G hg _ _ v hv h₂
    let a := (homQcsSign A i.1).val * (homQcsSign A j.1).val * (u⁻¹).val ^ 2
    let b := (homQcsSign A i.2).val * (homQcsSign A j.2).val * (v⁻¹).val ^ 2
    have h : J = a * b := by
      simp only [J, homQcsSigned, homQcsEps, a, b, Units.val_mul,
        Units.val_pow_eq_pow_val, mul_inv, mul_pow]
      ac_rfl
    rw [h]
    have h' := (exteriorPower.ιMulti A 2).toMultilinearMap.map_smul_univ
      ![a,b] ![KaehlerDifferential.D R A (f (homQscU k i)),
        KaehlerDifferential.D R A (f (homQscV k i))]
    rw [Fin.prod_univ_two] at h'
    refine Eq.trans (congrArg (exteriorPower.ιMulti A 2) ?_) h'
    funext l
    fin_cases l
    · exact hx
    · exact hy
  · rw [map_pow, he, mul_pow, map_pow, mul_inv, Units.val_mul]

end Action

section Cocycle
variable {A : Type u} [CommRing A]

/-- The source row has a unit entry. Right multiplication preserves the
property of having some entry outside any specified proper ideal. -/
theorem hom_qah_unimodular (g : SpecialLinearGroup (Fin 2) A) (c : Fin 2)
    (a : A) (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ d, (homQdiRow c a ᵥ* g.1) d ∉ I := by
  by_contra! h
  have e : ((homQdiRow c a ᵥ* g.1) ᵥ* (g⁻¹).1) c = 1 := by
    rw [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one,
      vecMul_one, homQdiRow, if_pos rfl]
  apply hI
  apply (Ideal.eq_top_iff_one I).mpr
  rw [← e, vecMul, dotProduct, Fin.sum_univ_two]
  exact I.add_mem (I.mul_mem_right _ (h 0)) (I.mul_mem_right _ (h 1))

theorem hom_qah_action_cover (g : SpecialLinearGroup (Fin 2) A) (i : I₄) (x y : A)
    (I : Ideal A) (hI : I.IsPrime) :
    ∃ j : I₄, (homQdiRow i.1 x ᵥ* g.1) j.1 * (homQdiRow i.2 y ᵥ* g.1) j.2 ∉ I := by
  obtain ⟨c,hc⟩ := hom_qah_unimodular g i.1 x I hI.ne_top
  obtain ⟨d,hd⟩ := hom_qah_unimodular g i.2 y I hI.ne_top
  exact ⟨(c,d), fun h => (hI.mem_or_mem h).elim hc hd⟩

/-- Denominators compose under right multiplication. This includes changes
of source and target charts by taking either matrix to be the identity. -/
theorem hom_qah_comp (p q : Fin 2 → A) (g h : SpecialLinearGroup (Fin 2) A)
    (u v : Aˣ) (e : Fin 2) (hq : q = fun d => (u⁻¹).val * (p ᵥ* g.1) d)
    (hv : (q ᵥ* h.1) e = v.val) :
    (p ᵥ* (g*h).1) e = (u*v).val ∧
      (fun d => (v⁻¹).val * (q ᵥ* h.1) d) =
        (fun d => ((u*v)⁻¹).val * (p ᵥ* (g*h).1) d) := by
  have H : q ᵥ* h.1 = (u⁻¹).val • (p ᵥ* (g*h).1) := by
    rw [hq, SpecialLinearGroup.coe_mul, ← vecMul_vecMul, ← vecMul_smul]
    rfl
  rw [H, Pi.smul_apply, smul_eq_mul] at hv
  constructor
  · rw [Units.val_mul, ← hv, ← mul_assoc, Units.mul_inv, one_mul]
  · funext d
    rw [H, Pi.smul_apply, smul_eq_mul, mul_inv, Units.val_mul]
    ring

theorem hom_qah_cocycle (i j l : I₄) (u v a b : Aˣ) :
    homQcsSigned i j (u*v) * homQcsSigned j l (a*b) =
      homQcsSigned i l ((u*a)*(v*b)) := by
  have e : homQcsEps A j * homQcsEps A j = 1 := Units.ext (hom_qcs_eps A j)
  unfold homQcsSigned
  rw [mul_mul_mul_comm u a v b]
  calc
    _ = (homQcsEps A j * homQcsEps A j) * (homQcsEps A i * homQcsEps A l *
      ((u*v)⁻¹ ^ 2 * (a*b)⁻¹ ^ 2)) := by ac_rfl
    _ = _ := by rw [e, one_mul, ← mul_pow, ← mul_inv]

theorem hom_qah_identity (i : I₄) :
    homQcsSigned i i (1 : Aˣ) = 1 := by
  rw [homQcsSigned, inv_one, one_pow, mul_one]
  exact Units.ext (hom_qcs_eps A i)

/-- With the identity matrix the two units give precisely the overlap
denominator, so the signed multiplier specializes to the chart law. -/
theorem hom_qah_overlap {k : Type u} [Field k] (i j : I₄)
    (f : homQpgChart k i →+* A) (u v : Aˣ)
    (hu : (homQdiRow i.1 (f (homQscU k i)) ᵥ* (1 : Matrix (Fin 2) (Fin 2) A)) j.1 = u.val)
    (hv : (homQdiRow i.2 (f (homQscV k i)) ᵥ* (1 : Matrix (Fin 2) (Fin 2) A)) j.2 = v.val) :
    (u*v).val = f (homQscDen k i j) := by
  rw [vecMul_one] at hu hv
  rw [Units.val_mul, ← hu, ← hv, homQscDen, map_mul, homQdiRow, homQdiRow]
  simp only [eq_comm (a := j.1) (b := i.1), eq_comm (a := j.2) (b := i.2),
    apply_ite f, map_one]

/-- On a common subopen both multipliers specialize to the actual frame laws. -/
theorem hom_qah_transition {k : Type u} [Field k] {i j : I₄} {U : (homQpsX k).Opens}
    (a : U ≤ homQgcOpen k i) (b : U ≤ homQgcOpen k j) (f : Γ(homQpsX k,U) →+* A)
    (u : Aˣ) (hu : u.val = f (homQgcValue a (homQscDen k i j))) :
    (homQcsSigned i j u).val = f ((homQgcJacob k).t U i j a b) ∧
    (u⁻¹).val ^ 2 = f ((homQgcDiv k 2).t U i j a b) := by
  have h : (u⁻¹).val = f (homQgcValue b (homQscDen k j i)) := by
    apply u.isUnit.mul_right_inj.mp
    rw [Units.mul_inv, hu, ← map_mul, hom_qgc_den a b i]
    simp only [homQscDen, if_true, one_mul, map_one]
  simp only [homQcsSigned, Units.val_mul, Units.val_pow_eq_pow_val, h, homQgcJacob,
    homQgcTwist, homQgcDiv, homQgcE, map_mul, map_pow, hom_qgc_sign]
  exact ⟨congrArg (· * _) (mul_comm _ _), trivial⟩

theorem hom_qah_row_map {B : Type u} [CommRing B] (f : A →+* B)
    (p : Fin 2 → A) (g : SpecialLinearGroup (Fin 2) A) (e : Fin 2) :
    ((f ∘ p) ᵥ* (SpecialLinearGroup.map f g).1) e = f ((p ᵥ* g.1) e) := by
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Function.comp_apply, map_add, map_mul]
  rfl

/-- A change of test ring preserves both the unit denominator and the
entire normalized target row. -/
theorem hom_qah_natural {B : Type u} [CommRing B] (f : A →+* B)
    (p : Fin 2 → A) (g : SpecialLinearGroup (Fin 2) A) (e : Fin 2) (u : Aˣ)
    (hu : (p ᵥ* g.1) e = u.val) :
    ((f ∘ p) ᵥ* (SpecialLinearGroup.map f g).1) e = (Units.map f.toMonoidHom u).val ∧
    ∀ d, f ((u⁻¹).val * (p ᵥ* g.1) d) =
      ((Units.map f.toMonoidHom u)⁻¹).val * ((f ∘ p) ᵥ* (SpecialLinearGroup.map f g).1) d := by
  constructor
  · rw [hom_qah_row_map, hu]
    rfl
  · intro d
    rw [hom_qah_row_map, map_mul, ← map_inv]
    rfl

theorem hom_qah_signed_map {B : Type u} [CommRing B] (f : A →+* B)
    (i j : I₄) (u : Aˣ) :
    Units.map f.toMonoidHom (homQcsSigned i j u) =
      homQcsSigned i j (Units.map f.toMonoidHom u) := by
  rw [homQcsSigned, homQcsSigned, map_mul, map_mul, map_pow, map_inv,
    show Units.map f.toMonoidHom (homQcsEps A i) = homQcsEps B i from
      Units.ext (hom_qgc_sign f i),
    show Units.map f.toMonoidHom (homQcsEps A j) = homQcsEps B j from
      Units.ext (hom_qgc_sign f j)]

end Cocycle

section DifferentialAction
variable (k : Type u) [Field k] {K A : Type u} [Field K] [Algebra k K]
    [CommRing A] [Algebra K A] {p q : Fin 2 → K} {i j : I₄}
    {x y : Spec (.of K) ⟶ homQpsX k}

/-- Specializing the test-algebra signed multiplier gives the algebraic
differential action on the entire fiber, including over the diagonal. -/
theorem hom_qah_move (g : SpecialLinearGroup (Fin 2) K)
    (hi : HomQpgOn i p q) (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (hx : x = homQsmPoint k hi) (hy : y = homQsmPoint k hj)
    (s t : A) (u v : Aˣ)
    (hu : (homQdiRow i.1 s ᵥ* (SpecialLinearGroup.map (algebraMap K A) g).1) j.1 = u.val)
    (hv : (homQdiRow i.2 t ᵥ* (SpecialLinearGroup.map (algebraMap K A) g).1) j.2 = v.val)
    (f : A →ₐ[K] K) (hs : f s = p (1-i.1) / p i.1) (ht : f t = q (1-i.2) / q i.2)
    (z : HomQihAnti k x) :
    homQihFrame k hj hy (homQihAct k g hi hj hx hy z) =
      f (homQcsSigned i j (u*v)).val * homQihFrame k hi hx z := by
  rw [hom_qah_row] at hu hv
  have h : homQicLinear i.1 j.1 g s * (u⁻¹).val = 1 :=
    (congrArg (· * (u⁻¹).val) hu).trans u.mul_inv
  have e : homQicLinear i.2 j.2 g t * (v⁻¹).val = 1 :=
    (congrArg (· * (v⁻¹).val) hv).trans v.mul_inv
  rw [hom_qic_act k x g hi hj s t _ _ h e f hs ht y hx hy]
  simp only [homQicSlope, homQcsSigned, Units.val_mul, Units.val_pow_eq_pow_val, mul_inv,
    map_mul, map_pow, f.commutes, hom_qsm_sign K f, homQccOrientation, mul_pow]
  ac_rfl

theorem hom_qah_den (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K)
    (hp : p c ≠ 0) (hd : (p ᵥ* g.1) d ≠ 0) (s : A) (u : Aˣ)
    (hu : (homQdiRow c s ᵥ* (SpecialLinearGroup.map (algebraMap K A) g).1) d = u.val)
    (f : A →ₐ[K] K) (hs : f s = p (1-c) / p c) :
    f (u⁻¹).val = p c / (p ᵥ* g.1) d := by
  rw [hom_qah_row] at hu
  have e : homQicLinear c d g s * (u⁻¹).val = 1 :=
    (congrArg (· * (u⁻¹).val) hu).trans u.mul_inv
  have h := congrArg f e
  rw [homQicLinear, map_mul, map_add, map_mul, f.commutes, f.commutes, hs, map_one] at h
  change homQsmLinear c d g (p (1-c) / p c) * f (u⁻¹).val = 1 at h
  rw [hom_qsm_linear _ _ _ hp] at h
  apply mul_left_cancel₀ (div_ne_zero hd hp)
  rw [h, div_mul_div_cancel₀ hp, div_self hd]

/-- The conjugated map of #78 has the squared ideal's multiplier on
every vector, even where specialization kills the inclusion section. -/
theorem hom_qah_cartier (g : SpecialLinearGroup (Fin 2) K)
    (hi : HomQpgOn i p q) (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (hx : x = homQsmPoint k hi) (hy : y = homQsmPoint k hj)
    (s t : A) (u v : Aˣ)
    (hu : (homQdiRow i.1 s ᵥ* (SpecialLinearGroup.map (algebraMap K A) g).1) j.1 = u.val)
    (hv : (homQdiRow i.2 t ᵥ* (SpecialLinearGroup.map (algebraMap K A) g).1) j.2 = v.val)
    (f : A →ₐ[K] K) (hs : f s = p (1-i.1) / p i.1) (ht : f t = q (1-i.2) / q i.2)
    (z : HomQihFiber (homQgcDiv k 2) x) :
    homQihCoord (homQgcDiv k 2) y (hom_qih_on k hj hy) (homQihCartierAct k g hi hj hx hy z) =
      f (((u*v)⁻¹).val ^ 2) * homQihCoord (homQgcDiv k 2) x (hom_qih_on k hi hx) z := by
  rw [hom_qih_cartier_act, mul_inv, Units.val_mul, map_pow, map_mul,
    hom_qah_den _ _ g hi.1 hj.1 s u hu f hs, hom_qah_den _ _ g hi.2 hj.2 t v hv f ht,
    div_mul_div_comm]
  rfl

end DifferentialAction

section Model
attribute [local instance] homQimAlg homQimRing homQimAlgSub homQimMul homQimAdd homQimMonoid
variable {k : Type u} [Field k] (S : Subring k) [IsFractionRing S k]
    {U U' : (homQimX S).Opens} {V V' : (homQpsX k).Opens} {i j : I₄}

/-- The model's local sections give actual sections of the dual Kähler determinant. -/
def homQahPull (e : V ≤ homQimSpecialize S ⁻¹ᵁ U)
    (a : U ≤ homQimOpen S i) (b : V ≤ homQgcOpen k i) (s : HomQgcSec (homQimJacob S) U) :
    (homQicAnti k).val.obj (op V) :=
  (homQicAntiIso k).inv.val.app (op V)
    (homQihPull (homQimSpecialize S) (homQimJacob S) (homQgcJacob k) e a b s)

theorem hom_qah_pull (e : V ≤ homQimSpecialize S ⁻¹ᵁ U)
    (a : U ≤ homQimOpen S i) (b : V ≤ homQgcOpen k i) (s : HomQgcSec (homQimJacob S) U) :
    (homQicAntiFrame k).coord i V b (homQahPull S e a b s) =
      (homQimSpecialize S).appLE U V e (homQgcLocal (homQimJacob S) a s) := by
  rw [← hom_qid_local _ (hom_qic_anti_matches k) (hom_qgc_cover k)]
  exact (congrArg (homQgcLocal (homQgcJacob k) b)
    (hom_qiu_inverse _ (homQicAntiIso k) V _)).trans (hom_qih_pull _ _ _ _ _ _ _)

theorem hom_qah_chart (e : V ≤ homQimSpecialize S ⁻¹ᵁ U)
    (a : U ≤ homQimOpen S i) (b : V ≤ homQgcOpen k i)
    (c : U ≤ homQimOpen S j) (d : V ≤ homQgcOpen k j) (s : HomQgcSec (homQimJacob S) U) :
    homQahPull S e a b s = homQahPull S e c d s := by
  rw [homQahPull, homQahPull, hom_qih_base_change_chart S e a b c d]

theorem hom_qah_pull_res (e : V ≤ homQimSpecialize S ⁻¹ᵁ U)
    (a : U ≤ homQimOpen S i) (b : V ≤ homQgcOpen k i)
    (h : U' ≤ U) (g : V' ≤ V) (e' : V' ≤ homQimSpecialize S ⁻¹ᵁ U')
    (s : HomQgcSec (homQimJacob S) U) :
    homQidMap (homQicAnti k) g (homQahPull S e a b s) =
      homQahPull S e' (h.trans a) (g.trans b) (homQgcRestrict (homQimJacob S) h s) := by
  apply ((homQicAntiFrame k).coord i V' (g.trans b)).injective
  rw [hom_qid_nat, hom_qah_pull, hom_qah_pull, hom_qgc_local_res]
  exact CategoryTheory.congr_fun (((homQimSpecialize S).appLE_map e (homOfLE g).op).trans
    ((homQimSpecialize S).map_appLE e' (homOfLE h).op).symm) _

theorem hom_qah_pull_iso (e : V ≤ homQimSpecialize S ⁻¹ᵁ U)
    (a : U ≤ homQimOpen S i) (b : V ≤ homQgcOpen k i) (s : HomQgcSec (homQimJacob S) U) :
    (homQahIso k).hom.val.app (op V) (homQahPull S e a b s) =
    (homQdiIso k 2).inv.val.app (op V)
      (homQihPull (homQimSpecialize S) (homQimDiv S 2) (homQgcDiv k 2) e a b
        ((homQimGlobal S).hom.val.app (op U) s)) := by
  have H := hom_qih_pull_iso (homQimSpecialize S) (homQimDiv S 2) (homQgcDiv k 2) e a b s
  rw [← hom_qiu_apply_inv _ (homQdiIso k 2) V
    ((homQahIso k).hom.val.app (op V) (homQahPull S e a b s)),
    hom_qah_square, homQahPull]
  erw [hom_qiu_inverse (homQgcJacob k) (homQicAntiIso k)]
  exact congrArg (fun z => (homQdiIso k 2).inv.val.app (op V) z) H.symm

def homQahGenerator (i : I₄) : (homQicAnti k).val.obj (op (homQgcOpen k i)) :=
  homQahPull S (hom_qim_preimage S i).ge le_rfl le_rfl (homQihGenerator (homQimJacob S) i)

theorem hom_qah_generator (i : I₄) :
    (homQicAntiFrame k).coord i _ le_rfl (homQahGenerator S i) = 1 := by
  rw [homQahGenerator, hom_qah_pull, homQihGenerator]
  erw [LinearEquiv.apply_symm_apply, map_one]

open NumberField IsDedekindDomain

theorem hom_qah_span {K : Type u} [Field K] [Algebra k K] (D : Subring K)
    (x : HomQipOver k K) {p q : Fin 2 → K} (hi : HomQpgOn i p q)
    (hx : x.val = homQsmPoint k hi) :
    let a := hom_qih_on k hi hx
    let t := (homQiuGerms (homQgcJacob k) (homQicAntiIso k) x.val a).app
      _ a (homQahGenerator S i)
    Set.range (fun d : D => d.val • t) = homQihSpan k D x hi hx := by
  intro a t
  have ht : t = (homQihFrame k hi hx).symm 1 := by
    apply (homQihCoord (homQgcJacob k) x.val a).injective
    dsimp only [t, homQiuGerms]
    rw [hom_qih_section_local _ _ a a _ le_rfl]
    have h : homQgcLocal (homQgcJacob k) (le_refl (homQgcOpen k i))
        (homQiuApply (homQgcJacob k) (homQicAntiIso k) _ (homQahGenerator S i)) = 1 :=
      (hom_qid_local _ (hom_qic_anti_matches k) (hom_qgc_cover k) i _ _).trans
        (hom_qah_generator S i)
    rw [h, map_one, homQihFrame, LinearEquiv.apply_symm_apply]
  rw [ht]
  rfl

/-- On any integral chart at any finite place the image of the same
model generator spans the entire metric unit ball over the valuation ring. -/
theorem hom_qah_finite (k : Type u) [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) :
    letI := (homOhcEmb k (.inr v)).toAlgebra
    letI := hom_qip_fraction k
    let D : Subring (HomOhcCompletion k (.inr v)) := (v.adicCompletionIntegers k).toSubring
    ∀ x : HomQipOver k (HomOhcCompletion k (.inr v)),
      (∃ (i : I₄) (p q : Fin 2 → HomOhcCompletion k (.inr v)) (hi : HomQpgOn i p q),
        x.val = homQsmPoint k hi ∧ HomQihIntegral k (homQipS k) D hi) ∧
      ∀ (i : I₄) (p q : Fin 2 → HomOhcCompletion k (.inr v)) (hi : HomQpgOn i p q)
        (hx : x.val = homQsmPoint k hi), HomQihIntegral k (homQipS k) D hi →
      let a := hom_qih_on k hi hx
      let t := (homQiuGerms (homQgcJacob k) (homQicAntiIso k) x.val a).app
        _ a (homQahGenerator (homQipS k) i)
      Set.range (fun d : D => (show HomOhcCompletion k (.inr v) from d.val) • t) = homQihBall k (homOhcAbs k (.inr v)) x := by
  letI := (homOhcEmb k (.inr v)).toAlgebra
  letI := hom_qip_fraction k
  intro D x
  have H := hom_qih_uniform (K := HomOhcCompletion k (.inr v)) k (homQipS k) D
    (homOhcAbs k (.inr v)) (hom_qip_emb k v) (hom_qip_mem_iff k v)
    ((homOhcNumberField k).nonneg (.inr v)) x
  exact ⟨H.1, fun i p q hi hx h => (hom_qah_span (K := HomOhcCompletion k (.inr v))
    (homQipS k) D x hi hx).trans (H.2 i p q hi hx h)⟩

end Model

section Metric
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (x : HomQipOver k K) {i : I₄} {p q : Fin 2 → K} {α : K →*₀ ℝ}

theorem hom_qah_isometry (h0 : ∀ t, 0 ≤ α t) (hi : HomQpgOn i p q)
    (hx : x.val = homQsmPoint k hi) (z : HomQihAnti k x.val) :
    homQihMetric k x α z = homQcmNorm α 2 i p q
      (homQihCoord (homQgcDiv k 2) x.val (hom_qih_on k hi hx)
        (homQihGlobal (homQgcDiv k 2) x.val (hom_qih_on k hi hx) z)) :=
  (hom_qih_metric k x h0 hi hx z).trans (hom_qih_isometry k h0 hi hx z)

theorem hom_qah_metric (h0 : ∀ t, 0 ≤ α t) (hi : HomQpgOn i p q)
    (hx : x.val = homQsmPoint k hi) (z : HomQihAnti k x.val) :
    homQihMetric k x α z = α (homQihFrame k hi hx z) * homQcmWeight α i p q ^ 2 := by
  rw [hom_qih_metric k x h0 hi hx, homQihNorm, homQcmAnti, homQcmTop, map_one, one_mul, inv_inv]

theorem hom_qah_norm (h0 : ∀ t, 0 ≤ α t) (z : HomQihAnti k x.val) (c : K) :
    (homQihMetric k x α z = 0 ↔ z = 0) ∧ 0 ≤ homQihMetric k x α z ∧
      homQihMetric k x α (c • z) = α c * homQihMetric k x α z := by
  obtain ⟨i,p,q,hi,hx,hp,hq⟩ := hom_qih_max_chart k x h0
  rw [hom_qih_max_norm k x h0 hi hx hp hq, hom_qih_max_norm k x h0 hi hx hp hq,
    map_smul, smul_eq_mul, map_mul]
  exact ⟨(map_eq_zero α).trans (map_eq_zero_iff _ (homQihFrame k hi hx).injective),h0 _,rfl⟩

theorem hom_qah_value (h0 : ∀ t, 0 ≤ α t) (hi : HomQpgOn i p q)
    (hx : x.val = homQsmPoint k hi) (c : K) :
    homQihMetric k x α (c • homQahAt k (hom_qih_on k hi hx)) =
      α c * (α (homQpgDet p q) / (homOhcMax α p * homOhcMax α q)) ^ 2 := by
  rw [hom_qah_rows k hi hx, hom_qih_metric k x h0 hi hx, hom_qih_local_norm k h0 hi hx]

/-- The degree-one factor giving u is itself the metric on the
inclusion of the actual diagonal ideal. -/
theorem hom_qah_diagonal (h0 : ∀ t, 0 ≤ α t) (hi : HomQpgOn i p q)
    (hx : x.val = homQsmPoint k hi) (hd : homQpgDet p q ≠ 0) :
    homQcmNorm α 1 i p q
      (homQihCoord (homQgcDiv k 1) x.val (hom_qih_on k hi hx)
        (homQdiAt k 1 (hom_qih_on k hi hx))) =
    (homOhcMatMax α (homQpgPoint p q hd).1)⁻¹ := by
  rw [hom_qdi_at k 1 hi hx, pow_one]
  exact hom_qcm_matrix h0 hi hd

/-- A chart presentation uses any pair of admissible rows and a fiber coordinate. -/
abbrev HomQahChart (K : Type u) [Field K] (i : I₄) :=
  {r : (Fin 2 → K) × (Fin 2 → K) × K // HomQpgOn i r.1 r.2.1}

abbrev HomQahTotal (k K : Type u) [Field k] [Field K] [Algebra k K] :=
  Σ y : HomQipOver k K, HomQihAnti k y.val

def homQahChart (i : I₄) (r : HomQahChart K i) : HomQahTotal k K :=
  ⟨⟨homQsmPoint k r.property, hom_qsm_base k r.property⟩,
    (homQihFrame k r.property rfl).symm r.val.2.2⟩

theorem hom_qah_cover (z : HomQahTotal k K) :
    ∃ (i : I₄) (r : HomQahChart K i), homQahChart k i r = z := by
  obtain ⟨⟨x,hx⟩,z⟩ := z
  obtain ⟨i,p,q,hi,rfl⟩ := hom_qip_exists k x hx
  refine ⟨i,⟨(p,q,homQihFrame k hi rfl z),hi⟩,?_⟩
  exact congrArg (fun t => Sigma.mk (β := fun y : HomQipOver k K => HomQihAnti k y.val)
    ⟨homQsmPoint k hi,hx⟩ t) ((homQihFrame k hi rfl).symm_apply_apply z)

end Metric

section Continuity
open TopologicalSpace
variable (k K : Type u) [Field k] [NormedField K] [Algebra k K]

/-- Quotient topology from homogeneous row presentations and the coefficient
in the dual wedge frame on each chart. -/
def homQahTopology : TopologicalSpace (HomQahTotal k K) :=
  ⨆ i : I₄, coinduced (homQahChart (K := K) k i) inferInstance

theorem hom_qah_continuous {α : K →*₀ ℝ} (hc : Continuous α) (h0 : ∀ t, 0 ≤ α t) :
    @Continuous _ _ (homQahTopology k K) inferInstance
      (fun z : HomQahTotal k K => homQihMetric k z.1 α z.2) := by
  apply continuous_iSup_dom.mpr
  intro i
  apply continuous_coinduced_dom.mpr
  suffices H : Continuous (fun r : HomQahChart K i =>
      α r.val.2.2 * homQcmWeight α i r.val.1 r.val.2.1 ^ 2) by
    refine H.congr fun r => ?_
    let x : HomQipOver k K := ⟨homQsmPoint k r.property,hom_qsm_base k r.property⟩
    change _ = homQihMetric k x α ((homQihFrame k r.property rfl).symm r.val.2.2)
    rw [hom_qah_metric k x h0 r.property rfl, LinearEquiv.apply_symm_apply]
  have hp (a : Fin 2) : Continuous (fun r : HomQahChart K i => r.val.1 a) :=
    (continuous_apply a).comp continuous_subtype_val.fst
  have hq (a : Fin 2) : Continuous (fun r : HomQahChart K i => r.val.2.1 a) :=
    (continuous_apply a).comp continuous_subtype_val.snd.fst
  refine (hc.comp continuous_subtype_val.snd.snd).mul (Continuous.pow ?_ 2)
  refine (hc.comp ((hp i.1).mul (hq i.2))).div
    (((hc.comp (hp 0)).max (hc.comp (hp 1))).mul ((hc.comp (hq 0)).max (hc.comp (hq 1)))) ?_
  intro r
  exact mul_ne_zero (hom_ohc_max_pos h0 fun h => r.property.1 (by rw [h]; rfl)).ne'
    (hom_ohc_max_pos h0 fun h => r.property.2 (by rw [h]; rfl)).ne'

end Continuity

open NumberField IsDedekindDomain

section Places
variable (k : Type u) [Field k] [NumberField k]
    (v : InfinitePlace k ⊕ HeightOneSpectrum (𝓞 k))

theorem hom_qah_abs : Continuous (homOhcAbs k v) := by
  cases v with
  | inl w => exact (continuous_norm (E := w.Completion)).pow w.mult
  | inr w => exact continuous_norm (E := w.adicCompletion k)

theorem hom_qah_every_place :
    letI := (homOhcEmb k v).toAlgebra
    @Continuous _ _ (homQahTopology k (HomOhcCompletion k v)) inferInstance
      (fun z : HomQahTotal k (HomOhcCompletion k v) =>
        homQihMetric k z.1 (homOhcAbs k v) z.2) := by
  letI := (homOhcEmb k v).toAlgebra
  exact hom_qah_continuous k _ (hom_qah_abs k v) ((homOhcNumberField k).nonneg v)

end Places

section Height
open Filter Function TopologicalSpace

variable {k : Type u} [Field k] {I : Type*} {K : I → Type u} [∀ v, Field (K v)]
    (Pl : HomOhcPlaces k K)

/-- Norm of the rationally scaled section on the actual point from #78. -/
def homQahPlace (c : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) : ℝ :=
  letI := (Pl.emb v).toAlgebra
  let h := (hom_qsm_rows (Pl.nonneg v) (y.1 v)).choose_spec.1
  let x : HomQipOver k (K v) := ⟨homQsmPoint k h, hom_qsm_base k h⟩
  homQihMetric k x (Pl.abs v) (Pl.emb v c • homQahAt k (hom_qih_on k h rfl))

theorem hom_qah_place (c : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) :
    homQahPlace Pl c y v = homQihPlace Pl c y v := by
  letI := (Pl.emb v).toAlgebra
  let h := (hom_qsm_rows (Pl.nonneg v) (y.1 v)).choose_spec.1
  let x : HomQipOver k (K v) := ⟨homQsmPoint k h, hom_qsm_base k h⟩
  dsimp only [homQahPlace]
  rw [hom_qah_rows k h rfl, hom_qih_metric k x (Pl.nonneg v) h rfl]
  rfl

theorem hom_qah_any (c : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I)
    {i : I₄} {p q : Fin 2 → K v} (hi : HomQpgOn i p q) (hd : homQpgDet p q ≠ 0)
    (hy : homQpgPoint p q hd = y.1 v) :
    letI := (Pl.emb v).toAlgebra
    ∀ (x : HomQipOver k (K v)) (hx : x.val = homQsmPoint k hi),
      homQihMetric k x (Pl.abs v) (Pl.emb v c • homQahAt k (hom_qih_on k hi hx)) =
        homQahPlace Pl c y v := by
  letI := (Pl.emb v).toAlgebra
  intro x hx
  rw [hom_qah_place, hom_qah_rows k hi hx]
  exact hom_qih_place_metric Pl c y v hi hd hy x hx

theorem hom_qah_factor (c : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) :
    homQahPlace Pl c y v =
      Pl.abs v (Pl.emb v c) * (homOhcMatMax (Pl.abs v) (y.1 v).1 ^ 2)⁻¹ ∧
    0 < homQahPlace Pl c y v := by
  rw [hom_qah_place, hom_qih_place, hom_qsm_place, homQcmSigma]
  exact ⟨rfl,mul_pos (hom_ohc_abs_pos Pl v (Units.map (Pl.emb v).toMonoidHom c))
    (inv_pos.mpr (pow_pos (hom_ohc_matMax_pos (Pl.nonneg v) _) _))⟩

def homQahHeight (c : kˣ) (y : HomOhcAdelicQuadric Pl) : ℝ :=
  ∏' v, (homQahPlace Pl c y v)⁻¹

theorem hom_qah_product (c : kˣ) (y : HomOhcAdelicQuadric Pl) :
    (∀ᶠ v in cofinite, homQahPlace Pl c y v = 1) ∧
    (support fun v => Real.log (homQahPlace Pl c y v)).Finite ∧
    (-(∑ᶠ v, Real.log (homQahPlace Pl c y v))) = 2 * homOhcQuadricBoundary Pl y () ∧
    HasProd (fun v => (homQahPlace Pl c y v)⁻¹)
      (Real.exp (2 * homOhcQuadricBoundary Pl y ())) := by
  simp only [hom_qah_place]
  have h := hom_qih_product Pl c y
  refine ⟨?_, h.1, hom_qih_height Pl c y, h.2⟩
  simp only [hom_qih_place]
  exact hom_qsm_one Pl c y

theorem hom_qah_height (c : kˣ) (y : HomOhcAdelicQuadric Pl) :
    homQahHeight Pl c y = Real.exp (2 * homOhcQuadricBoundary Pl y ()) :=
  (hom_qah_product Pl c y).2.2.2.tprod_eq

end Height

section RestrictedProduct
open Filter Function TopologicalSpace
variable {k : Type u} [Field k] {I : Type*} {K : I → Type u} [∀ v, NormedField (K v)]
    (Pl : HomOhcPlaces k K)

/-- The subspace of families integral off a fixed finite set. -/
abbrev HomQahStage (s : Finset I) :=
  {y : HomOhcAdelicQuadric Pl // ∀ v, v ∉ s → HomOhcIntegral (Pl.abs v) (y.val v).1}

def homQahEntry (s : Finset I) (z : HomQahStage Pl s) : ∀ v, Fin 2 → Fin 2 → K v :=
  fun v i j => (z.val.val v).1 i j

/-- Final topology from the product subspace topologies on the stages. -/
def homQahAdelicTopology : TopologicalSpace (HomOhcAdelicQuadric Pl) :=
  ⨆ s : Finset I, coinduced (Subtype.val : HomQahStage Pl s → HomOhcAdelicQuadric Pl)
    (induced (homQahEntry Pl s) inferInstance)

theorem hom_qah_stages (y : HomOhcAdelicQuadric Pl) :
    ∃ s : Finset I, ∃ z : HomQahStage Pl s, z.val = y := by
  classical
  have h : {v | ¬ HomOhcIntegral (Pl.abs v) (y.val v).1}.Finite := y.property
  exact ⟨h.toFinset,⟨y,fun v hv => by_contra fun e => hv (h.mem_toFinset.mpr e)⟩,rfl⟩

theorem hom_qah_continuous_height (hc : ∀ v, Continuous (Pl.abs v)) (c : kˣ) :
    @Continuous _ _ (homQahAdelicTopology Pl) inferInstance (homQahHeight Pl c) := by
  classical
  have h : {v | ¬ ∀ a b, Pl.abs v (a+b) ≤ max (Pl.abs v a) (Pl.abs v b)}.Finite := Pl.ultra
  apply continuous_iSup_dom.mpr
  intro s
  apply continuous_coinduced_dom.mpr
  letI := induced (homQahEntry Pl s) inferInstance
  let F (v : I) (z : HomQahStage Pl s) := homOhcMatMax (Pl.abs v) (z.val.val v).1
  have hF (v : I) : Continuous (fun z => Real.log (F v z)) := by
    have ha : Continuous (homQahEntry Pl s) := continuous_induced_dom
    have hb (i j : Fin 2) : Continuous (fun z => Pl.abs v (homQahEntry Pl s z v i j)) :=
      (hc v).comp ((continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply v).comp ha)))
    exact (((hb 0 0).max (hb 0 1)).max ((hb 1 0).max (hb 1 1))).log
      (fun z => (hom_ohc_matMax_pos (Pl.nonneg v) (z.val.val v)).ne')
  let t := s ∪ h.toFinset
  refine ((show Continuous (fun _ : HomQahStage Pl s => (2 : ℝ)) from continuous_const).mul
    (continuous_finset_sum t (fun v _ => hF v))).rexp.congr ?_
  intro z
  rw [Function.comp_apply, hom_qah_height, homOhcQuadricBoundary]
  apply congrArg (fun w : ℝ => Real.exp (2 * w))
  symm
  apply finsum_eq_sum_of_support_subset
  intro v hv
  by_contra he
  obtain ⟨hs,hu⟩ := not_or.mp (mt Finset.mem_union.mpr he)
  have hn := of_not_not (mt (h.mem_toFinset (a := v)).mpr hu)
  exact hv ((congrArg Real.log (hom_ohc_matMax_one hn _ (z.property v hs))).trans Real.log_one)

end RestrictedProduct

section NumberField
open NumberField IsDedekindDomain
variable (k : Type u) [Field k] [NumberField k]

/-- All points of the restricted matrix-model adelic family, with one model
for the section norms. The scale is any nonzero rational scalar. -/
theorem hom_qah_number_field (c : kˣ) :
    @Continuous _ _ (homQahAdelicTopology (homOhcNumberField k)) inferInstance
      (homQahHeight (homOhcNumberField k) c) ∧
    ∀ y : HomOhcAdelicQuadric (homOhcNumberField k),
      homQahHeight (homOhcNumberField k) c y = homQahHeight (homOhcNumberField k) 1 y ∧
      homQahHeight (homOhcNumberField k) c y =
        Real.exp (2 * homOhcQuadricBoundary (homOhcNumberField k) y ()) := by
  refine ⟨hom_qah_continuous_height _ (hom_qah_abs k) c, fun y => ?_⟩
  rw [hom_qah_height, hom_qah_height]
  exact ⟨rfl,rfl⟩

end NumberField

end
end Manin
