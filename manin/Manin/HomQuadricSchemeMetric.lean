import Manin.HomQuadricCanonicalSheaf
import Manin.HomQuadricCanonicalMetric

/-! On the actual product opens, base change of the signed affine
isomorphism identifies the anticanonical and squared diagonal max norms.
We prove the pointwise group action and adelic height formulas. The
comparison with intrinsic global sheaves still requires descent. -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct KaehlerDifferential
attribute [local instance] MvPolynomial.gradedAlgebra
universe u w
local notation "I₄" => Fin 2 × Fin 2
variable (k : Type u) [Field k]

/-! ### Fibers of duals of free rank-one modules -/

section
variable {A M N : Type u} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N]

/-- The affine sheaf map takes the regular section from a module element
to the section from its image, on every open subset. -/
theorem hom_qsm_section (e : M ≃ₗ[A] N) (U : TopologicalSpace.Opens (PrimeSpectrum.Top A))
    (m : M) :
    (homQcsTilde e).hom.val.app (Opposite.op U)
      (ModuleCat.Tilde.toOpen (ModuleCat.of A M) U m) =
      ModuleCat.Tilde.toOpen (ModuleCat.of A N) U (e m) := by
  apply Subtype.ext
  funext p
  let S := p.1.asIdeal.primeCompl
  exact IsLocalizedModule.map_apply S (LocalizedModule.mkLinearMap S M)
    (LocalizedModule.mkLinearMap S N) e.toLinearMap m

variable (K : Type w) [Field K] [Algebra A K]

/-- Fiber coordinate dual to a chosen frame. -/
def homQsmCoord (b : A ≃ₗ[A] M) : (K ⊗[A] Dual A M) ≃ₗ[K] K :=
  (LinearEquiv.baseChange A K _ _
    (b.dualMap.trans (LinearMap.ringLmapEquivSelf A A A))).trans
    (TensorProduct.AlgebraTensorModule.rid A K K)

theorem hom_qsm_coord (b : A ≃ₗ[A] M) (z : K) (l : Dual A M) :
    homQsmCoord K b (z ⊗ₜ[A] l) = z * algebraMap A K (l (b 1)) := by
  change l (b 1) • z = _
  rw [Algebra.smul_def, mul_comm]

/-- This identity works on the entire tensor fiber, including at points
of the diagonal where the canonical section vanishes. -/
theorem hom_qsm_tensor (b : A ≃ₗ[A] M) (c : A ≃ₗ[A] N) (e : Dual A M ≃ₗ[A] Dual A N)
    (s : A) (he : ∀ l, e l (c 1) = s * l (b 1)) (x : K ⊗[A] Dual A M) :
    homQsmCoord K c (LinearEquiv.baseChange A K _ _ e x) =
      homQsmCoord K b x * algebraMap A K s := by
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero, zero_mul]
  | tmul z l =>
    change homQsmCoord K c (z ⊗ₜ[A] e l) = _
    rw [hom_qsm_coord, hom_qsm_coord, he, map_mul]
    ac_rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_mul]

end

/-! ### Evaluation on the actual product charts and their intersections -/

section
variable {K : Type w} [Field K] [Algebra k K] {i j : I₄} {p q : Fin 2 → K}

def homQsmEval (hi : HomQpgOn i p q) : homQpgChart k i →ₐ[k] K :=
  (homQpgEval k hi hi).comp (homQcsL k i i)

theorem hom_qsm_eq (hi : HomQpgOn i p q) :
    homQsmEval k hi (homQscEq k i) = homQcmLocal i p q :=
  hom_qpg_value_local k hi

theorem hom_qsm_unit (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQpgEval k hi hj (homQcsUnit k i j).val = homQcmT i j p q := by
  change homQpgValueLin k p q (homQscDen k i j).val = _
  rw [hom_qsc_den, ← zpow_one (homQcmT i j p q), ← hom_qcm_twist k hi hj]
  simp only [homQpgShift, one_mul]
  rfl

theorem hom_qsm_sign {A : Type u} [CommRing A] [Algebra k A]
    (f : A →ₐ[k] K) (i : I₄) :
    f (homQcsEps A i : A) = (homQccOrientation K i : K) := by
  unfold homQcsEps homQcsSign homQccOrientation homQccSign
  split_ifs <;> simp

theorem hom_qsm_sign_inv (K : Type w) [Field K] (i : I₄) :
    (homQccOrientation K i : K)⁻¹ = (homQccOrientation K i : K) :=
  inv_eq_of_mul_eq_one_right (hom_qcs_eps K i)

theorem hom_qsm_jac (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQpgEval k hi hj (homQcsJac k i j).val = homQcmJ i j p q := by
  have h : homQpgEval k hi hj (homQcsUnit k i j).inv = (homQcmT i j p q)⁻¹ := by
    rw [← hom_qsm_unit k hi hj]
    exact (inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.val_inv, map_one])).symm
  rw [homQcsJac, homQcsSigned, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    map_mul, map_mul, hom_qsm_sign, hom_qsm_sign, map_pow]
  change _ * homQpgEval k hi hj (homQcsUnit k i j).inv ^ 2 = _
  rw [h, inv_pow, homQcmJ, div_eq_mul_inv, hom_qsm_sign_inv, mul_comm (homQccOrientation K j : K)]

end


section
variable {K : Type u} [Field K] [Algebra k K] {i j : I₄} {p q : Fin 2 → K}

def homQsmPoint (hi : HomQpgOn i p q) : Spec (.of K) ⟶ homQpsX k :=
  Spec.map (CommRingCat.ofHom (homQsmEval k hi).toRingHom) ≫ homQpsChart k i

omit [Algebra k K] in
theorem hom_qsm_pair {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    {X : Scheme.{u}} (f : Spec (.of A) ⟶ X) (g : Spec (.of B) ⟶ X)
    (l : A →+* C) (r : B →+* C) (e : C →+* K)
    (a : A →+* K) (b : B →+* K) (ha : a = e.comp l) (hb : b = e.comp r)
    (h : Spec.map (CommRingCat.ofHom l) ≫ f = Spec.map (CommRingCat.ofHom r) ≫ g) :
    Spec.map (CommRingCat.ofHom a) ≫ f = Spec.map (CommRingCat.ofHom b) ≫ g := by
  rw [ha, hb]
  have h' := congrArg (Spec.map (CommRingCat.ofHom e) ≫ ·) h
  dsimp only at h'
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at h'
  exact h'

theorem hom_qsm_restrict {T : Type u} [CommRing T] [Algebra k T]
    {A B C : Subalgebra k T} (l : A ≤ B) (r : A ≤ C) (f : B →ₐ[k] K) (g : C →ₐ[k] K)
    (F : T →ₗ[k] K) (hf : ∀ x, f x = F x.val) (hg : ∀ x, g x = F x.val) :
    (f.comp (Subalgebra.inclusion l)).toRingHom =
      g.toRingHom.comp (Subalgebra.inclusion r).toRingHom :=
  RingHom.ext fun x => (hf (Subalgebra.inclusion l x)).trans (hg (Subalgebra.inclusion r x)).symm

theorem hom_qsm_point (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQsmPoint k hi = homQsmPoint k hj := by
  exact hom_qsm_pair (homQpsChart k i) (homQpsChart k j) (homQcsL k i j).toRingHom
    (homQcsR k i j).toRingHom (homQpgEval k hi hj).toRingHom
    (homQsmEval k hi).toRingHom (homQsmEval k hj).toRingHom
    (hom_qsm_restrict k (A := homQpgChart k i) le_sup_left le_sup_left
      (homQpgEval k hi hi) (homQpgEval k hi hj) (homQpgValueLin k p q)
      (hom_qpg_eval_apply hi hi) (hom_qpg_eval_apply hi hj))
    (hom_qsm_restrict k (A := homQpgChart k j) le_sup_left le_sup_right
      (homQpgEval k hj hj) (homQpgEval k hi hj) (homQpgValueLin k p q)
      (hom_qpg_eval_apply hj hj) (hom_qpg_eval_apply hi hj)) (hom_qps_pair k i j)

/-- Independent rescaling of the homogeneous representatives preserves
the scheme-valued point, even when a coordinate vanishes. -/
theorem hom_qsm_point_scale (s t : Kˣ) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j ((s : K) • p) ((t : K) • q)) :
    homQsmPoint k hj = homQsmPoint k hi := by
  have h : HomQpgOn i ((s : K) • p) ((t : K) • q) :=
    ⟨mul_ne_zero s.ne_zero hi.1, mul_ne_zero t.ne_zero hi.2⟩
  have he : homQpgValueLin k ((s : K) • p) ((t : K) • q) = homQpgValueLin k p q := by
    simp only [homQpgValueLin, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s.ne_zero,
      mul_div_mul_left _ _ t.ne_zero]
  have hf : homQpgEval k h h = homQpgEval k hi hi := by
    apply AlgHom.ext
    intro x
    rw [hom_qpg_eval_apply, hom_qpg_eval_apply, he]
  rw [hom_qsm_point k hj h, homQsmPoint, homQsmPoint, homQsmEval, hf]
  rfl

theorem hom_qsm_base_aux {A : Type u} [CommRing A] [Algebra k A]
    {X : Scheme.{u}} (f : Spec (.of A) ⟶ X) (g : X ⟶ Spec (.of k)) (a : A →ₐ[k] K)
    (h : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ f) ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  rw [Category.assoc, h, ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext a.commutes)

theorem hom_qsm_base (hi : HomQpgOn i p q) :
    homQsmPoint k hi ≫ homQpsStructure k =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
  hom_qsm_base_aux k (homQpsChart k i) (homQpsStructure k)
    (homQsmEval k hi) (hom_qps_chart_base k i)

end

/-! ### The canonical section and the affine sheaf map -/

abbrev HomQsmAnti (i : I₄) := HomQcsDual k (homQpgChart k i)

/-- The section of O(2D) obtained by including the square ideal. -/
def homQsmSquare (i : I₄) : HomQcsIdealDual (homQcsIdeal k i 2) :=
  (homQcsIdeal k i 2).subtype

/-- The corresponding regular anticanonical section. -/
def homQsmSigma (i : I₄) : HomQsmAnti k i := (homQcsAnti k i).symm (homQsmSquare k i)

theorem hom_qsm_square (i : I₄) :
    homQcsAnti k i (homQsmSigma k i) = homQsmSquare k i :=
  LinearEquiv.apply_symm_apply _ _

/-- Evaluate a morphism of affine sheaves on every regular section
coming from the specified element. -/
def HomQsmMaps {A M N : Type u} [CommRing A] [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (e : (ModuleCat.of A M).tilde ≅ (ModuleCat.of A N).tilde)
    (m : M) (n : N) : Prop :=
  ∀ U : TopologicalSpace.Opens (PrimeSpectrum.Top A),
    e.hom.val.app (Opposite.op U) (ModuleCat.Tilde.toOpen (ModuleCat.of A M) U m) =
    ModuleCat.Tilde.toOpen (ModuleCat.of A N) U n

theorem hom_qsm_maps {A : Type u} [CommRing A] [Algebra k A] {I : Ideal A}
    (e : HomQcsEquiv k I) (m : HomQcsDual k A) (n : HomQcsIdealDual I) (h : e m = n) :
    HomQsmMaps (homQcsSheafEquiv k e) m n := by
  subst n
  exact fun U => hom_qsm_section e U m

theorem hom_qsm_sheaf (i : I₄) :
    HomQsmMaps (homQcsAntiSheaf k i) (homQsmSigma k i) (homQsmSquare k i) :=
  hom_qsm_maps k (homQcsAnti k i) _ _ (hom_qsm_square k i)

theorem hom_qsm_regular (i : I₄) :
    homQsmSigma k i (homQcsFrame k i 1) =
      (homQcsEps (homQpgChart k i) i : homQpgChart k i) * homQscEq k i ^ 2 := by
  have h := hom_qcs_anti k i (homQsmSigma k i)
  rw [hom_qsm_square, homQsmSquare] at h
  change (homQcsIdealFrame k i 2 1).val = _ at h
  rw [hom_qcs_ideal_frame, one_mul] at h
  rw [h, ← mul_assoc, hom_qcs_eps, one_mul]

theorem hom_qsm_cancel {A : Type u} [CommRing A] (u : Aˣ) {a b : A} (h : a = u.val * b) :
    b ^ 2 = u.inv ^ 2 * a ^ 2 := by
  rw [← mul_pow, h, ← mul_assoc, Units.inv_val, one_mul]

theorem hom_qsm_regular_change (i j : I₄) :
    homQcsR k i j (homQsmSigma k j (homQcsFrame k j 1)) =
      (homQcsJac k i j).val * homQcsL k i j (homQsmSigma k i (homQcsFrame k i 1)) := by
  rw [hom_qcs_anti_change, hom_qsm_square, hom_qsm_square]
  change homQcsR k i j (homQcsIdealFrame k j 2 1).val =
    _ * homQcsL k i j (homQcsIdealFrame k i 2 1).val
  rw [hom_qcs_ideal_frame, hom_qcs_ideal_frame, one_mul, one_mul,
    map_pow, map_pow]
  exact hom_qsm_cancel _ (hom_qcs_cartier_change k i j)

/-! ### Transport of the max metric -/

section
variable {K : Type w} [Field K] [Algebra k K] {i j : I₄} {p q : Fin 2 → K}
    {α : K →*₀ ℝ}

/-- Isometry after extending both modules along the indicated point. -/
def HomQsmIsometry {A : Type u} [CommRing A] [Algebra k A] {I : Ideal A}
    (r : A →ₐ[k] K) (b : HomQcsLine k A) (c : HomQcsPrincipal I) (e : HomQcsEquiv k I)
    (m n : K → ℝ) : Prop :=
  letI := r.toRingHom.toAlgebra
  ∀ x : K ⊗[A] HomQcsDual k A, m (homQsmCoord K b x) =
    n (homQsmCoord K c (LinearEquiv.baseChange A K _ _ e x))

theorem hom_qsm_isometry_of_sign {A : Type u} [CommRing A] [Algebra k A] {I : Ideal A}
    (r : A →ₐ[k] K) (b : HomQcsLine k A) (c : HomQcsPrincipal I) (e : HomQcsEquiv k I)
    (h0 : ∀ x, 0 ≤ α x) (i : I₄) (p q : Fin 2 → K)
    (he : ∀ l, e l (c 1) = (homQcsEps A i).val * l (b 1)) :
    HomQsmIsometry k r b c e (homQcmAnti α i p q) (homQcmNorm α 2 i p q) := by
  letI := r.toRingHom.toAlgebra
  intro x
  have hs : algebraMap A K (homQcsEps A i).val = (homQccOrientation K i : K) :=
    hom_qsm_sign k r i
  rw [hom_qcm_isometry h0, hom_qsm_tensor K b c e _ he, hs, hom_qsm_sign_inv]

/-- The base change of the actual affine isomorphism is an isometry
for every vector in the fiber over each chart point. -/
theorem hom_qsm_isometry (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) :
    HomQsmIsometry k (homQsmEval k hi) (homQcsFrame k i) (homQcsIdealFrame k i 2)
      (homQcsAnti k i) (homQcmAnti α i p q) (homQcmNorm α 2 i p q) :=
  hom_qsm_isometry_of_sign k _ _ _ _ h0 i p q (hom_qcs_anti k i)

/-- Value on the ordered regular wedge. -/
def homQsmValue (hi : HomQpgOn i p q) (l : HomQsmAnti k i) : K :=
  homQsmEval k hi (l (homQcsFrame k i 1))

theorem hom_qsm_coeff (hi : HomQpgOn i p q) :
    homQsmValue k hi (homQsmSigma k i) = homQcmCoeff i p q := by
  rw [homQsmValue, hom_qsm_regular, map_mul, hom_qsm_sign, map_pow, hom_qsm_eq]
  rfl

theorem hom_qsm_change (hi : HomQpgOn i p q) (hj : HomQpgOn j p q)
    (a : HomQsmAnti k i) (b : HomQsmAnti k j)
    (h : homQcsR k i j (b (homQcsFrame k j 1)) =
      (homQcsJac k i j).val * homQcsL k i j (a (homQcsFrame k i 1))) :
    homQsmValue k hj b = homQcmJ i j p q * homQsmValue k hi a := by
  have h' := congrArg (homQpgEval k hi hj) h
  rw [map_mul, hom_qsm_jac] at h'
  exact h'

theorem hom_qsm_glue (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (hj : HomQpgOn j p q)
    (a : HomQsmAnti k i) (b : HomQsmAnti k j)
    (h : homQcsR k i j (b (homQcsFrame k j 1)) =
      (homQcsJac k i j).val * homQcsL k i j (a (homQcsFrame k i 1))) (z : K) :
    homQcmAnti α j p q (z * homQsmValue k hj b) =
      homQcmAnti α i p q (z * homQsmValue k hi a) := by
  rw [hom_qcm_anti_change h0 hi hj, hom_qsm_change k hi hj a b h,
    mul_assoc, mul_comm (homQcmJ i j p q), mul_inv_cancel_right₀ (hom_qcm_j_ne hi hj)]

def homQsmVector {A : Type u} [CommRing A] [Algebra k A] (r : A →ₐ[k] K)
    (b : HomQcsLine k A) (l : HomQcsDual k A) (z : K) : K :=
  letI := r.toRingHom.toAlgebra
  homQsmCoord K b (z ⊗ₜ[A] l)

theorem hom_qsm_vector {A : Type u} [CommRing A] [Algebra k A] (r : A →ₐ[k] K)
    (b : HomQcsLine k A) (l : HomQcsDual k A) (z : K) :
    homQsmVector k r b l z = z * r (l (b 1)) := by
  letI := r.toRingHom.toAlgebra
  exact hom_qsm_coord K b z l

/-- Norm of a multiple of the regular section, computed on the tensor fiber. -/
def homQsmNorm (α : K →*₀ ℝ) (hi : HomQpgOn i p q) (z : K) : ℝ :=
  homQcmAnti α i p q (homQsmVector k (homQsmEval k hi) (homQcsFrame k i) (homQsmSigma k i) z)

theorem hom_qsm_norm (α : K →*₀ ℝ) (hi : HomQpgOn i p q) (z : K) :
    homQsmNorm k α hi z = homQcmAnti α i p q (z * homQsmValue k hi (homQsmSigma k i)) := by
  rw [homQsmNorm, hom_qsm_vector, homQsmValue]

theorem hom_qsm_norm_glue (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j p q) (z : K) :
    homQsmNorm k α hj z = homQsmNorm k α hi z := by
  rw [hom_qsm_norm, hom_qsm_norm]
  exact hom_qsm_glue k h0 hi hj _ _ (hom_qsm_regular_change k i j) z

theorem hom_qsm_local (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (z : K) :
    homQsmNorm k α hi z =
      α z * (α (homQpgDet p q) / (homOhcMax α p * homOhcMax α q)) ^ 2 := by
  rw [hom_qsm_norm, hom_qsm_coeff, ← hom_qcm_diagonal α hi, ← hom_qcm_anti h0 i p q,
    homQcmAnti, homQcmAnti, map_mul, mul_assoc]

theorem hom_qsm_matrix (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q)
    (hd : homQpgDet p q ≠ 0) (z : K) :
    homQsmNorm k α hi z = homQcmSigma α (homQpgPoint p q hd) z := by
  rw [hom_qsm_norm, hom_qsm_coeff, hom_qcm_sigma h0 hi hd]

end

/-! ### The right action on the open orbit -/

section
open Matrix
open scoped RightActions
variable {K : Type w} [Field K] {i j : I₄} {p q : Fin 2 → K}

/-- The transformed rows give the action on the projection matrix. -/
theorem hom_qsm_action (g : SpecialLinearGroup (Fin 2) K)
    (hd : homQpgDet p q ≠ 0) (hd' : homQpgDet (p ᵥ* g.1) (q ᵥ* g.1) ≠ 0) :
    homQpgPoint p q hd <• g = homQpgPoint (p ᵥ* g.1) (q ᵥ* g.1) hd' := by
  let e := homQpgFirst p q hd
  let e' := homQpgSecond p q hd
  exact hom_qpg_point_eq (e := e <• g) (e' := e' <• g)
    (hom_qpg_flip_act (homQpgPoint p q hd) g).symm

def homQsmSlope (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K) (p : Fin 2 → K) : K :=
  (homQccSign K c : K) * (homQccSign K d : K) * (p c / (p ᵥ* g.1) d) ^ 2

theorem hom_qsm_minor (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K) :
    g.1 c d * g.1 (1-c) (1-d) - g.1 c (1-d) * g.1 (1-c) d =
      (homQccSign K c : K) * (homQccSign K d : K) := by
  have h := g.2
  rw [det_fin_two] at h
  fin_cases c <;> fin_cases d <;> norm_num [homQccSign] <;>
    first | linear_combination h | linear_combination -h

def homQsmLinear (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K) (x : K) :=
  g.1 c d + g.1 (1-c) d * x

def homQsmMobius (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K) (x : K) :=
  homQsmLinear c (1-d) g x / homQsmLinear c d g x

theorem hom_qsm_linear (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K)
    (hp : p c ≠ 0) :
    homQsmLinear c d g (p (1-c) / p c) = (p ᵥ* g.1) d / p c := by
  rw [homQsmLinear, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  field_simp
  fin_cases c <;> norm_num <;> ring

theorem hom_qsm_mobius (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K)
    (hp : p c ≠ 0) :
    homQsmMobius c d g (p (1-c) / p c) = (p ᵥ* g.1) (1-d) / (p ᵥ* g.1) d := by
  rw [homQsmMobius, hom_qsm_linear _ _ _ hp, hom_qsm_linear _ _ _ hp,
    div_div_div_cancel_right₀ hp]

/-- The product of the two projective slopes is the Jacobian in the
ordered differential frames. This computes each slope at a local point. -/
theorem hom_qsm_derivative {E : Type w} [NontriviallyNormedField E]
    (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) E) (r : Fin 2 → E)
    (hr : r c ≠ 0) (hg : (r ᵥ* g.1) d ≠ 0) :
    HasDerivAt (homQsmMobius c d g) (homQsmSlope c d g r) (r (1-c) / r c) := by
  let x := r (1-c) / r c
  have h (j : Fin 2) : HasDerivAt (homQsmLinear c j g) (g.1 (1-c) j) x := by
    simpa only [mul_one] using
      (((hasDerivAt_id' x).const_mul (g.1 (1-c) j)).const_add (g.1 c j))
  have hn : homQsmLinear c d g x ≠ 0 := (hom_qsm_linear _ _ _ hr).symm ▸ div_ne_zero hg hr
  have e : g.1 (1-c) (1-d) * homQsmLinear c d g x -
      homQsmLinear c (1-d) g x * g.1 (1-c) d =
      (homQccSign E c : E) * (homQccSign E d : E) := by
    rw [← hom_qsm_minor c d g, homQsmLinear, homQsmLinear]
    ring
  have H := (h (1-d)).div (h d) hn
  rw [e, show homQsmLinear c d g x = _ from hom_qsm_linear c d g hr,
    div_eq_mul_inv, ← inv_pow, inv_div] at H
  exact H

end

section
open Matrix
open scoped RightActions
variable {K : Type w} [Field K] {i j : I₄} {p q : Fin 2 → K}

/-- Forward multiplier on O(D), normalized by the source and target frames. -/
def homQsmFactor (i j : I₄) (g : SpecialLinearGroup (Fin 2) K) (p q : Fin 2 → K) : K :=
  p i.1 * q i.2 / ((p ᵥ* g.1) j.1 * (q ᵥ* g.1) j.2)

def homQsmJac (i j : I₄) (g : SpecialLinearGroup (Fin 2) K) (p q : Fin 2 → K) : K :=
  homQsmSlope i.1 j.1 g p * homQsmSlope i.2 j.2 g q

theorem hom_qsm_jac_action (i j : I₄) (g : SpecialLinearGroup (Fin 2) K)
    (p q : Fin 2 → K) :
    homQsmJac i j g p q = (homQccOrientation K i : K) * (homQccOrientation K j : K) *
      homQsmFactor i j g p q ^ 2 := by
  rw [homQsmJac, homQsmSlope, homQsmSlope, homQsmFactor, ← div_mul_div_comm, mul_pow,
    homQccOrientation, homQccOrientation, Units.val_mul, Units.val_mul]
  ac_rfl

/-- In the signed identification of fibers, the forward derivative
on the anticanonical line becomes the square of the diagonal action. -/
theorem hom_qsm_equivariant (i j : I₄) (g : SpecialLinearGroup (Fin 2) K)
    (p q : Fin 2 → K) (z : K) :
    (homQsmJac i j g p q * z) * (homQccOrientation K j : K)⁻¹ =
      homQsmFactor i j g p q ^ 2 * (z * (homQccOrientation K i : K)⁻¹) := by
  rw [hom_qsm_jac_action, hom_qsm_sign_inv K i]
  have he := (homQccOrientation K j).ne_zero
  field_simp
  ring

theorem hom_qsm_diagonal_action (g : SpecialLinearGroup (Fin 2) K)
    (hi : HomQpgOn i p q) (j : I₄) :
    homQcmLocal j (p ᵥ* g.1) (q ᵥ* g.1) = homQsmFactor i j g p q * homQcmLocal i p q := by
  rw [homQcmLocal, hom_qpg_det_act, homQsmFactor, homQcmLocal, mul_comm (_ / _) (_ / _),
    div_mul_div_cancel₀ (mul_ne_zero hi.1 hi.2)]

variable [Algebra k K]

/-- Every constant multiple of the regular section is invariant.
No assumption that an arbitrary group element is a metric isometry is made. -/
theorem hom_qsm_invariant (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (z : K) :
    z * homQsmValue k hj (homQsmSigma k j) =
      homQsmJac i j g p q * (z * homQsmValue k hi (homQsmSigma k i)) := by
  rw [hom_qsm_coeff, hom_qsm_coeff, homQcmCoeff, homQcmCoeff,
    hom_qsm_diagonal_action g hi, mul_pow, hom_qsm_jac_action]
  have e : (homQccOrientation K i : K) * (homQccOrientation K i : K) = 1 := hom_qcs_eps K i
  linear_combination -z * (homQccOrientation K j : K) * homQsmFactor i j g p q ^ 2 *
    homQcmLocal i p q ^ 2 * e

theorem hom_qsm_translated (g : SpecialLinearGroup (Fin 2) K)
    (hi : HomQpgOn i p q) (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (hd : homQpgDet p q ≠ 0) {α : K →*₀ ℝ} (h0 : ∀ x, 0 ≤ α x) (z : K) :
    homQcmAnti α j (p ᵥ* g.1) (q ᵥ* g.1)
      (homQsmJac i j g p q * (z * homQsmValue k hi (homQsmSigma k i))) =
      homQcmSigma α (homQpgPoint p q hd <• g) z := by
  have hd' : homQpgDet (p ᵥ* g.1) (q ᵥ* g.1) ≠ 0 := by rw [hom_qpg_det_act]; exact hd
  rw [← hom_qsm_invariant k g hi hj, ← hom_qsm_norm, hom_qsm_matrix k h0 hj hd',
    hom_qsm_action g hd hd']

end

section
open Matrix MulOpposite
open scoped RightActions
variable {K : Type w} [Field K] {i j : I₄} {p q : Fin 2 → K}

/-- The group identity acting from chart i to chart j gives precisely
the inverse frame transition for the diagonal and the signed Jacobian. -/
theorem hom_qsm_identity (i j : I₄) (p q : Fin 2 → K) :
    homQsmFactor i j 1 p q = (homQcmT i j p q)⁻¹ ∧
    homQsmJac i j 1 p q = homQcmJ i j p q := by
  have h : homQsmFactor i j 1 p q = (homQcmT i j p q)⁻¹ := by
    rw [homQsmFactor, SpecialLinearGroup.coe_one, vecMul_one, vecMul_one, homQcmT,
      div_mul_div_comm, inv_div]
  refine ⟨h, ?_⟩
  rw [hom_qsm_jac_action, h, inv_pow, homQcmJ, div_eq_mul_inv,
    hom_qsm_sign_inv, mul_comm (homQccOrientation K j : K)]

theorem hom_qsm_comp (i l : I₄) (g h : SpecialLinearGroup (Fin 2) K)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) :
    homQsmFactor i l (g * h) p q =
      homQsmFactor i j g p q * homQsmFactor j l h (p ᵥ* g.1) (q ᵥ* g.1) ∧
    homQsmJac i l (g * h) p q =
      homQsmJac i j g p q * homQsmJac j l h (p ᵥ* g.1) (q ᵥ* g.1) := by
  have hf : homQsmFactor i l (g * h) p q =
      homQsmFactor i j g p q * homQsmFactor j l h (p ᵥ* g.1) (q ᵥ* g.1) := by
    unfold homQsmFactor
    rw [div_mul_div_cancel₀ (mul_ne_zero hj.1 hj.2), vecMul_vecMul, vecMul_vecMul,
      SpecialLinearGroup.coe_mul]
  refine ⟨hf, ?_⟩
  rw [hom_qsm_jac_action, hom_qsm_jac_action, hom_qsm_jac_action, hf, mul_pow]
  have e : (homQccOrientation K j : K) * (homQccOrientation K j : K) = 1 := hom_qcs_eps K j
  conv_lhs =>
    rw [← one_mul ((homQccOrientation K i : K) * _ * _)]
    lhs
    rw [← e]
  ac_rfl

/-- The multiplier squared is the action on the actual quotient model
of nonzero vectors of O(2,2) over the open orbit. -/
theorem hom_qsm_twist (g : SpecialLinearGroup (Fin 2) K) (e e' : HomOhcLine K)
    (h : e'.pt = homQpgFlip e.pt) (hi : HomQpgOn i e.vec e'.vec)
    (hj : HomQpgOn j (op g • e).vec (op g • e').vec) :
    ∃ u : Kˣ, (u : K) = homQsmFactor i j g e.vec e'.vec ∧
      homQpgAct g (homQpgFrame 2 2 i e e' h hi) =
        homQpgScale (u ^ 2) (homQpgFrame 2 2 j (op g • e) (op g • e')
          ((congrArg (fun M => M <• g) h).trans (hom_qpg_flip_act _ g).symm) hj) := by
  refine ⟨(Units.mk0 _ hi.1 * Units.mk0 _ hi.2) / (Units.mk0 _ hj.1 * Units.mk0 _ hj.2),
    Units.val_div_eq_div_val _ _, ?_⟩
  refine Quotient.sound (s := homQpgSetoid 2 2 K) ⟨1, 1, (one_smul _ _).symm,
    (one_smul _ _).symm, ?_⟩
  change ((Units.mk0 _ hi.1 * Units.mk0 _ hi.2) / (Units.mk0 _ hj.1 * Units.mk0 _ hj.2)) ^ 2 *
    (Units.mk0 _ hj.1 ^ (2 : ℤ) * Units.mk0 _ hj.2 ^ (2 : ℤ)) =
      (1 : Kˣ) ^ (2 : ℤ) * 1 ^ (2 : ℤ) * (Units.mk0 _ hi.1 ^ (2 : ℤ) * Units.mk0 _ hi.2 ^ (2 : ℤ))
  simp only [div_pow, mul_pow, zpow_ofNat, div_mul_cancel, one_pow, one_mul]

end

/-! ### Charts of norm one -/

section
variable {K : Type w} [Field K] {α : K →*₀ ℝ}

/-- Pick a coordinate attaining the row maximum. -/
theorem hom_qsm_max (h0 : ∀ x, 0 ≤ α x) (p : Fin 2 → K) (hp : p ≠ 0) :
    ∃ c, p c ≠ 0 ∧ α (p c) = homOhcMax α p := by
  have h : ∃ c, α (p c) = homOhcMax α p := by
    rcases le_total (α (p 0)) (α (p 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm⟩
    · exact ⟨0, (max_eq_left h).symm⟩
  obtain ⟨c, hc⟩ := h
  exact ⟨c, (map_ne_zero α).mp (hc.trans_ne (hom_ohc_max_pos h0 hp).ne'), hc⟩

abbrev HomQsmRows (K : Type w) := (Fin 2 → K) × (Fin 2 → K) × I₄

def HomQsmPresents (α : K →*₀ ℝ) (M : HomOhcQuadric K) (x : HomQsmRows K) : Prop :=
  HomQpgOn x.2.2 x.1 x.2.1 ∧ α (x.1 x.2.2.1) = homOhcMax α x.1 ∧
  α (x.2.1 x.2.2.2) = homOhcMax α x.2.1 ∧
  ∃ hd, homQpgPoint x.1 x.2.1 hd = M

theorem hom_qsm_rows (h0 : ∀ x, 0 ≤ α x) (M : HomOhcQuadric K) :
    ∃ x, HomQsmPresents α M x := by
  obtain ⟨e, he⟩ := hom_ohc_line_frame M
  obtain ⟨e', he'⟩ := hom_ohc_line_frame (homQpgFlip e.pt)
  obtain ⟨c, hc, hcm⟩ := hom_qsm_max h0 e.vec e.ne
  obtain ⟨d, hd, hdm⟩ := hom_qsm_max h0 e'.vec e'.ne
  exact ⟨(e.vec, e'.vec, c, d), ⟨hc, hd⟩, hcm, hdm, hom_qpg_det_ne he',
    (hom_qpg_point_eq he').symm.trans he⟩

theorem hom_qsm_weight {M : HomOhcQuadric K} {x : HomQsmRows K} (h : HomQsmPresents α M x) :
    homQcmWeight α x.2.2 x.1 x.2.1 = 1 := by
  rw [homQcmWeight, map_mul, ← h.2.1, ← h.2.2.1]
  exact div_self (mul_ne_zero ((map_ne_zero α).mpr h.1.1) ((map_ne_zero α).mpr h.1.2))

theorem hom_qsm_integral_row (h0 : ∀ x, 0 ≤ α x) {p : Fin 2 → K}
    {c : Fin 2} (hc : p c ≠ 0) (hm : α (p c) = homOhcMax α p) (d : Fin 2) :
    α (p d / p c) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (lt_of_le_of_ne (h0 _) ((map_ne_zero α).mpr hc).symm), hm]
  exact hom_ohc_le_max p d

end

/-! ### Adelic height of the regular section -/

section
open Function Filter
variable {k : Type u} [Field k] {I : Type*} {K : I → Type w} [∀ v, Field (K v)]
    (Pl : HomOhcPlaces k K)

def homQsmPlace (c : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) : ℝ :=
  letI := (Pl.emb v).toAlgebra
  homQsmNorm k (Pl.abs v) (hom_qsm_rows (Pl.nonneg v) (y.1 v)).choose_spec.1 (Pl.emb v c)

theorem hom_qsm_place (c : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) :
    homQsmPlace Pl c y v = homQcmSigma (Pl.abs v) (y.1 v) (Pl.emb v c) := by
  letI := (Pl.emb v).toAlgebra
  have h := (hom_qsm_rows (Pl.nonneg v) (y.1 v)).choose_spec
  obtain ⟨hd, hm⟩ := h.2.2.2
  exact (hom_qsm_matrix k (Pl.nonneg v) h.1 hd (Pl.emb v c)).trans
    (congrArg (fun M => homQcmSigma (Pl.abs v) M (Pl.emb v c)) hm)

theorem hom_qsm_one (c : kˣ) (y : HomOhcAdelicQuadric Pl) :
    ∀ᶠ v in cofinite, homQsmPlace Pl c y v = 1 := by
  have hc : ∀ᶠ v in cofinite, Pl.abs v (Pl.emb v c) = 1 := Pl.finite c c.ne_zero
  filter_upwards [Pl.ultra, y.2, hc] with v hu hy he
  rw [hom_qsm_place, homQcmSigma, he, hom_ohc_matMax_one hu _ hy, one_pow, inv_one, one_mul]

theorem hom_qsm_finite (c : kˣ) (y : HomOhcAdelicQuadric Pl) :
    (support fun v => Real.log (homQsmPlace Pl c y v)).Finite := by
  simp only [hom_qsm_place]
  exact hom_qcm_finite Pl c y

def homQsmHeight (c : kˣ) (y : HomOhcAdelicQuadric Pl) : ℝ :=
  -∑ᶠ v, Real.log (homQsmPlace Pl c y v)

theorem hom_qsm_height (c : kˣ) (y : HomOhcAdelicQuadric Pl) :
    homQsmHeight Pl c y = 2 * homOhcQuadricBoundary Pl y () := by
  simp only [homQsmHeight, hom_qsm_place]
  exact hom_qcm_height Pl c y

/-- The multiplicative adelic height, with the product taken over all places. -/
theorem hom_qsm_product (c : kˣ) (y : HomOhcAdelicQuadric Pl) :
    HasProd (fun v => (homQsmPlace Pl c y v)⁻¹)
      (Real.exp (2 * homOhcQuadricBoundary Pl y ())) := by
  classical
  let f := fun v => Real.log (homQsmPlace Pl c y v)
  have hf : (Function.support f).Finite := hom_qsm_finite Pl c y
  have hs : HasSum f (∑ᶠ v, f v) := by
    rw [finsum_eq_sum_of_support_subset f (s := hf.toFinset) (fun _ h => hf.mem_toFinset.mpr h)]
    exact hasSum_sum_of_ne_finset_zero fun i hi =>
      not_ne_iff.mp (fun h => hi (hf.mem_toFinset.mpr h))
  rw [← hom_qsm_height Pl c y, homQsmHeight]
  refine hs.neg.rexp.congr_fun fun v => ?_
  simp only [Function.comp_apply, Pi.neg_apply, f, Real.exp_neg]
  have hp : 0 < homQsmPlace Pl c y v := by
    rw [hom_qsm_place, homQcmSigma]
    exact mul_pos (hom_ohc_abs_pos Pl v (Units.map (Pl.emb v).toMonoidHom c))
      (inv_pos.mpr (pow_pos (hom_ohc_matMax_pos (Pl.nonneg v) _) _))
  rw [Real.exp_log hp]

theorem hom_qsm_rescale (c d : kˣ) (y : HomOhcAdelicQuadric Pl) :
    homQsmHeight Pl c y = homQsmHeight Pl d y := by
  rw [hom_qsm_height, hom_qsm_height]

/-- Unit values of all the scaled section coefficients, and integral
normalized row coordinates, in every maximum chart at almost all places. -/
theorem hom_qsm_integral (c : kˣ) (y : HomOhcAdelicQuadric Pl) :
    ∀ᶠ v in cofinite, letI := (Pl.emb v).toAlgebra
    ∀ (x : HomQsmRows (K v)) (h : HomQsmPresents (Pl.abs v) (y.1 v) x),
      (∀ d, Pl.abs v (x.1 d / x.1 x.2.2.1) ≤ 1 ∧ Pl.abs v (x.2.1 d / x.2.1 x.2.2.2) ≤ 1) ∧
      Pl.abs v (Pl.emb v c * homQsmValue k h.1 (homQsmSigma k x.2.2)) = 1 := by
  filter_upwards [hom_qsm_one Pl c y] with v hv
  letI := (Pl.emb v).toAlgebra
  intro x h
  refine ⟨fun d => ⟨hom_qsm_integral_row (Pl.nonneg v) h.1.1 h.2.1 d,
    hom_qsm_integral_row (Pl.nonneg v) h.1.2 h.2.2.1 d⟩, ?_⟩
  obtain ⟨hd, hm⟩ := h.2.2.2
  rw [hom_qsm_place, ← hm, ← hom_qsm_matrix k (Pl.nonneg v) h.1 hd, hom_qsm_norm,
    homQcmAnti, homQcmTop, hom_qsm_weight h, map_one, one_pow, inv_one, one_mul, inv_one,
    mul_one] at hv
  exact hv

end

section
open Filter NumberField IsDedekindDomain
variable [NumberField k]

theorem hom_qsm_number_field (c : kˣ) (y : HomOhcAdelicQuadric (homOhcNumberField k)) :
    homQsmHeight (homOhcNumberField k) c y = 2 * homOhcQuadricBoundary (homOhcNumberField k) y () ∧
    homQsmHeight (homOhcNumberField k) c y = homQsmHeight (homOhcNumberField k) 1 y ∧
    ∀ᶠ v in cofinite, homQsmPlace (homOhcNumberField k) c y v = 1 :=
  ⟨hom_qsm_height _ c y, hom_qsm_rescale _ c 1 y, hom_qsm_one _ c y⟩

/-- At almost every finite place the two affine coordinates are integral
and the coefficient of the section is a unit in the local integer ring. -/
theorem hom_qsm_finite_place (c : kˣ) (y : HomOhcAdelicQuadric (homOhcNumberField k)) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite,
    letI := (homOhcEmb k (.inr v)).toAlgebra
    ∀ (x : HomQsmRows (HomOhcCompletion k (.inr v)))
      (h : HomQsmPresents (homOhcAbs k (.inr v)) (y.1 (.inr v)) x),
      (∀ d, x.1 d / x.1 x.2.2.1 ∈ v.adicCompletionIntegers k ∧
        x.2.1 d / x.2.1 x.2.2.2 ∈ v.adicCompletionIntegers k) ∧
      let a := homOhcEmb k (.inr v) c * homQsmValue k h.1 (homQsmSigma k x.2.2)
      a ≠ 0 ∧ a ∈ v.adicCompletionIntegers k ∧ a⁻¹ ∈ v.adicCompletionIntegers k := by
  have ht := (Sum.inr_injective (α := InfinitePlace k)
    (β := HeightOneSpectrum (𝓞 k))).tendsto_cofinite
  filter_upwards [ht.eventually (hom_qsm_integral (homOhcNumberField k) c y)] with v hv
  intro x h
  obtain ⟨hx, ha⟩ := hv x h
  have hm (t : v.adicCompletion k) (he : ‖t‖ ≤ 1) : t ∈ v.adicCompletionIntegers k :=
    (Valued.toNormedField.norm_le_one_iff (x := t)).mp he
  have hi (a : HomOhcCompletion k (.inr v)) (he : homOhcAbs k (.inr v) a ≤ 1) :
      a ∈ v.adicCompletionIntegers k :=
    hm a he
  refine ⟨fun d => ⟨hi _ (hx d).1, hi _ (hx d).2⟩, (map_ne_zero _).mp (ha.trans_ne one_ne_zero),
    hi _ ha.le, hi _ ?_⟩
  rw [map_inv₀]
  exact ((congrArg (fun x : ℝ => x⁻¹) ha).trans inv_one).le

end

end
end Manin
