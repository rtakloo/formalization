import Manin.HomQuadricProductSchemeIso
import Manin.HomQuadricCanonicalCover
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! On the four affine opens of the product, the dual of the regular determinant
module identifies with the dual of the square of the diagonal ideal. We give the
affine sheaf isomorphisms, the changes of regular frames, and the comparison with
the rational frames. The global descent comparison is separate. -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped KaehlerDifferential
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
variable (k : Type u) [Field k]

/-! ### Ordered bases of the regular differentials -/

section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The regular determinant module over a chart algebra. -/
abbrev HomQcsDet (A : Type u) [CommRing A] [Algebra k A] : Type u := ↥(⋀[A]^2 (Ω[A⁄k]))

def homQcsWedge (x y : A) : HomQcsDet k A :=
  exteriorPower.ιMulti A 2 ![KaehlerDifferential.D k A x, KaehlerDifferential.D k A y]

/-- A basis of two elements trivializes its exterior square, with the displayed order. -/
def homQcsTop {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis (Fin 2) R M) : R ≃ₗ[R] ⋀[R]^2 M := by
  let w := exteriorPower.ιMulti R 2 (M := M)
  let g := LinearMap.toSpanSingleton R _ (w b)
  let d := exteriorPower.alternatingMapLinearEquiv b.det
  refine LinearEquiv.ofLinear g d ?_ ?_
  · apply exteriorPower.linearMap_ext
    refine Basis.ext_alternating b fun v hv => ?_
    let σ : Equiv.Perm (Fin 2) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
    change ((g.comp d).compAlternatingMap w) (b ∘ σ) =
      (LinearMap.id.compAlternatingMap w) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [g, d, w, Basis.det_self]
  · ext
    simp [g, d, w, Basis.det_self]

theorem hom_qcs_top {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis (Fin 2) R M) : homQcsTop b 1 = exteriorPower.ιMulti R 2 b := by
  exact one_smul R _

/-- The chart basis is the polynomial differential basis transported through
the specified algebra equivalence, using localization at one. -/
theorem hom_qcs_basis_of_equiv (e : MvPolynomial (Fin 2) k ≃ₐ[k] A) :
    ∃ b : Basis (Fin 2) A (Ω[A⁄k]), ∀ a,
      b a = KaehlerDifferential.D k A (e (MvPolynomial.X a)) := by
  let P := MvPolynomial (Fin 2) k
  letI : Algebra P A := e.toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun t => (e.commutes t).symm
  haveI : IsLocalization.Away (1 : P) A := by
    refine IsLocalization.Away.mk _ (by rw [map_one]; exact isUnit_one) ?_ ?_
    · intro a
      exact ⟨0, e.symm a, by rw [pow_zero, mul_one]; exact (e.apply_symm_apply _).symm⟩
    · intro a b h
      exact ⟨0, by rw [e.injective h]⟩
  refine ⟨(KaehlerDifferential.mvPolynomialBasis k (Fin 2)).ofIsLocalizedModule A
    (Submonoid.powers (1 : P)) (KaehlerDifferential.map k k P A), ?_⟩
  intro a
  rw [Basis.ofIsLocalizedModule_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.map_D]
  rfl

/-- Restriction of a two-form along the given algebra map, induced by the map on Ω¹. -/
def homQcsRes (f : A →ₐ[k] B) (z : HomQcsDet k A) : HomQcsDet k B := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun t => (f.commutes t).symm
  let w := exteriorPower.ιMulti B 2 (M := Ω[B⁄k])
  let v : (Ω[B⁄k]) [⋀^Fin 2]→ₗ[A] HomQcsDet k B :=
    { toMultilinearMap := w.toMultilinearMap.restrictScalars A
      map_eq_zero_of_eq' := fun m _ _ h hij => w.map_eq_zero_of_eq m h hij }
  exact exteriorPower.alternatingMapLinearEquiv
    (v.compLinearMap (KaehlerDifferential.map k k A B)) z

theorem hom_qcs_res (f : A →ₐ[k] B) (x y : A) :
    homQcsRes k f (homQcsWedge k x y) = homQcsWedge k (f x) (f y) := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun t => (f.commutes t).symm
  rw [homQcsRes, homQcsWedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.ιMulti B 2 ((KaehlerDifferential.map k k A B) ∘
    ![KaehlerDifferential.D k A x, KaehlerDifferential.D k A y]) = _
  unfold homQcsWedge
  congr 1
  funext a
  fin_cases a <;> exact KaehlerDifferential.map_D k k A B _

end

theorem hom_qcs_basis (i : I₄) :
    ∃ b : Basis (Fin 2) (homQpgChart k i) (Ω[↥(homQpgChart k i)⁄k]),
      ⇑b = ![KaehlerDifferential.D k _ (homQscU k i),
        KaehlerDifferential.D k _ (homQscV k i)] := by
  obtain ⟨e, hu, hv⟩ := hom_qsc_polynomial k i
  obtain ⟨b, hb⟩ := hom_qcs_basis_of_equiv k e
  refine ⟨b, funext fun a => ?_⟩
  rw [hb]
  fin_cases a
  · exact congrArg (KaehlerDifferential.D k _) hu
  · exact congrArg (KaehlerDifferential.D k _) hv

abbrev HomQcsLine (A : Type u) [CommRing A] [Algebra k A] := A ≃ₗ[A] HomQcsDet k A

def homQcsFrame (i : I₄) : HomQcsLine k (homQpgChart k i) :=
  homQcsTop (hom_qcs_basis k i).choose

theorem hom_qcs_wedge_basis {A : Type u} [CommRing A] [Algebra k A] (x y : A)
    (b : Basis (Fin 2) A (Ω[A⁄k]))
    (h : ⇑b = ![KaehlerDifferential.D k A x, KaehlerDifferential.D k A y]) :
    homQcsTop b 1 = homQcsWedge k x y := by
  rw [hom_qcs_top, h]
  rfl

theorem hom_qcs_frame (i : I₄) :
    homQcsFrame k i 1 = homQcsWedge k (homQscU k i) (homQscV k i) :=
  hom_qcs_wedge_basis k _ _ _ (hom_qcs_basis k i).choose_spec

/-! ### Local generators of the powers of the actual diagonal ideal -/

/-- The equation of the diagonal pullback is regular on the whole chart. -/
theorem hom_qcs_nonzero (i : I₄) : homQscEq k i ≠ 0 := by
  intro h
  have hh : homQpgLocal k i = 0 := congrArg Subtype.val h
  exact (mul_ne_zero hom_qpg_diag_prime.ne_zero (homQpgMono k _).ne_zero) hh

abbrev homQcsPower {A : Type u} [CommRing A] (I : Ideal A) (n : ℕ) : Ideal A := I ^ n

abbrev homQcsIdeal (i : I₄) (n : ℕ) : Ideal (homQpgChart k i) :=
  homQcsPower (RingHom.ker (homQpsDiag k i)) n

theorem hom_qcs_ideal (i : I₄) (n : ℕ) :
    homQcsIdeal k i n = Ideal.span {homQscEq k i ^ n} := by
  rw [homQcsIdeal, hom_qps_diag_kernel]
  exact Ideal.span_singleton_pow _ _

abbrev HomQcsPrincipal {A : Type u} [CommRing A] (I : Ideal A) := A ≃ₗ[A] I

def homQcsPrincipal {A : Type u} [CommRing A] [IsDomain A] {x : A}
    (hx : x ≠ 0) {I : Ideal A} (hI : I = Ideal.span {x}) : HomQcsPrincipal I :=
  (LinearEquiv.toSpanNonzeroSingleton A A x hx).trans (LinearEquiv.ofEq _ _ hI.symm)

/-- Multiplication by the local equation to the indicated power. -/
def homQcsIdealFrame (i : I₄) (n : ℕ) : HomQcsPrincipal (homQcsIdeal k i n) :=
  homQcsPrincipal (pow_ne_zero n (hom_qcs_nonzero k i)) (hom_qcs_ideal k i n)

theorem hom_qcs_ideal_frame (i : I₄) (n : ℕ) (a : homQpgChart k i) :
    (homQcsIdealFrame k i n a).val = a * homQscEq k i ^ n := rfl

abbrev HomQcsIdealDual {A : Type u} [CommRing A] (I : Ideal A) := Dual A I

def homQcsInverse {A : Type u} [CommRing A] {I : Ideal A} (c : HomQcsPrincipal I) :
    HomQcsIdealDual I := c.symm.toLinearMap

/-- This functional is the local frame of O(nD). -/
def homQcsCartier (i : I₄) (n : ℕ) : HomQcsIdealDual (homQcsIdeal k i n) :=
  homQcsInverse (homQcsIdealFrame k i n)

theorem hom_qcs_cartier (i : I₄) (n : ℕ) (a : homQcsIdeal k i n) :
    homQcsCartier k i n a * homQscEq k i ^ n = a.val :=
  congrArg Subtype.val ((homQcsIdealFrame k i n).apply_symm_apply a)

theorem hom_qcs_dual_frame {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (b : R ≃ₗ[R] M) (l : Dual R M) : l = l (b 1) • b.symm.toLinearMap := by
  ext m
  obtain ⟨a, rfl⟩ := b.surjective m
  change l (b a) = l (b 1) * b.symm (b a)
  rw [LinearEquiv.symm_apply_apply, mul_comm]
  have h : l (b (a • (1 : R))) = a * l (b 1) := by rw [map_smul, map_smul, smul_eq_mul]
  simpa using h

def homQcsSign (R : Type u) [CommRing R] (c : Fin 2) : Rˣ :=
  if c = 0 then 1 else -1

def homQcsEps (R : Type u) [CommRing R] (i : I₄) : Rˣ :=
  homQcsSign R i.1 * homQcsSign R i.2

theorem hom_qcs_eps (R : Type u) [CommRing R] (i : I₄) :
    (homQcsEps R i : R) * (homQcsEps R i : R) = 1 := by
  rw [homQcsEps, Units.val_mul, mul_mul_mul_comm]
  unfold homQcsSign
  split_ifs <;> simp

/-! ### Changes of regular frames on the scheme intersections -/

section
variable {B : Type u} [CommRing B] [Algebra k B]

theorem hom_qcs_inverse_derivative {x y : B} (h : x * y = 1) :
    KaehlerDifferential.D k B y = -(y ^ 2) • KaehlerDifferential.D k B x := by
  have e := (KaehlerDifferential.D k B).leibniz x y
  rw [h, Derivation.map_one_eq_zero] at e
  have e' := congrArg (y • ·) e
  dsimp only at e'
  rw [smul_zero, smul_add, smul_smul, mul_comm y x, h, one_smul, smul_smul, ← pow_two] at e'
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left e'.symm

theorem hom_qcs_derivative (c d : Fin 2) {x y : B}
    (h : if c = d then x = y else x * y = 1) :
    KaehlerDifferential.D k B y =
      ((homQcsSign B c : B) * (homQcsSign B d : B) *
        (if d = c then 1 else y) ^ 2) • KaehlerDifferential.D k B x := by
  fin_cases c <;> fin_cases d <;> simp [homQcsSign] at h ⊢
  · rw [h]
  · simpa only [neg_smul] using hom_qcs_inverse_derivative k h
  · simpa only [neg_smul] using hom_qcs_inverse_derivative k h
  · rw [h]

theorem hom_qcs_wedge_smul {x y z w : B} (r s : B)
    (hx : KaehlerDifferential.D k B z = r • KaehlerDifferential.D k B x)
    (hy : KaehlerDifferential.D k B w = s • KaehlerDifferential.D k B y) :
    homQcsWedge k z w = (r * s) • homQcsWedge k x y := by
  have h := (exteriorPower.ιMulti B 2).toMultilinearMap.map_smul_univ
    ![r, s] ![KaehlerDifferential.D k B x, KaehlerDifferential.D k B y]
  rw [Fin.prod_univ_two] at h
  unfold homQcsWedge
  refine Eq.trans (congrArg (exteriorPower.ιMulti B 2) ?_) h
  funext a
  fin_cases a
  · exact hx
  · exact hy

end

abbrev homQcsL (i j : I₄) : homQpgChart k i →ₐ[k] homQpgOverlap k i j :=
  Subalgebra.inclusion (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)

abbrev homQcsR (i j : I₄) : homQpgChart k j →ₐ[k] homQpgOverlap k i j :=
  Subalgebra.inclusion (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)

/-- Two inverse elements in an ambient ring give a unit wherever both are regular. -/
def homQcsPairUnit {T : Type u} [CommRing T] [Algebra k T] {A B C : Subalgebra k T}
    (h : A ≤ C) (g : B ≤ C) (x : A) (y : B) (hxy : x.val * y.val = 1) : Cˣ :=
  ⟨Subalgebra.inclusion h x, Subalgebra.inclusion g y, Subtype.ext hxy,
    Subtype.ext ((mul_comm _ _).trans hxy)⟩

theorem hom_qcs_pair_eq {T : Type u} [CommRing T] [Algebra k T] {A B C : Subalgebra k T}
    (h : A ≤ C) (g : B ≤ C) (x : A) (y : B) (z : A) (he : x.val = z.val * y.val) :
    Subalgebra.inclusion h x = Subalgebra.inclusion h z * Subalgebra.inclusion g y :=
  Subtype.ext he

abbrev HomQcsUnits (B : Type u) [CommRing B] := Bˣ

/-- From frame i to frame j the multiplier of O(D) is fᵢ/fⱼ. -/
def homQcsUnit (i j : I₄) : HomQcsUnits (homQpgOverlap k i j) :=
  homQcsPairUnit k (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)
    (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)
    (homQscDen k i j) (homQscDen k j i) (hom_qsc_inv k i j)

theorem hom_qcs_cartier_change (i j : I₄) :
    homQcsL k i j (homQscEq k i) =
      (homQcsUnit k i j).val * homQcsR k i j (homQscEq k j) :=
  hom_qcs_pair_eq k (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)
    (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)
    (homQscEq k i) (homQscEq k j) (homQscDen k i j) (hom_qsc_restrict_equation k i j)

def homQcsSigned {B : Type u} [CommRing B] (i j : I₄) (d : Bˣ) : Bˣ :=
  homQcsEps B i * homQcsEps B j * (d⁻¹ ^ 2)

/-- The actual unit multiplying the old ordered wedge to obtain the new one. -/
def homQcsJac (i j : I₄) : HomQcsUnits (homQpgOverlap k i j) :=
  homQcsSigned i j (homQcsUnit k i j)

def homQcsScale {A : Type u} [CommRing A] [Algebra k A] (a : A) (w : HomQcsDet k A) :
    HomQcsDet k A := a • w

theorem hom_qcs_two_coordinates {A : Type u} [CommRing A] [Algebra k A]
    (i j : I₄) {x y z w : A}
    (hx : if i.1 = j.1 then x = z else x * z = 1)
    (hy : if i.2 = j.2 then y = w else y * w = 1) :
    homQcsWedge k z w = homQcsScale k
      ((homQcsEps A i : A) * (homQcsEps A j : A) *
        ((if j.1 = i.1 then 1 else z) * (if j.2 = i.2 then 1 else w)) ^ 2)
      (homQcsWedge k x y) := by
  unfold homQcsScale
  rw [hom_qcs_wedge_smul k _ _ (hom_qcs_derivative k i.1 j.1 hx)
    (hom_qcs_derivative k i.2 j.2 hy)]
  congr 1
  simp only [homQcsEps, Units.val_mul, mul_pow]
  ac_rfl

theorem hom_qcs_jac_val (i j : I₄) :
    (homQcsJac k i j).val =
      (homQcsEps (homQpgOverlap k i j) i).val * (homQcsEps (homQpgOverlap k i j) j).val *
        (homQcsR k i j (homQscDen k j i)) ^ 2 := rfl

theorem hom_qcs_regular_change (i j : I₄) :
    homQcsRes k (homQcsR k i j) (homQcsFrame k j 1) =
      homQcsScale k (homQcsJac k i j).val
        (homQcsRes k (homQcsL k i j) (homQcsFrame k i 1)) := by
  rw [hom_qcs_frame, hom_qcs_frame, hom_qcs_res, hom_qcs_res, hom_qcs_jac_val,
    homQscDen, map_mul, apply_ite (homQcsR k i j), apply_ite (homQcsR k i j), map_one]
  exact hom_qcs_two_coordinates k i j (hom_qsc_transition k i j).1
    (hom_qsc_transition k i j).2

/-- On a localization the images of the two regular differentials are again a basis.
Hence the restricted wedge is a frame of the determinant over the new ring. -/
theorem hom_qcs_local_frame {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (s : A)
    (hs : letI := f.toRingHom.toAlgebra; IsLocalization.Away s B)
    (x y : A) (b : Basis (Fin 2) A (Ω[A⁄k]))
    (hb : ⇑b = ![KaehlerDifferential.D k A x, KaehlerDifferential.D k A y]) :
    ∃ c : HomQcsLine k B, c 1 = homQcsWedge k (f x) (f y) := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun t => (f.commutes t).symm
  haveI : IsLocalization.Away s B := hs
  let d := b.ofIsLocalizedModule B (Submonoid.powers s) (KaehlerDifferential.map k k A B)
  refine ⟨homQcsTop d, hom_qcs_wedge_basis k _ _ _ ?_⟩
  funext a
  rw [show d a = KaehlerDifferential.map k k A B (b a) from
    Basis.ofIsLocalizedModule_apply _ _ _ _ _, hb]
  fin_cases a <;> exact KaehlerDifferential.map_D k k A B _

theorem hom_qcs_overlap_frame (i j : I₄) :
    ∃ c : HomQcsLine k (homQpgOverlap k i j),
      c 1 = homQcsRes k (homQcsL k i j) (homQcsFrame k i 1) := by
  rw [hom_qcs_frame, hom_qcs_res]
  exact hom_qcs_local_frame k _ (homQscDen k i j)
    (hom_qsc_localization (homQpgChart k i) i j le_rfl) _ _ _ (hom_qcs_basis k i).choose_spec

/-! ### Isomorphisms of the associated sheaves on an affine scheme -/

section
open TopologicalSpace Opposite
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

def homQcsSection (f : M →ₗ[R] N) (U : (Opens (PrimeSpectrum.Top R))ᵒᵖ) :
    (ModuleCat.of R M).tildeInType.val.obj U →ₗ[(Spec (.of R)).ringCatSheaf.val.obj U]
      (ModuleCat.of R N).tildeInType.val.obj U where
  toFun s := by
    refine ⟨fun p => LocalizedModule.map p.1.asIdeal.primeCompl f (s.1 p), ?_⟩
    intro x
    obtain ⟨V, hx, i, m, r, hr⟩ := s.2 x
    refine ⟨V, hx, i, f m, r, fun p => ⟨(hr p).1, ?_⟩⟩
    exact (map_smul (IsLocalizedModule.map _ (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl M)
      (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl N) f) r (s.1 (i p))).symm.trans
        ((congrArg (IsLocalizedModule.map _ (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl M)
          (LocalizedModule.mkLinearMap p.1.asIdeal.primeCompl N) f) (hr p).2).trans
            (IsLocalizedModule.map_apply _ _ _ _ _))
  map_add' s t := Subtype.ext (funext fun p =>
    map_add (LocalizedModule.map p.1.asIdeal.primeCompl f) (s.1 p) (t.1 p))
  map_smul' r s := Subtype.ext (funext fun p =>
    map_smul (LocalizedModule.map p.1.asIdeal.primeCompl f) (r.1 p) (s.1 p))

theorem hom_qcs_section_inv (e : M ≃ₗ[R] N) (U : (Opens (PrimeSpectrum.Top R))ᵒᵖ) :
    (homQcsSection e.symm.toLinearMap U).comp (homQcsSection e.toLinearMap U) = LinearMap.id := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext p
  let S := p.1.asIdeal.primeCompl
  exact (IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S M)
    (LocalizedModule.mkLinearMap S N) (Localization S) e).symm_apply_apply (s.1 p)

/-- Applying an affine module isomorphism to fractions defines an isomorphism of
sheaves of modules on Spec R, with all restrictions inside this affine checked. -/
def homQcsTilde (e : M ≃ₗ[R] N) :
    (ModuleCat.of R M).tilde ≅ (ModuleCat.of R N).tilde := by
  let a : (ModuleCat.of R M).tilde.val ≅ (ModuleCat.of R N).tilde.val :=
    PresheafOfModules.isoMk (fun U =>
      (LinearEquiv.ofLinear (homQcsSection e.toLinearMap U) (homQcsSection e.symm.toLinearMap U)
        (hom_qcs_section_inv e.symm U) (hom_qcs_section_inv e U)).toModuleIso)
      (by intros; rfl)
  exact ⟨⟨a.hom⟩, ⟨a.inv⟩, SheafOfModules.hom_ext a.hom_inv_id,
    SheafOfModules.hom_ext a.inv_hom_id⟩

end

/-! ### The local anticanonical isomorphisms -/

section
variable {A : Type u} [CommRing A] [Algebra k A] {I : Ideal A}

abbrev HomQcsDual (A : Type u) [CommRing A] [Algebra k A] := Dual A (HomQcsDet k A)

abbrev HomQcsEquiv {A : Type u} [CommRing A] [Algebra k A] (I : Ideal A) :=
  HomQcsDual k A ≃ₗ[A] HomQcsIdealDual I

def homQcsEquiv (s : Aˣ) (b : HomQcsLine k A) (c : HomQcsPrincipal I) : HomQcsEquiv k I :=
  (c.symm.trans ((LinearEquiv.smulOfUnit s).trans b)).dualMap

theorem hom_qcs_equiv (s : Aˣ) (b : HomQcsLine k A) (c : HomQcsPrincipal I)
    (l : HomQcsDual k A) :
    homQcsEquiv k s b c l (c 1) = (s : A) * l (b 1) := by
  rw [homQcsEquiv, LinearEquiv.dualMap_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  change l (b ((s : A) • (1 : A))) = _
  rw [map_smul, map_smul, smul_eq_mul]

abbrev homQcsSource (A : Type u) [CommRing A] [Algebra k A] :=
  (ModuleCat.of A (HomQcsDual k A)).tilde

abbrev homQcsTarget {A : Type u} [CommRing A] (I : Ideal A) :=
  (ModuleCat.of A (HomQcsIdealDual I)).tilde

def homQcsSheafEquiv (e : HomQcsEquiv k I) : homQcsSource k A ≅ homQcsTarget I :=
  homQcsTilde e

end

/-- A functional on regular two-forms is sent to the functional on I²
determined by μ(fᵢ²) = εᵢ λ(duᵢ ∧ dvᵢ). -/
def homQcsAnti (i : I₄) : HomQcsEquiv k (homQcsIdeal k i 2) :=
  homQcsEquiv k (homQcsEps _ i) (homQcsFrame k i) (homQcsIdealFrame k i 2)

theorem hom_qcs_anti (i : I₄) (l : HomQcsDual k (homQpgChart k i)) :
    homQcsAnti k i l (homQcsIdealFrame k i 2 1) =
      (homQcsEps (homQpgChart k i) i : homQpgChart k i) * l (homQcsFrame k i 1) :=
  hom_qcs_equiv k _ _ _ l

def homQcsAntiSheaf (i : I₄) :
    homQcsSource k (homQpgChart k i) ≅ homQcsTarget (homQcsIdeal k i 2) :=
  homQcsSheafEquiv k (homQcsAnti k i)

/-! ### Compatibility of the affine maps on every pair of charts -/

theorem hom_qcs_eps_map {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (i : I₄) :
    f (homQcsEps A i : A) = (homQcsEps B i : B) := by
  unfold homQcsEps homQcsSign
  split_ifs <;> simp

theorem hom_qcs_compare {B : Type u} [CommRing B] (i j : I₄) (u : Bˣ) (a b : B) :
    b = ((homQcsEps B i * homQcsEps B j * (u⁻¹ ^ 2) : Bˣ) : B) * a ↔
      (homQcsEps B j : B) * b = ((u⁻¹ : Bˣ) : B) ^ 2 * ((homQcsEps B i : B) * a) := by
  have t : (homQcsEps B j : B) * (((homQcsEps B i * homQcsEps B j * (u⁻¹ ^ 2) : Bˣ) : B) * a) =
      ((u⁻¹ : Bˣ) : B) ^ 2 * ((homQcsEps B i : B) * a) := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    calc
      _ = ((homQcsEps B j : B) * (homQcsEps B j : B)) *
          (((u⁻¹ : Bˣ) : B) ^ 2 * ((homQcsEps B i : B) * a)) := by ac_rfl
      _ = _ := by rw [hom_qcs_eps, one_mul]
  rw [← t]
  exact (homQcsEps B j).isUnit.mul_right_inj.symm

/-- Coordinates of a functional use the value on the ordered wedge.
Agreement as anticanonical sections is equivalent to agreement of the
images as functionals on the square of the diagonal ideal. -/
theorem hom_qcs_anti_change (i j : I₄) (a : HomQcsDual k (homQpgChart k i))
    (b : HomQcsDual k (homQpgChart k j)) :
    homQcsR k i j (b (homQcsFrame k j 1)) =
      (homQcsJac k i j).val * homQcsL k i j (a (homQcsFrame k i 1)) ↔
    homQcsR k i j (homQcsAnti k j b (homQcsIdealFrame k j 2 1)) =
      (homQcsUnit k i j).inv ^ 2 *
        homQcsL k i j (homQcsAnti k i a (homQcsIdealFrame k i 2 1)) := by
  rw [hom_qcs_anti, hom_qcs_anti, map_mul, map_mul, hom_qcs_eps_map, hom_qcs_eps_map]
  exact hom_qcs_compare i j (homQcsUnit k i j) _ _

/-! ### Equality of the two induced affine sheaf maps on an intersection -/

section
variable {A : Type u} [CommRing A] [Algebra k A]

/-- On one affine scheme the two sets of frames yield the same sheaf map. -/
theorem hom_qcs_sheaf_eq {I : Ideal A} (i j : I₄) (u : Aˣ) (p q : HomQcsLine k A)
    (c d : HomQcsPrincipal I)
    (hp : q 1 = homQcsScale k (homQcsSigned i j u).val (p 1))
    (hc : d 1 = u.inv ^ 2 • c 1) :
    homQcsSheafEquiv k (homQcsEquiv k (homQcsEps A i) p c) =
      homQcsSheafEquiv k (homQcsEquiv k (homQcsEps A j) q d) := by
  apply congrArg (homQcsSheafEquiv k)
  apply LinearEquiv.ext
  intro l
  suffices h : homQcsEquiv k (homQcsEps A i) p c l (d 1) =
      homQcsEquiv k (homQcsEps A j) q d l (d 1) by
    exact (hom_qcs_dual_frame d _).trans
      ((congrArg (· • d.symm.toLinearMap) h).trans (hom_qcs_dual_frame d _).symm)
  rw [hom_qcs_equiv k _ q, hc, map_smul, smul_eq_mul, hom_qcs_equiv]
  apply ((hom_qcs_compare i j u _ _).mp _).symm
  rw [hp, homQcsScale, map_smul, smul_eq_mul]
  rfl

/-- On the intersection, both ordered wedges and both squared equations
trivialize the same two modules and give equal affine sheaf isomorphisms. -/
def HomQcsCommon (i j : I₄) (a b : A) (x y : HomQcsDet k A) : Prop :=
  let I : Ideal A := Ideal.span {a ^ 2}
  ∃ (p q : HomQcsLine k A) (c d : HomQcsPrincipal I),
    p 1 = x ∧ q 1 = y ∧ (c 1).val = a ^ 2 ∧ (d 1).val = b ^ 2 ∧
      homQcsSheafEquiv k (homQcsEquiv k (homQcsEps A i) p c) =
        homQcsSheafEquiv k (homQcsEquiv k (homQcsEps A j) q d)

theorem hom_qcs_common [IsDomain A] (i j : I₄) (u : Aˣ)
    {a b : A} {x y : HomQcsDet k A} (ha : a ≠ 0) (hu : a = u.val * b)
    (hx : ∃ p : HomQcsLine k A, p 1 = x)
    (hy : y = homQcsScale k (homQcsSigned i j u).val x) : HomQcsCommon k i j a b x y := by
  obtain ⟨p, rfl⟩ := hx
  let I : Ideal A := Ideal.span {a ^ 2}
  let c : HomQcsPrincipal I := homQcsPrincipal (pow_ne_zero 2 ha) rfl
  have hc : (c 1).val = a ^ 2 := one_mul _
  let q : HomQcsLine k A := p.trans (LinearEquiv.smulOfUnit (homQcsSigned i j u))
  let d : HomQcsPrincipal I := c.trans (LinearEquiv.smulOfUnit (u⁻¹ ^ 2))
  have hd : d 1 = u.inv ^ 2 • c 1 := rfl
  refine ⟨p, q, c, d, rfl, hy.symm, hc, ?_, hom_qcs_sheaf_eq k i j u p q c d rfl hd⟩
  rw [hd]
  change u.inv ^ 2 * (c 1).val = _
  rw [hc, ← mul_pow, hu, ← mul_assoc, u.inv_val, one_mul]

end

theorem hom_qcs_overlap_sheaf (i j : I₄) :
    HomQcsCommon k i j (homQcsL k i j (homQscEq k i)) (homQcsR k i j (homQscEq k j))
      (homQcsRes k (homQcsL k i j) (homQcsFrame k i 1))
      (homQcsRes k (homQcsR k i j) (homQcsFrame k j 1)) :=
  hom_qcs_common k i j (homQcsUnit k i j)
    ((map_ne_zero_iff _ (Subalgebra.inclusion_injective _)).mpr (hom_qcs_nonzero k i))
    (hom_qcs_cartier_change k i j) (hom_qcs_overlap_frame k i j) (hom_qcs_regular_change k i j)

/-! ### Comparison in the common function field -/

section
variable (F : Type u) [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

def homQcsRat (i : I₄) : homQpgChart k i →ₐ[k] F :=
  ((homQpgX4 k F).ring i i).val.comp (homQscChartIso k F i).toAlgHom

theorem hom_qcs_rational_frame (i : I₄) :
    homQcsRes k (homQcsRat k F i) (homQcsFrame k i 1) = homQccForm k F i := by
  rw [hom_qcs_frame, hom_qcs_res]
  rfl

/-- The Cartier functional on the actual diagonal ideal is multiplication
by the reciprocal local equation in the rational trivialization. -/
theorem hom_qcs_rational_cartier (i : I₄) (n : ℕ) (a : homQcsIdeal k i n) :
    homQcsRat k F i (homQcsCartier k i n a) =
      homQcsRat k F i a.val * ((homQpgLocalF k F i : F)⁻¹) ^ n := by
  have he : homQcsRat k F i (homQscEq k i) = (homQpgLocalF k F i : F) :=
    hom_qsc_model_equation k F i
  have ha := congrArg (homQcsRat k F i) (hom_qcs_cartier k i n a)
  rw [map_mul, map_pow, he] at ha
  rw [← ha, mul_assoc, ← mul_pow, mul_inv_cancel₀ (homQpgLocalF k F i).ne_zero,
    one_pow, mul_one]

end

end
end Manin
