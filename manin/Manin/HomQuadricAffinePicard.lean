import Manin.HomQuadricGlobalPicard
import Manin.HomQuadricGlobalCanonical

/-!
# Rank-one sheaves on the split quadric

We clear denominators on a finite principal cover, produce a dual basis for
the module of sections and restrict any global basis to every subopen.
The polynomial charts of #69 therefore satisfy both conditions in #77.
We compare with the associated sheaf of these sections and prove that
the group law on all isomorphism classes is given by sheaf tensor product.
-/

/-! ## A finite principal cover of an integral affine -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2
variable {X : Scheme.{u}} {W U V T : X.Opens} {M : X.Modules}

abbrev HomQapSec (M : X.Modules) (W : X.Opens) := ↥(M.val.obj (op W))
abbrev HomQapFrame (M : X.Modules) (W : X.Opens) := HomQgpFrame (fun _ => W) M

def homQapFrame (A : HomQapFrame M W) (h : V ≤ W) : HomQapFrame M V where
  coord i T ht := A.coord i T (ht.trans h)
  natural i _ _ ht e s := A.natural i _ _ (ht.trans h) e s

def homQapEval (A : HomQapFrame M W) (h : V ≤ W) :
    HomQapSec M V ≃ₗ[HomQgpR V] HomQgpR V := A.coord (0, 0) V h

theorem hom_qap_eval (A : HomQapFrame M W) (h : V ≤ W) (e : T ≤ V) (s : HomQapSec M V) :
    homQapEval A (e.trans h) (homQgpMap M e s) = homQgpRes e (homQapEval A h s) :=
  hom_qgp_nat A (0, 0) h e s

theorem hom_qap_smul (M : X.Modules) (h : V ≤ W) (r : HomQgpR W) (s : HomQapSec M W) :
    homQgpMap M h (r • s) = homQgpRes h r • homQgpMap M h s :=
  M.val.map_smul (homOfLE h).op r s

theorem hom_qap_add (M : X.Modules) (h : V ≤ W) (r s : HomQapSec M W) :
    homQgpMap M h (r + s) = homQgpMap M h r + homQgpMap M h s :=
  map_add (M.val.map (homOfLE h).op).hom r s

/-- A finite principal cover by nonempty trivializing opens. -/
structure HomQapCover (M : X.Modules) (W : X.Opens) where
  ι : Type u
  finite : Fintype ι
  f : ι → HomQgpR W
  ne : ∀ i, f i ≠ 0
  frame : ∀ i, HomQapFrame M (X.basicOpen (f i))
  cover : W ≤ ⨆ i, X.basicOpen (f i)

theorem hom_qap_cover (hW : IsAffineOpen W) (hM : HomQgpRankOne M) :
    Nonempty (HomQapCover M W) := by
  classical
  have aux (x : W) : ∃ f : HomQgpR W, f ≠ 0 ∧ x.val ∈ X.basicOpen f ∧
      Nonempty (HomQapFrame M (X.basicOpen f)) := by
    obtain ⟨V,hx,⟨a⟩⟩ := hM x.val
    obtain ⟨f,h,hf⟩ := hW.exists_basicOpen_le (V := V) ⟨x.val,hx⟩ x.property
    refine ⟨f,?_,hf,⟨homQapFrame a h⟩⟩
    rintro rfl
    rw [Scheme.basicOpen_zero] at hf
    exact hf
  choose f hf hx a using aux
  obtain ⟨s,hs⟩ := hW.isCompact.elim_finite_subcover
    (fun x => (X.basicOpen (f x) : Set X)) (fun x => (X.basicOpen (f x)).isOpen)
    (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  refine ⟨⟨↥s, inferInstance, fun i => f i.val, fun i => hf i.val, fun i => (a i.val).some, ?_⟩⟩
  intro x h
  obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp (hs h)
  exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx'⟩

theorem hom_qap_inj [IsDomain (HomQgpR W)] (hW : IsAffineOpen W) {f : HomQgpR W}
    (hf : f ≠ 0) (h : V ≤ W) (he : V = X.basicOpen f) :
    Function.Injective (homQgpRes h) := by
  subst V
  letI := hW.isLocalization_basicOpen f
  exact IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

theorem hom_qap_sub [IsDomain (HomQgpR W)] (hW : IsAffineOpen W) {g : HomQgpR W}
    (hg : g ≠ 0) (he : V = X.basicOpen g) :
    IsDomain (HomQgpR V) := by
  subst V
  letI := hW.isLocalization_basicOpen g
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hg)

theorem hom_qap_inf [IsDomain (HomQgpR W)] (hW : IsAffineOpen W) {f g : HomQgpR W}
    (hf : f ≠ 0) (hg : g ≠ 0) (he : V = X.basicOpen g) :
    Function.Injective (homQgpRes (show V ⊓ X.basicOpen f ≤ V from inf_le_left)) := by
  subst V
  letI := hom_qap_sub hW hg rfl
  have e : homQgpRes (X.basicOpen_le g) f ≠ 0 :=
    (map_ne_zero_iff _ (hom_qap_inj hW hg _ rfl)).mpr hf
  exact hom_qap_inj (hW.basicOpen g) e _ (X.basicOpen_res f (homOfLE (X.basicOpen_le g)).op).symm

/-- A coefficient on the part of an affine open where f is invertible
extends over that open after multiplying by a sufficiently high power. -/
theorem hom_qap_clear (f : HomQgpR W) (hv : V ≤ W) (hV : IsAffineOpen V)
    (s : HomQgpR (V ⊓ X.basicOpen f)) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ r : HomQgpR V,
      homQgpRes inf_le_left r = homQgpRes (inf_le_left.trans hv) (f ^ n) * s := by
  let g := homQgpRes hv f
  let h : V ⊓ X.basicOpen f ≤ V := inf_le_left
  letI := (homQgpRes h).toAlgebra
  letI := hV.isLocalization_of_eq_basicOpen g (homOfLE h)
    (X.basicOpen_res f (homOfLE hv).op).symm
  obtain ⟨m,r,hr⟩ := IsLocalization.Away.surj g s
  change s * homQgpRes h (homQgpRes hv f) ^ m = homQgpRes h r at hr
  rw [hom_qgp_trans] at hr
  refine ⟨m,fun n hn => ?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨r * homQgpRes hv (f ^ l),?_⟩
  change homQgpRes h _ = _
  rw [map_mul, ← hr, hom_qgp_trans, map_pow, map_pow, pow_add]
  ac_rfl

end
end Manin

/-! ## Extending sections by gluing on this cover -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2
variable {X : Scheme.{u}} {W U V T : X.Opens} {M : X.Modules}

open Filter
variable [IsDomain (HomQgpR W)] (hW : IsAffineOpen W) (c : HomQapCover M W)
    {f : HomQgpR W} (hf : f ≠ 0)

theorem hom_qap_local_inj (h : T ≤ V) (A : HomQapFrame M V)
    (hres : Function.Injective (homQgpRes h)) :
    Function.Injective (homQgpMap M h) := by
  intro a b e
  apply (homQapEval A le_rfl).injective
  apply hres
  rw [← hom_qap_eval, ← hom_qap_eval, e]

include hW hf c in
theorem hom_qap_minj : Function.Injective (homQgpMap M (X.basicOpen_le f)) := by
  intro a b e
  refine (homQgpAb M).eq_of_locally_eq' (fun i => X.basicOpen (c.f i)) W
    (fun i => homOfLE (X.basicOpen_le (c.f i))) c.cover a b ?_
  intro i
  apply hom_qap_local_inj _ (c.frame i) (hom_qap_inf hW hf (c.ne i) rfl)
  change homQgpMap M _ (homQgpMap M _ a) = homQgpMap M _ (homQgpMap M _ b)
  have e' := congrArg (homQgpMap M
    (show X.basicOpen (c.f i) ⊓ X.basicOpen f ≤ X.basicOpen f from inf_le_right)) e
  simp only [hom_qgp_comp] at e' ⊢
  exact e'

include hW hf c in
theorem hom_qap_glue (s : HomQapSec M (X.basicOpen f))
    (t : ∀ i, HomQapSec M (X.basicOpen (c.f i)))
    (ht : ∀ i, homQgpMap M (show X.basicOpen (c.f i) ⊓ X.basicOpen f ≤ _ from inf_le_left) (t i)
      = homQgpMap M inf_le_right s) :
    ∃ u : HomQapSec M W, homQgpMap M (X.basicOpen_le f) u = s := by
  let D (i : c.ι) := X.basicOpen (c.f i)
  have comp : TopCat.Presheaf.IsCompatible (homQgpAb M).val D t := by
    intro i j
    let T := D i ⊓ D j
    have eq : T = X.basicOpen (c.f i * c.f j) := (X.basicOpen_mul _ _).symm
    change homQgpMap M (show T ≤ D i from inf_le_left) (t i) = homQgpMap M inf_le_right (t j)
    apply hom_qap_local_inj _ (homQapFrame (c.frame i) inf_le_left)
      (hom_qap_inf hW hf (mul_ne_zero (c.ne i) (c.ne j)) eq)
    have e := congrArg (homQgpMap M (show T ⊓ X.basicOpen f ≤ D i ⊓ X.basicOpen f from
      inf_le_inf_right _ inf_le_left)) (ht i)
    have e' := congrArg (homQgpMap M (show T ⊓ X.basicOpen f ≤ D j ⊓ X.basicOpen f from
      inf_le_inf_right _ inf_le_right)) (ht j)
    simp only [hom_qgp_comp] at e e' ⊢
    exact e.trans e'.symm
  obtain ⟨u,hu,_⟩ := (homQgpAb M).existsUnique_gluing' D W
    (fun i => homOfLE (X.basicOpen_le (c.f i))) c.cover t comp
  refine ⟨u,(homQgpAb M).eq_of_locally_eq' (fun i => D i ⊓ X.basicOpen f) _
    (fun i => homOfLE inf_le_right)
    ((le_inf (X.basicOpen_le f) le_rfl).trans (hom_qgp_cover_res D c.cover _)) _ _ ?_⟩
  intro i
  have e : homQgpMap M (X.basicOpen_le (c.f i)) u = t i := hu i
  change homQgpMap M _ (homQgpMap M _ u) = homQgpMap M inf_le_right s
  rw [← ht i, ← e, hom_qgp_comp, hom_qgp_comp]

include hW hf c in
theorem hom_qap_glue_ring (s : HomQgpR (X.basicOpen f))
    (t : ∀ i, HomQgpR (X.basicOpen (c.f i)))
    (ht : ∀ i, homQgpRes (show X.basicOpen (c.f i) ⊓ X.basicOpen f ≤ _ from inf_le_left) (t i)
      = homQgpRes inf_le_right s) :
    ∃ u : HomQgpR W, homQgpRes (X.basicOpen_le f) u = s := by
  let D (i : c.ι) := X.basicOpen (c.f i)
  have comp : TopCat.Presheaf.IsCompatible X.sheaf.val D t := by
    intro i j
    let T := D i ⊓ D j
    have eq : T = X.basicOpen (c.f i * c.f j) := (X.basicOpen_mul _ _).symm
    change homQgpRes (show T ≤ D i from inf_le_left) (t i) = homQgpRes inf_le_right (t j)
    apply hom_qap_inf hW hf (mul_ne_zero (c.ne i) (c.ne j)) eq
    have e := congrArg (homQgpRes (show T ⊓ X.basicOpen f ≤ D i ⊓ X.basicOpen f from
      inf_le_inf_right _ inf_le_left)) (ht i)
    have e' := congrArg (homQgpRes (show T ⊓ X.basicOpen f ≤ D j ⊓ X.basicOpen f from
      inf_le_inf_right _ inf_le_right)) (ht j)
    rw [hom_qgp_trans, hom_qgp_trans] at e e' ⊢
    exact e.trans e'.symm
  obtain ⟨u,hu,_⟩ := X.sheaf.existsUnique_gluing' D W
    (fun i => homOfLE (X.basicOpen_le (c.f i))) c.cover t comp
  refine ⟨u,X.sheaf.eq_of_locally_eq' (fun i => D i ⊓ X.basicOpen f) _
    (fun i => homOfLE inf_le_right)
    ((le_inf (X.basicOpen_le f) le_rfl).trans (hom_qgp_cover_res D c.cover _)) _ _ ?_⟩
  intro i
  have e : homQgpRes (X.basicOpen_le (c.f i)) u = t i := hu i
  change homQgpRes _ (homQgpRes _ u) = homQgpRes inf_le_right s
  rw [← ht i, ← e, hom_qgp_trans, hom_qgp_trans]

end
end Manin

/-! ## Clearing denominators for a section and its dual coordinate -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2
variable {X : Scheme.{u}} {W U V T : X.Opens} {M : X.Modules}

open Filter

theorem hom_qap_move (a b : HomQapSec M W ≃ₗ[HomQgpR W] HomQgpR W) (s : HomQapSec M W) :
    a s = a (b.symm 1) * b s := by
  have e : b s • b.symm 1 = s := by
    apply b.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [mul_comm, ← smul_eq_mul, ← map_smul, e]

theorem hom_qap_clear_vec (f : HomQgpR W) (hv : V ≤ W) (hV : IsAffineOpen V)
    (a : HomQapFrame M V) (s : HomQapSec M (X.basicOpen f)) :
    ∀ᶠ n : ℕ in atTop, ∃ t : HomQapSec M V,
      homQgpMap M (show V ⊓ X.basicOpen f ≤ V from inf_le_left) t =
      homQgpMap M inf_le_right (homQgpRes (X.basicOpen_le f) (f ^ n) • s) := by
  let l : V ⊓ X.basicOpen f ≤ V := inf_le_left
  let r : V ⊓ X.basicOpen f ≤ X.basicOpen f := inf_le_right
  obtain ⟨m,h⟩ := hom_qap_clear f hv hV (homQapEval a l (homQgpMap M r s))
  refine eventually_atTop.2 ⟨m,fun n hn => ?_⟩
  obtain ⟨y,hy⟩ := h n hn
  refine ⟨(homQapEval a le_rfl).symm y,?_⟩
  apply (homQapEval a l).injective
  rw [hom_qap_smul, map_smul, smul_eq_mul, hom_qgp_trans,
    hom_qap_eval a le_rfl, LinearEquiv.apply_symm_apply]
  exact hy

/-- The exponent for a coordinate functional works for all sections
at once. Clear only its value on a local basis. -/
theorem hom_qap_clear_covec (f : HomQgpR W) (hv : V ≤ W) (hV : IsAffineOpen V)
    (a : HomQapFrame M V) (b : HomQapFrame M (X.basicOpen f)) :
    ∀ᶠ n : ℕ in atTop, ∀ y : HomQapSec M W, ∃ t : HomQgpR V,
      homQgpRes (show V ⊓ X.basicOpen f ≤ V from inf_le_left) t =
      homQgpRes inf_le_right (homQgpRes (X.basicOpen_le f) (f ^ n) *
        homQapEval b le_rfl (homQgpMap M (X.basicOpen_le f) y)) := by
  let l : V ⊓ X.basicOpen f ≤ V := inf_le_left
  let r : V ⊓ X.basicOpen f ≤ X.basicOpen f := inf_le_right
  obtain ⟨m,h⟩ := hom_qap_clear f hv hV (homQapEval b r ((homQapEval a l).symm 1))
  refine eventually_atTop.2 ⟨m,fun n hn y => ?_⟩
  obtain ⟨z,hz⟩ := h n hn
  refine ⟨z * homQapEval a le_rfl (homQgpMap M hv y), ?_⟩
  rw [map_mul, map_mul, ← hom_qap_eval, ← hom_qap_eval, hom_qgp_comp, hom_qgp_comp,
    hom_qgp_trans, hz, mul_assoc]
  exact congrArg (_ * ·) (hom_qap_move (homQapEval b r) (homQapEval a l)
    (homQgpMap M (l.trans hv) y)).symm

variable [IsDomain (HomQgpR W)] (hW : IsAffineOpen W) (c : HomQapCover M W)
    {f : HomQgpR W} (hf : f ≠ 0)

include hW c hf in
theorem hom_qap_extend (s : HomQapSec M (X.basicOpen f)) :
    ∀ᶠ n : ℕ in atTop, ∃ t : HomQapSec M W,
      homQgpMap M (X.basicOpen_le f) t = homQgpRes (X.basicOpen_le f) (f ^ n) • s := by
  letI := c.finite
  filter_upwards [eventually_all.mpr (fun i => hom_qap_clear_vec f
    (X.basicOpen_le (c.f i)) (hW.basicOpen (c.f i)) (c.frame i) s)] with n hn
  choose t ht using hn
  exact hom_qap_glue hW c hf _ t ht

include hW c hf in
theorem hom_qap_extend_coeff (b : HomQapFrame M (X.basicOpen f)) :
    ∀ᶠ n : ℕ in atTop, ∀ y : HomQapSec M W, ∃ t : HomQgpR W,
      homQgpRes (X.basicOpen_le f) t = homQgpRes (X.basicOpen_le f) (f ^ n) *
        homQapEval b le_rfl (homQgpMap M (X.basicOpen_le f) y) := by
  letI := c.finite
  filter_upwards [eventually_all.mpr (fun i => hom_qap_clear_covec f
    (X.basicOpen_le (c.f i)) (hW.basicOpen (c.f i)) (c.frame i) b)] with n hn
  intro y
  choose t ht using fun i => hn i y
  exact hom_qap_glue_ring hW c hf _ t ht

end
end Manin

/-! ## Pairs of sections and functionals which split a power of f -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2
variable {X : Scheme.{u}} {W U V T : X.Opens} {M : X.Modules}

open Filter
variable [IsDomain (HomQgpR W)] (hW : IsAffineOpen W) (c : HomQapCover M W)
    {f : HomQgpR W} (hf : f ≠ 0)

include hW hf c in
theorem hom_qap_pair (a : HomQapFrame M (X.basicOpen f)) :
    ∃ (n : ℕ) (x : HomQapSec M W) (e : HomQapSec M W →ₗ[HomQgpR W] HomQgpR W),
      0 < n ∧ e x = f ^ n ∧ ∀ y, e y • x = e x • y := by
  let l := X.basicOpen_le f
  let u := homQapEval a le_rfl
  obtain ⟨n,hn,⟨x,hx⟩,he⟩ := ((eventually_gt_atTop 0).and
    ((hom_qap_extend hW c hf (u.symm 1)).and (hom_qap_extend_coeff hW c hf a))).exists
  have inj := hom_qap_inj hW hf l rfl
  choose t ht using he
  let e : HomQapSec M W →ₗ[HomQgpR W] HomQgpR W :=
    { toFun := t
      map_add' := by
        intro y z
        apply inj
        rw [map_add, ht, ht, ht, hom_qap_add, map_add, mul_add]
      map_smul' := by
        intro r y
        apply inj
        change homQgpRes l (t (r • y)) = homQgpRes l (r * t y)
        rw [map_mul, ht, ht, hom_qap_smul, map_smul, smul_eq_mul, mul_left_comm] }
  have h (y : HomQapSec M W) :
      homQgpRes l (e y) = homQgpRes l (f ^ n) * u (homQgpMap M l y) := ht y
  have hem : e x = f ^ (n + n) := by
    apply inj
    rw [h, hx, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one,
      pow_add, map_mul]
  refine ⟨n+n,x,e,by omega,hem,fun y => ?_⟩
  apply hom_qap_minj hW c hf
  apply u.injective
  rw [hom_qap_smul, hom_qap_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h, hem,
    hx, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, pow_add, map_mul]
  ac_rfl

include hW c in
omit [IsDomain (HomQgpR W)] in
theorem hom_qap_partition (n : c.ι → ℕ) (hn : ∀ i, 0 < n i) :
    letI := c.finite
    ∃ r : c.ι → HomQgpR W, ∑ i, r i * c.f i ^ (n i) = 1 := by
  letI := c.finite
  apply Ideal.mem_span_range_iff_exists_fun.mp
  have h : Ideal.span (Set.range fun i => c.f i ^ (n i)) = ⊤ := by
    apply (hW.self_le_basicOpen_union_iff _).mp
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (c.cover hx)
    refine Opens.mem_iSup.mpr ⟨⟨c.f i ^ (n i), i, rfl⟩, ?_⟩
    change x ∈ X.basicOpen (c.f i ^ (n i))
    rwa [Scheme.basicOpen_pow _ _ (hn i)]
  rw [h]
  trivial

include hW c in
theorem hom_qap_data :
    letI := c.finite
    ∃ (x : c.ι → HomQapSec M W) (e : c.ι → (HomQapSec M W →ₗ[HomQgpR W] HomQgpR W)),
      (∑ i, e i (x i)) = 1 ∧ ∀ i y, e i y • x i = e i (x i) • y := by
  letI := c.finite
  choose n x e hn he hy using fun i => hom_qap_pair hW c (c.ne i) (c.frame i)
  obtain ⟨r,hr⟩ := hom_qap_partition hW c n hn
  refine ⟨x, fun i => r i • e i, ?_, fun i y => ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, he]
    exact hr
  · simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, hy]

end
end Manin

namespace Manin
open scoped TensorProduct
noncomputable section

/-! ## Finite dual data and tensor invertibility

On each principal open one pair recovers the identity up to a scalar.
A partition of unity makes the resulting finite family a dual basis.
-/

section DualData
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    (x : ι → M) (e : ι → (M →ₗ[R] R))
    (h1 : ∑ i, e i (x i) = 1) (h2 : ∀ i y, e i y • x i = e i (x i) • y)

def homQapSum : (ι → R) →ₗ[R] M :=
  ∑ i, (LinearMap.toSpanSingleton R M (x i)).comp (LinearMap.proj i)

include h1 h2

theorem hom_qap_split :
    (homQapSum (R := R) x).comp (LinearMap.pi e) = LinearMap.id := by
  ext y
  simp only [homQapSum, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.proj_apply, LinearMap.pi_apply, h2,
    ← Finset.sum_smul, h1, one_smul, LinearMap.id_apply]

theorem hom_qap_finite : Module.Finite R M := by
  apply Module.Finite.of_surjective (homQapSum (R := R) x)
  exact fun y => ⟨LinearMap.pi e y, LinearMap.congr_fun (hom_qap_split x e h1 h2) y⟩

theorem hom_qap_projective : Module.Projective R M :=
  Module.Projective.of_split _ _ (hom_qap_split x e h1 h2)

theorem hom_qap_swap (f : M →ₗ[R] R) (y z : M) : f y • z = f z • y := by
  let s := Set.range fun i => e i (x i)
  have hs : Ideal.span s = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← h1]
    exact Submodule.sum_mem _ (fun i _ => Ideal.subset_span ⟨i,rfl⟩)
  rw [← sub_eq_zero, ← Submodule.mem_bot R]
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs
  rintro ⟨_,i,rfl⟩
  refine ⟨2, ?_⟩
  rw [Submodule.mem_bot, smul_sub, sub_eq_zero]
  change e i (x i) ^ 2 • (f y • z) = e i (x i) ^ 2 • (f z • y)
  have hv (w v : M) : e i (x i) ^ 2 • (f w • v) =
      (e i w * f (x i) * e i v) • x i := by
    have hw : e i (x i) * f w = e i w * f (x i) := by
      simpa only [map_smul, smul_eq_mul] using congrArg f (h2 i w).symm
    rw [sq, mul_smul, ← mul_smul _ (f w) v, hw, smul_comm, ← h2, mul_smul _ (e i v)]
  rw [hv, hv, mul_right_comm, mul_right_comm (e i z), mul_comm (e i y) (e i z)]

theorem hom_qap_tensor :
    Nonempty (M ⊗[R] (M →ₗ[R] R) ≃ₗ[R] R) := by
  let p : M ⊗[R] (M →ₗ[R] R) →ₗ[R] R := TensorProduct.lift (LinearMap.flip LinearMap.id)
  let t := ∑ i, x i ⊗ₜ[R] e i
  have hp (y : M) (f : M →ₗ[R] R) : p (y ⊗ₜ[R] f) = f y := rfl
  have ht : p t = 1 := by simp only [t, map_sum, hp, h1]
  refine ⟨LinearEquiv.ofLinear p (LinearMap.toSpanSingleton R _ t) ?_ ?_⟩
  · apply LinearMap.ext
    intro r
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, ht,
      smul_eq_mul, mul_one, LinearMap.id_apply]
  · apply TensorProduct.ext'
    intro y f
    rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, hp, LinearMap.id_apply]
    have hf (i : ι) : f (x i) • e i = e i (x i) • f := by
      ext z
      simpa only [LinearMap.smul_apply, smul_eq_mul, map_smul, mul_comm] using
        congrArg f (h2 i z)
    dsimp only [t]
    rw [Finset.smul_sum]
    calc
      _ = ∑ i, e i (x i) • (y ⊗ₜ[R] f) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [TensorProduct.smul_tmul', hom_qap_swap x e h1 h2,
          TensorProduct.smul_tmul, hf, TensorProduct.tmul_smul]
      _ = _ := by rw [← Finset.sum_smul, h1, one_smul]

end DualData
end
end Manin

/-! ## An arbitrary basis gives a frame on every subopen -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2
variable {X : Scheme.{u}} {W U V T : X.Opens} {M : X.Modules}

variable [IsDomain (HomQgpR W)] (hW : IsAffineOpen W)
    (c : HomQapCover M W) (hM : HomQgpRankOne M) (a : HomQgpR W ≃ₗ[HomQgpR W] HomQapSec M W)

include hW in
theorem hom_qap_unit (i : c.ι) :
    IsUnit (homQapEval (c.frame i) le_rfl (homQgpMap M (X.basicOpen_le (c.f i)) (a 1))) := by
  let b := homQapEval (c.frame i) le_rfl
  let h := X.basicOpen_le (c.f i)
  obtain ⟨n,x,hx⟩ := (hom_qap_extend hW c (c.ne i) (b.symm 1)).exists
  obtain ⟨r,rfl⟩ := a.surjective x
  have e : a r = r • a 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [e, hom_qap_smul] at hx
  have eq := congrArg b hx
  rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul,
    smul_eq_mul, mul_one, map_pow] at eq
  have hu : IsUnit (homQgpRes h (c.f i)) := by
    letI := hW.isLocalization_basicOpen (c.f i)
    exact IsLocalization.Away.algebraMap_isUnit (c.f i)
  exact isUnit_of_mul_isUnit_right (eq.symm ▸ hu.pow n :
    IsUnit (homQgpRes h r * b (homQgpMap M h (a 1))))

include hW in
theorem hom_qap_bij_on (i : c.ι) (h : V ≤ W) (hi : V ≤ X.basicOpen (c.f i)) :
    Function.Bijective (fun r : HomQgpR V => r • homQgpMap M h (a 1)) := by
  let b := homQapEval (c.frame i) hi
  have u := (hom_qap_unit hW c a i).map (homQgpRes hi)
  rw [← hom_qap_eval, hom_qgp_comp] at u
  have hu := IsUnit.isUnit_iff_mulRight_bijective.mp u
  constructor
  · intro r t e
    apply hu.1
    exact (map_smul b r _).symm.trans ((congrArg b e).trans (map_smul b t _))
  · intro y
    obtain ⟨r,hr⟩ := hu.2 (b y)
    exact ⟨r,b.injective ((map_smul b r _).trans hr)⟩

include hW c in
theorem hom_qap_bij (h : V ≤ W) :
    Function.Bijective (fun r : HomQgpR V => r • homQgpMap M h (a 1)) := by
  let D (i : c.ι) := X.basicOpen (c.f i) ⊓ V
  have hd (i : c.ι) : D i ≤ V := inf_le_right
  have hc : V ≤ iSup D := (le_inf h le_rfl).trans (hom_qgp_cover_res _ c.cover _)
  have he (i : c.ι) := hom_qap_bij_on hW c a i ((hd i).trans h) inf_le_left
  constructor
  · intro r t e
    apply X.sheaf.eq_of_locally_eq' D V (fun i => homOfLE (hd i)) hc
    intro i
    apply (he i).1
    change homQgpRes (hd i) r • _ = homQgpRes (hd i) t • _
    have e' := congrArg (homQgpMap M (hd i)) e
    dsimp only at e'
    rwa [hom_qap_smul, hom_qap_smul, hom_qgp_comp] at e'
  · intro y
    choose r hr using fun i => (he i).2 (homQgpMap M (hd i) y)
    have hs : TopCat.Presheaf.IsCompatible X.sheaf.val D r := by
      intro i j
      let l : D i ⊓ D j ≤ D i := inf_le_left
      let g : D i ⊓ D j ≤ D j := inf_le_right
      apply (hom_qap_bij_on hW c a i (l.trans ((hd i).trans h)) (l.trans inf_le_left)).1
      have e := congrArg (homQgpMap M l) (hr i)
      have e' := congrArg (homQgpMap M g) (hr j)
      simp only [hom_qap_smul, hom_qgp_comp] at e e'
      exact e.trans e'.symm
    obtain ⟨t,ht,_⟩ := X.sheaf.existsUnique_gluing' D V (fun i => homOfLE (hd i)) hc r hs
    refine ⟨t,(homQgpAb M).eq_of_locally_eq' D V (fun i => homOfLE (hd i)) hc _ _ ?_⟩
    intro i
    have e : homQgpRes (hd i) t = r i := ht i
    change homQgpMap M (hd i) (t • _) = homQgpMap M (hd i) y
    rw [hom_qap_smul, hom_qgp_comp, e]
    exact hr i

/-- Restrict an arbitrary chosen basis on W to every subopen. -/
def homQapRestrict (h : V ≤ W) : HomQgpR V ≃ₗ[HomQgpR V] HomQapSec M V :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton (HomQgpR V) _ (homQgpMap M h (a 1)))
    (hom_qap_bij hW (hom_qap_cover hW hM).some a h)

theorem hom_qap_restrict (h : V ≤ W) (g : T ≤ V) (r : HomQgpR V) :
    homQgpMap M g (homQapRestrict hW hM a h r) =
    homQapRestrict hW hM a (g.trans h) (homQgpRes g r) := by
  change homQgpMap M g (r • homQgpMap M h (a 1)) = _
  rw [hom_qap_smul, hom_qgp_comp]
  rfl

end
end Manin

/-! ## The affine step on the four polynomial charts -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2
variable {X : Scheme.{u}} {W U V T : X.Opens} {M : X.Modules}

open scoped TensorProduct

theorem hom_qap_sections [IsDomain (HomQgpR W)] (hW : IsAffineOpen W)
    (hM : HomQgpRankOne M) :
    Module.Finite (HomQgpR W) (HomQapSec M W) ∧
      Module.Projective (HomQgpR W) (HomQapSec M W) ∧
      Nonempty (HomQapSec M W ⊗[HomQgpR W] (HomQapSec M W →ₗ[HomQgpR W] HomQgpR W)
        ≃ₗ[HomQgpR W] HomQgpR W) := by
  obtain ⟨c⟩ := hom_qap_cover hW hM
  letI := c.finite
  obtain ⟨x,e,h1,h2⟩ := hom_qap_data hW c
  exact ⟨hom_qap_finite x e h1 h2, hom_qap_projective x e h1 h2, hom_qap_tensor x e h1 h2⟩

attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type u) [Field k]

theorem hom_qap_chart_domain (i : I₄) : IsDomain (HomQgpR (homQgpOpen k i)) :=
  MulEquiv.isDomain _ ((homQgpA k i).trans (homQpiCoord k i)).toMulEquiv

theorem hom_qap_chart (M : (homQpsX k).Modules) (h : HomQgpRankOne M) (i : I₄) :
    let W := homQgpOpen k i
    Module.Finite (HomQgpR W) (HomQapSec M W) ∧
      Module.Projective (HomQgpR W) (HomQapSec M W) ∧
      Nonempty (HomQgpR W ≃ₗ[HomQgpR W] HomQapSec M W) := by
  letI := hom_qap_chart_domain k i
  obtain ⟨hf,hp,⟨e⟩⟩ := hom_qap_sections (isAffineOpen_opensRange (homQpsChart k i)) h
  let F := FractionRing (HomQpgLaurent k)
  exact ⟨hf,hp,hom_qpi_frame (((homQgpA k i).trans (homQpiCoord k i)).trans
    (homQscChartIso k F i).toRingEquiv) (hom_qpg_chart_trivial i) e⟩

/-- The two affine obligations from #77, with the actual dual of the
module of chart sections as tensor inverse. -/
theorem hom_qap_affine : HomQgpAffineStep k := by
  intro M h i
  let W := homQgpOpen k i
  letI := hom_qap_chart_domain k i
  have hW : IsAffineOpen W := isAffineOpen_opensRange (homQpsChart k i)
  refine ⟨⟨ModuleCat.of (HomQgpR W) (HomQapSec M W →ₗ[HomQgpR W] HomQgpR W),
    (hom_qap_sections hW h).2.2⟩, ?_⟩
  exact fun a _ e => (homQapRestrict hW h a e).bijective

theorem hom_qap_rank (M : (homQpsX k).Modules) :
    HomQgpRankOne M ↔ Nonempty (HomQgpFrame (homQgpOpen k) M) :=
  hom_qgp_affine k (hom_qap_affine k) M

end
end Manin

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
universe u
local notation "I₄" => Fin 2 × Fin 2

/-! ## Reconstruction from the actual module of sections -/
section Reconstruction
variable {R E : Type u} [CommRing R] [AddCommGroup E] [Module R E]

theorem hom_qar_loc (b : E ≃ₗ[R] R) (S : Submonoid R) (x : E) :
    homQgcLoc S (LocalizedModule.map S b.toLinearMap (LocalizedModule.mkLinearMap S E x)) =
      algebraMap R (Localization S) (b x) := by
  have h : LocalizedModule.map S b.toLinearMap (LocalizedModule.mkLinearMap S E x) =
      LocalizedModule.mkLinearMap S R (b x) :=
    IsLocalizedModule.map_apply S (LocalizedModule.mkLinearMap S E)
      (LocalizedModule.mkLinearMap S R) b.toLinearMap x
  rw [h]
  exact IsLocalizedModule.map_apply S (LocalizedModule.mkLinearMap S R)
    (Algebra.linearMap R (Localization S)) (LinearMap.id : R →ₗ[R] R) (b x)

theorem hom_qar_regular (b : E ≃ₗ[R] R) (V : (Spec (.of R)).Opens) (x : E) :
    (homQgcAssociate b).hom.val.app (op V) (ModuleCat.Tilde.toOpen (ModuleCat.of R E) V x) =
      (StructureSheaf.toOpen R V) (b x) := by
  apply Subtype.ext
  funext p
  exact hom_qar_loc b p.1.asIdeal.primeCompl x

variable {X : Scheme.{u}} {W : X.Opens} {M : X.Modules} (hW : IsAffineOpen W)

def homQarLe (V : (Spec Γ(X,W)).Opens) : hW.fromSpec ''ᵁ V ≤ W :=
  (hW.fromSpec.image_le_image_of_le le_top).trans
    (hW.fromSpec.image_top_eq_opensRange.trans hW.opensRange_fromSpec).le

theorem hom_qar_scalar (V : (Spec Γ(X,W)).Opens) (r : HomQgpR W) :
    (hW.fromSpec.appIso V).inv (StructureSheaf.toOpen (HomQgpR W) V r) =
      homQgpRes (homQarLe hW V) r := by
  apply (hW.fromSpec.appIso V).commRingCatIsoToRingEquiv.injective
  change (hW.fromSpec.appIso V).hom ((hW.fromSpec.appIso V).inv _) =
    (hW.fromSpec.appIso V).hom (homQgpRes (homQarLe hW V) r)
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, Scheme.Hom.appIso_hom']
  change _ = (X.presheaf.map (homOfLE (homQarLe hW V)).op ≫ hW.fromSpec.appLE _ _ _).hom r
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, hW.fromSpec_app_self, Category.assoc,
    ← Functor.map_comp]
  rfl

abbrev HomQarTilde (M : X.Modules) (W : X.Opens) :=
  (ModuleCat.of (HomQgpR W) (M.val.obj (op W))).tilde

structure HomQarOn (M : X.Modules) {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (N : Y.Modules) where
  e (V : Y.Opens) :
    N.val.obj (op V) ≃+ M.val.obj (op (f ''ᵁ V))
  smul (V : Y.Opens) (r : Γ(Y,V))
      (s : N.val.obj (op V)) :
    e V ((show Y.ringCatSheaf.val.obj (op V) from r) • s) =
      (f.appIso V).inv r • e V s
  natural {U V : Y.Opens} (h : V ≤ U) (s : N.val.obj (op U)) :
    e V (N.val.map (homOfLE h).op s) =
      homQgpMap M (f.image_le_image_of_le h) (e U s)

section
variable {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] {N : Y.Modules}
    {U : I₄ → X.Opens} (a : HomQgpFrame U M) (i : I₄) (hw : f.opensRange ≤ U i)
    (t : N ≅ SheafOfModules.unit Y.ringCatSheaf)

def homQarRange (V : Y.Opens) : f ''ᵁ V ≤ f.opensRange :=
  (f.image_le_image_of_le le_top).trans f.image_top_eq_opensRange.le

def homQarOn : HomQarOn M f N := by
  let b (V : Y.Opens) : N.val.obj (op V) ≃+ Γ(Y,V) :=
    { toFun := (t.hom.val.app (op V)).hom
      invFun := (t.inv.val.app (op V)).hom
      map_add' := map_add _
      left_inv := fun s => CategoryTheory.congr_fun (congrArg
        (fun p : N ⟶ N => p.val.app (op V)) t.hom_inv_id) s
      right_inv := fun s => CategoryTheory.congr_fun (congrArg
        (fun p : SheafOfModules.unit Y.ringCatSheaf ⟶
          SheafOfModules.unit Y.ringCatSheaf => p.val.app (op V)) t.inv_hom_id) s }
  let c (V : Y.Opens) := (f.appIso V).symm.commRingCatIsoToRingEquiv.toAddEquiv
  let d (V : Y.Opens) := a.coord i _ ((homQarRange f V).trans hw)
  refine ⟨fun V => (b V).trans ((c V).trans (d V).symm.toAddEquiv), ?_, ?_⟩
  · intro V r s
    have he : b V ((show Y.ringCatSheaf.val.obj (op V) from r) • s) = r * b V s :=
      map_smul (t.hom.val.app (op V)).hom (show Y.ringCatSheaf.val.obj (op V) from r) s
    change (d V).symm ((f.appIso V).inv (b V _)) =
      (f.appIso V).inv r • (d V).symm ((f.appIso V).inv (b V s))
    rw [he, map_mul]
    exact map_smul (d V).symm ((f.appIso V).inv r) ((f.appIso V).inv (b V s))
  · intro Z V h s
    apply (d V).injective
    have he : b V (N.val.map (homOfLE h).op s) = homQgpRes h (b Z s) :=
      PresheafOfModules.naturality_apply t.hom.val _ _
    change d V ((d V).symm ((f.appIso V).inv (b V _))) =
      d V (homQgpMap M _ ((d Z).symm ((f.appIso Z).inv (b Z s))))
    rw [LinearEquiv.apply_symm_apply, he]
    unfold d
    rw [hom_qgp_nat a i ((homQarRange f Z).trans hw), LinearEquiv.apply_symm_apply]
    exact CategoryTheory.congr_fun (f.appIso_inv_naturality (homOfLE h).op) (b Z s)

theorem hom_qar_on (V : Y.Opens) (s : N.val.obj (op V)) :
    a.coord i _ ((homQarRange f V).trans hw) ((homQarOn f a i hw t).e V s) =
      (f.appIso V).inv (t.hom.val.app (op V) s) :=
  LinearEquiv.apply_symm_apply _ _
end
structure HomQarReconstruction (M : X.Modules) (hW : IsAffineOpen W) extends
    HomQarOn M hW.fromSpec (HomQarTilde M W) where
  regular (V : (Spec Γ(X,W)).Opens) (s : M.val.obj (op W)) :
    e V (ModuleCat.Tilde.toOpen (ModuleCat.of (HomQgpR W) (M.val.obj (op W))) V s) =
      homQgpMap M (homQarLe hW V) s

set_option maxHeartbeats 700000 in
def homQarReconstruct {U : I₄ → X.Opens} (a : HomQgpFrame U M) (i : I₄) (hw : W ≤ U i) :
    HomQarReconstruction M hW := by

  let t := homQgcAssociate (a.coord i W hw)
  let b := homQarOn hW.fromSpec a i (hW.opensRange_fromSpec.le.trans hw) t
  refine ⟨b,?_⟩
  intro V s
  apply (a.coord i _ ((homQarLe hW V).trans hw)).injective
  dsimp only [b,t]
  rw [hom_qar_on, hom_qar_regular, hom_qar_scalar]
  exact (hom_qgp_nat a i hw (homQarLe hW V) s).symm

end Reconstruction
end
end Manin

namespace Manin
open AlgebraicGeometry
universe u
local notation "I₄" => Fin 2 × Fin 2
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On every standard affine, the tilde of the module of sections recovers
the given sheaf, compatibly with the map from sections to fractions. -/
theorem hom_qap_reconstruct (k : Type u) [Field k] (M : (homQpsX k).Modules)
    (h : HomQgpRankOne M) (i : I₄) :
    Nonempty (HomQarReconstruction M (isAffineOpen_opensRange (homQpsChart k i))) := by
  obtain ⟨a⟩ := (hom_qap_rank k M).mp h
  exact ⟨homQarReconstruct (isAffineOpen_opensRange (homQpsChart k i)) a i le_rfl⟩

end Manin

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2

/-! ## The tensor product via its sheaf universal property -/

section SheafTensor
variable {X : Scheme.{u}} {U : I₄ → X.Opens} {M N P Q : X.Modules} {W V : X.Opens}

/-- Bilinear pairings on arbitrary opens commuting with restriction. -/
structure HomQatPair (M N P : X.Modules) where
  app (W : X.Opens) :
    M.val.obj (op W) →ₗ[HomQgpR W] N.val.obj (op W) →ₗ[HomQgpR W] P.val.obj (op W)
  res (W V : X.Opens) (e : V ≤ W) (s : M.val.obj (op W)) (t : N.val.obj (op W)) :
    homQgpMap P e (app W s t) = app V (homQgpMap M e s) (homQgpMap N e t)

/-- Tensor products represent bilinear pairings against all module sheaves. -/
def HomQatTensor (p : HomQatPair M N P) : Prop :=
  ∀ (Q : X.Modules) (b : HomQatPair M N Q), ∃! f : P ⟶ Q,
    ∀ (W : X.Opens) s t, f.val.app (op W) (p.app W s t) = b.app W s t

theorem hom_qat_cover (hu : iSup U = ⊤) (W : X.Opens) :
    W ≤ ⨆ i, W ⊓ U i := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu]; trivial)
  exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩

theorem hom_qat_ext (hu : iSup U = ⊤) (Q : X.Modules) (s t : Q.val.obj (op W))
    (h : ∀ i, homQgpMap Q (show W ⊓ U i ≤ W from inf_le_left) s =
      homQgpMap Q inf_le_left t) : s = t :=
  (homQgpAb Q).eq_of_locally_eq' _ _ (fun _ => homOfLE inf_le_left)
    (hom_qat_cover hu W) s t h

variable (p : HomQatPair M N P)
    (sur : ∀ i (W : X.Opens), W ≤ U i → ∀ z : P.val.obj (op W),
      ∃ s t, p.app W s t = z)
    (b : HomQatPair M N Q)
    (f : ∀ i (W : X.Opens), W ≤ U i → P.val.obj (op W) →ₗ[HomQgpR W] Q.val.obj (op W))
    (hf : ∀ i (W : X.Opens) (hi : W ≤ U i) s t, f i W hi (p.app W s t) = b.app W s t)

include sur hf in
theorem hom_qat_pair_res (i j : I₄) (hi : W ≤ U i) (e : V ≤ W) (hj : V ≤ U j)
    (z : P.val.obj (op W)) :
    homQgpMap Q e (f i W hi z) = f j V hj (homQgpMap P e z) := by
  obtain ⟨s,t,rfl⟩ := sur i W hi z
  rw [hf, b.res, p.res, hf]

include sur hf in
theorem hom_qat_glue (hu : iSup U = ⊤) (W : X.Opens) (z : P.val.obj (op W)) :
    ∃ y : Q.val.obj (op W), ∀ i, homQgpMap Q (show W ⊓ U i ≤ W from inf_le_left) y =
      f i _ inf_le_right (homQgpMap P inf_le_left z) := by
  let t (i : I₄) := f i (W ⊓ U i) inf_le_right (homQgpMap P inf_le_left z)
  have ht : TopCat.Presheaf.IsCompatible (homQgpAb Q).val (fun i => W ⊓ U i) t := by
    intro i j
    let V := (W ⊓ U i) ⊓ (W ⊓ U j)
    let hi : V ≤ U i := inf_le_left.trans inf_le_right
    change homQgpMap Q (show V ≤ _ from inf_le_left) (t i) = homQgpMap Q inf_le_right (t j)
    dsimp only [t]
    rw [hom_qat_pair_res p sur b f hf i i _ _ hi, hom_qat_pair_res p sur b f hf j i _ _ hi,
      hom_qgp_comp, hom_qgp_comp]
  exact ((homQgpAb Q).existsUnique_gluing' _ _ (fun _ => homOfLE inf_le_left)
    (hom_qat_cover hu W) t ht).exists

include sur hf in
theorem hom_qat_universal (hu : iSup U = ⊤) :
    ∃! l : P ⟶ Q, ∀ (W : X.Opens) s t, l.val.app (op W) (p.app W s t) = b.app W s t := by
  choose y hy using hom_qat_glue p sur b f hf hu
  let F (W : X.Opens) : P.val.obj (op W) →ₗ[HomQgpR W] Q.val.obj (op W) :=
    { toFun := y W
      map_add' := by
        intro z w
        apply hom_qat_ext hu
        intro i
        rw [hy, hom_qap_add, map_add, hom_qap_add, hy, hy]
      map_smul' := by
        intro r z
        change y W (r • z) = r • y W z
        apply hom_qat_ext hu
        intro i
        rw [hy, hom_qap_smul, map_smul, hom_qap_smul, hy] }
  have hres (W V : X.Opens) (e : V ≤ W) (z : P.val.obj (op W)) :
      y V (homQgpMap P e z) = homQgpMap Q e (y W z) := by
    apply hom_qat_ext hu
    intro i
    let h : V ⊓ U i ≤ W ⊓ U i := inf_le_inf_right _ e
    have he := congrArg (homQgpMap Q h) (hy W z i)
    rw [hom_qgp_comp, hom_qat_pair_res p sur b f hf i i _ _ inf_le_right, hom_qgp_comp] at he
    rw [hy, hom_qgp_comp, hom_qgp_comp, he]
  let l : P ⟶ Q := ⟨{
    app := fun W => ModuleCat.ofHom (F W.unop)
    naturality := by
      intro W V e
      apply ModuleCat.hom_ext
      refine DFunLike.ext _ _ ?_
      intro z
      exact hres W.unop V.unop e.unop.le z }⟩
  have hl (W : X.Opens) (s : M.val.obj (op W)) (t : N.val.obj (op W)) :
      l.val.app (op W) (p.app W s t) = b.app W s t := by
    change y W (p.app W s t) = _
    apply hom_qat_ext hu
    intro i
    rw [hy, p.res, hf, b.res]
  refine ⟨l, hl, ?_⟩
  intro r hr
  apply hom_qgp_unique hu
  intro i W hi z
  obtain ⟨s,t,rfl⟩ := sur i W hi z
  rw [hr, hl]

/-- In rank one, a pairing given by multiplication in compatible local
frames has the universal property on the whole scheme. -/
theorem hom_qat_rank_one (hu : iSup U = ⊤)
    (a : HomQgpFrame U M) (c : HomQgpFrame U N) (l : HomQgpFrame U P)
    (hp : ∀ i (W : X.Opens) (hi : W ≤ U i) s t,
      l.coord i W hi (p.app W s t) = a.coord i W hi s * c.coord i W hi t) :
    HomQatTensor p := by
  intro Q q
  have hsur : ∀ i (W : X.Opens), W ≤ U i → ∀ z : P.val.obj (op W),
      ∃ s t, p.app W s t = z := by
    intro i W hi z
    refine ⟨(a.coord i W hi).symm (l.coord i W hi z), (c.coord i W hi).symm 1, ?_⟩
    apply (l.coord i W hi).injective
    rw [hp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mul_one]
  let d (i : I₄) (W : X.Opens) (hi : W ≤ U i) :=
    q.app W ((a.coord i W hi).symm 1) ((c.coord i W hi).symm 1)
  let F (i : I₄) (W : X.Opens) (hi : W ≤ U i) :=
    (LinearMap.toSpanSingleton (HomQgpR W) _ (d i W hi)).comp (l.coord i W hi).toLinearMap
  refine hom_qat_universal p hsur q F ?_ hu
  intro i W hi s t
  have hs : a.coord i W hi s • (a.coord i W hi).symm 1 = s := by
    apply (a.coord i W hi).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have ht : c.coord i W hi t • (c.coord i W hi).symm 1 = t := by
    apply (c.coord i W hi).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  change l.coord i W hi (p.app W s t) • d i W hi = _
  rw [hp, mul_smul]
  dsimp only [d]
  rw [← map_smul, ht, ← LinearMap.smul_apply, ← map_smul, hs]

end SheafTensor

section TensorOnQuadric
variable (k : Type u) [Field k] {M N : (homQpsX k).Modules}
    (a : HomQgpFrame (homQgpOpen k) M) (b : HomQgpFrame (homQgpOpen k) N)

def homQatLine : (homQpsX k).Modules :=
  homQgpRealize k (homQgpData k a * homQgpData k b)

def homQatValue (W : (homQpsX k).Opens) (s : M.val.obj (op W)) (t : N.val.obj (op W)) :
    (homQatLine k a b).val.obj (op W) :=
  homQgpProduct (homQgpData k a) (homQgpData k b) W
    (homQgpEncode a (hom_qgp_matches k a) W s)
    (homQgpEncode b (hom_qgp_matches k b) W t)

theorem hom_qat_value (W : (homQpsX k).Opens) (i : I₄) (hi : W ≤ homQgpOpen k i)
    (s : M.val.obj (op W)) (t : N.val.obj (op W)) :
    (homQgpLocal (homQgpCycle k (homQgpData k a * homQgpData k b))).coord i W hi
      (homQatValue k a b W s t) = a.coord i W hi s * b.coord i W hi t := by
  change homQgpRes (le_inf le_rfl hi)
    (a.coord i (W ⊓ homQgpOpen k i) inf_le_right (homQgpMap M inf_le_left s) *
     b.coord i (W ⊓ homQgpOpen k i) inf_le_right (homQgpMap N inf_le_left t)) = _
  rw [map_mul, hom_qgp_nat, hom_qgp_nat, hom_qgp_trans, hom_qgp_trans,
    hom_qgp_refl, hom_qgp_refl]

def homQatProd : HomQatPair M N (homQatLine k a b) where
  app W :=
    { toFun := fun s =>
        { toFun := homQatValue k a b W s
          map_add' := by
            intro t u
            refine Subtype.ext (funext fun i => ?_)
            let h : W ⊓ homQgpOpen k i ≤ W := inf_le_left
            let A := a.coord i (W ⊓ homQgpOpen k i) inf_le_right
            let B := b.coord i (W ⊓ homQgpOpen k i) inf_le_right
            change A (homQgpMap M h s) * B (homQgpMap N h (t + u)) =
              A (homQgpMap M h s) * B (homQgpMap N h t) +
              A (homQgpMap M h s) * B (homQgpMap N h u)
            rw [hom_qap_add, map_add, mul_add]
          map_smul' := by
            intro r t
            refine Subtype.ext (funext fun i => ?_)
            let h : W ⊓ homQgpOpen k i ≤ W := inf_le_left
            let A := a.coord i (W ⊓ homQgpOpen k i) inf_le_right
            let B := b.coord i (W ⊓ homQgpOpen k i) inf_le_right
            change A (homQgpMap M h s) * B (homQgpMap N h (r • t)) =
              homQgpRes h r * (A (homQgpMap M h s) * B (homQgpMap N h t))
            rw [hom_qap_smul, map_smul, smul_eq_mul, mul_left_comm] }
      map_add' := by
        intro s u
        apply LinearMap.ext
        intro t
        refine Subtype.ext (funext fun i => ?_)
        let h : W ⊓ homQgpOpen k i ≤ W := inf_le_left
        let A := a.coord i (W ⊓ homQgpOpen k i) inf_le_right
        let B := b.coord i (W ⊓ homQgpOpen k i) inf_le_right
        change A (homQgpMap M h (s + u)) * B (homQgpMap N h t) =
          A (homQgpMap M h s) * B (homQgpMap N h t) +
          A (homQgpMap M h u) * B (homQgpMap N h t)
        rw [hom_qap_add, map_add, add_mul]
      map_smul' := by
        intro r s
        apply LinearMap.ext
        intro t
        refine Subtype.ext (funext fun i => ?_)
        let h : W ⊓ homQgpOpen k i ≤ W := inf_le_left
        let A := a.coord i (W ⊓ homQgpOpen k i) inf_le_right
        let B := b.coord i (W ⊓ homQgpOpen k i) inf_le_right
        change A (homQgpMap M h (r • s)) * B (homQgpMap N h t) =
          homQgpRes h r * (A (homQgpMap M h s) * B (homQgpMap N h t))
        rw [hom_qap_smul, map_smul, smul_eq_mul, mul_assoc] }
  res W V e s t := by
    change homQgpRestrict _ e (homQgpProduct _ _ W
      (homQgpEncode a (hom_qgp_matches k a) W s)
      (homQgpEncode b (hom_qgp_matches k b) W t)) = homQatValue k a b V _ _
    rw [hom_qgp_product_res, ← hom_qgp_encode_res, ← hom_qgp_encode_res]
    rfl

theorem hom_qat_tensor : HomQatTensor (homQatProd k a b) :=
  hom_qat_rank_one _ (hom_qgp_cover k) a b
    (homQgpLocal (homQgpCycle k (homQgpData k a * homQgpData k b)))
    (fun i W hi => hom_qat_value k a b W i hi)

theorem hom_qat_line_rank : HomQgpRankOne (homQatLine k a b) :=
  hom_qgp_rank (hom_qgp_cover k)
    (homQgpLocal (homQgpCycle k (homQgpData k a * homQgpData k b)))

end TensorOnQuadric

section TensorComparison
variable {X : Scheme.{u}} {M N P Q : X.Modules}

theorem hom_qat_unique {p : HomQatPair M N P} {q : HomQatPair M N Q}
    (hp : HomQatTensor p) (hq : HomQatTensor q) :
    ∃ e : P ≅ Q, ∀ (W : X.Opens) s t, e.hom.val.app (op W) (p.app W s t) = q.app W s t := by
  obtain ⟨f,hf,_⟩ := hp Q q
  obtain ⟨g,hg,_⟩ := hq P p
  have hfg : f ≫ g = 𝟙 P := by
    refine (hp P p).unique ?_ (fun _ _ _ => rfl)
    intro W s t
    change g.val.app (op W) (f.val.app (op W) (p.app W s t)) = _
    rw [hf, hg]
  have hgf : g ≫ f = 𝟙 Q := by
    refine (hq Q q).unique ?_ (fun _ _ _ => rfl)
    intro W s t
    change f.val.app (op W) (g.val.app (op W) (q.app W s t)) = _
    rw [hg, hf]
  exact ⟨⟨f,g,hfg,hgf⟩,hf⟩

theorem hom_qat_rank_iso {U : I₄ → X.Opens} (hu : iSup U = ⊤)
    (a : HomQgpFrame U P) (e : P ≅ Q) : HomQgpRankOne Q := by
  apply hom_qgp_rank hu
  refine ⟨fun i W hi => (homQgpOn W e.symm).trans (a.coord i W hi), ?_⟩
  intro i W V hi h s
  change homQgpRes h (a.coord i W hi (e.inv.val.app (op W) s)) =
    a.coord i V _ (e.inv.val.app (op V) (homQgpMap Q h s))
  rw [a.natural]
  exact congrArg (a.coord i V _) (PresheafOfModules.naturality_apply e.inv.val (homOfLE h).op s).symm

end TensorComparison

/-! ## Tensor product and bidegrees on intrinsic isomorphism classes -/

section IntrinsicGroup
variable (k : Type u) [Field k] {M N P : (homQpsX k).Modules}

def homQatClass (h : HomQgpRankOne M) : HomQgpIntrinsic k :=
  Quotient.mk _ ⟨M,h⟩

def homQatBundle (g : homQpiGlue k) : HomQgpIntrinsic k :=
  homQatClass k (hom_qgp_rank (hom_qgp_cover k) (homQgpLocal (homQgpCycle k g)))

def homQatGroup : CommGroup (HomQgpIntrinsic k) :=
  (homQgpIntrinsicComparison k (hom_qap_affine k)).commGroup

def homQatComparison : letI := homQatGroup k
    HomQgpIntrinsic k ≃* HomQgpPic k :=
  (homQgpIntrinsicComparison k (hom_qap_affine k)).mulEquiv

def homQatDegree : letI := homQatGroup k
    HomQgpIntrinsic k ≃* Multiplicative (ℤ × ℤ) :=
  letI := homQatGroup k
  (homQatComparison k).trans (homQgpDegree k (FractionRing (HomQpgLaurent k)))

theorem hom_qat_degree (x : HomQgpIntrinsic k) :
    homQatDegree k x = homQgpIntrinsicDegree k (hom_qap_affine k) x := rfl

theorem hom_qat_bundle (g : homQpiGlue k) :
    homQatComparison k (homQatBundle k g) = homQgpBundle k g := rfl

theorem hom_qat_class (hm : HomQgpRankOne M) (a : HomQgpFrame (homQgpOpen k) M) :
    homQatComparison k (homQatClass k hm) = homQgpBundle k (homQgpData k a) :=
  Quotient.sound (show Nonempty (M ≅ homQgpRealize k (homQgpData k a)) from
    ⟨homQgpReconstruct k a⟩)

/-- The product class is represented by a universal tensor product. -/
theorem hom_qat_exists (hm : HomQgpRankOne M) (hn : HomQgpRankOne N) :
    letI := homQatGroup k
    ∃ (P : (homQpsX k).Modules) (hp : HomQgpRankOne P) (p : HomQatPair M N P),
      HomQatTensor p ∧ homQatClass k hp = homQatClass k hm * homQatClass k hn := by
  letI := homQatGroup k
  obtain ⟨a⟩ := (hom_qgp_affine k (hom_qap_affine k) M).mp hm
  obtain ⟨b⟩ := (hom_qgp_affine k (hom_qap_affine k) N).mp hn
  refine ⟨_,hom_qat_line_rank k a b,homQatProd k a b,hom_qat_tensor k a b,?_⟩
  apply (homQatComparison k).injective
  rw [map_mul, hom_qat_class k hm a, hom_qat_class k hn b, hom_qgp_mul]
  rfl

/-- Conversely every universal tensor product has the same class, regardless
of model or chosen local frames. -/
theorem hom_qat_mul (hm : HomQgpRankOne M) (hn : HomQgpRankOne N)
    (p : HomQatPair M N P) (hp : HomQatTensor p) :
    letI := homQatGroup k
    ∃ h : HomQgpRankOne P, homQatClass k h = homQatClass k hm * homQatClass k hn := by
  letI := homQatGroup k
  obtain ⟨Q,hq,q,hq',he⟩ := hom_qat_exists k hm hn
  obtain ⟨e,_⟩ := hom_qat_unique hq' hp
  obtain ⟨c⟩ := (hom_qgp_affine k (hom_qap_affine k) Q).mp hq
  refine ⟨hom_qat_rank_iso (hom_qgp_cover k) c e, ?_⟩
  rw [← he]
  exact Quotient.sound (show Nonempty (P ≅ Q) from ⟨e.symm⟩)

theorem hom_qat_degrees :
    let F := FractionRing (HomQpgLaurent k)
    homQatDegree k (homQatBundle k (homQpiDiagonal k F)) = .ofAdd (1,1) ∧
    homQatDegree k (homQatBundle k (homQpiLine k F)) = .ofAdd (-1,0) :=
  hom_qgp_degrees k _

theorem hom_qat_basis (x : HomQgpIntrinsic k) :
    letI := homQatGroup k
    let F := FractionRing (HomQpgLaurent k)
    ∃! m : ℤ × ℤ, x = homQatBundle k (homQpiDiagonal k F) ^ m.1 *
      homQatBundle k (homQpiLine k F) ^ m.2 := by
  letI := homQatGroup k
  let F := FractionRing (HomQpgLaurent k)
  let e := homQatComparison k
  obtain ⟨m,hm,hu⟩ := hom_qgp_basis k F (e x)
  refine ⟨m, e.injective ?_, ?_⟩
  · rw [map_mul, map_zpow, map_zpow]
    exact hm
  · intro n hn
    apply hu
    have h := congrArg e hn
    rw [map_mul, map_zpow, map_zpow] at h
    exact h

end IntrinsicGroup
end
end Manin

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2

/-! ## The unit and the dual of a rank-one sheaf -/

section UnitSheaf
variable {X : Scheme.{u}} {U : I₄ → X.Opens} {M N Q : X.Modules} {W V : X.Opens}

abbrev homQatUnit (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def homQatTrivial (U : I₄ → X.Opens) : HomQgpFrame U (homQatUnit X) where
  coord _ _ _ := LinearEquiv.refl _ _
  natural _ _ _ _ _ _ := rfl

end UnitSheaf

section Dual
variable (k : Type u) [Field k] {M Q : (homQpsX k).Modules}
    (a : HomQgpFrame (homQgpOpen k) M)

def homQatZero (g : homQpiGlue k) (hg : g = 1) :
    homQatUnit (homQpsX k) ≅ homQgpRealize k g := by
  let a := homQatTrivial (homQgpOpen k)
  suffices ha : HomQgpMatches (homQgpCycle k g) a by
    let e : (homQatUnit (homQpsX k)).val ≅ homQgpPre (homQgpCycle k g) :=
      PresheafOfModules.isoMk (fun W => (LinearEquiv.ofBijective (homQgpEncode a ha W.unop)
        (hom_qgp_bijective a ha (hom_qgp_cover k) W.unop)).toModuleIso) (by
          intro W V h
          apply ModuleCat.hom_ext
          refine DFunLike.ext _ _ ?_
          intro s
          exact hom_qgp_encode_res a ha h.unop.le s)
    exact ⟨⟨e.hom⟩, ⟨e.inv⟩, SheafOfModules.hom_ext e.hom_inv_id,
      SheafOfModules.hom_ext e.inv_hom_id⟩
  intro i j W hi hj s
  have e : (homQgpCycle k g).g i j W hi hj = 1 := by
    subst g
    change homQgpRes (le_inf hi hj) ((homQgpE k i j).symm 1) = _
    rw [map_one, map_one]
  rw [e, one_mul]
  rfl

theorem hom_qat_zero (g : homQpiGlue k) (hg : g = 1)
    (W : (homQpsX k).Opens) (i : I₄) (hi : W ≤ homQgpOpen k i)
    (s : HomQgpR W) :
    (homQgpLocal (homQgpCycle k g)).coord i W hi
      ((homQatZero k g hg).hom.val.app (op W) s) = s := by
  change homQgpRes (le_inf le_rfl hi) (homQgpRes (show W ⊓ homQgpOpen k i ≤ W from inf_le_left) s) = _
  rw [hom_qgp_trans, hom_qgp_refl]

def homQatDualLine : (homQpsX k).Modules :=
  homQgpRealize k (homQgpData k a)⁻¹

def homQatDualFrame : HomQgpFrame (homQgpOpen k) (homQatDualLine k a) :=
  homQgpLocal (homQgpCycle k (homQgpData k a)⁻¹)

def homQatDualIso : homQatUnit (homQpsX k) ≅ homQatLine k a (homQatDualFrame k a) :=
  homQatZero k _
      (by rw [homQatDualFrame, hom_qgp_roundtrip, mul_inv_cancel])

def homQatEval : HomQatPair M (homQatDualLine k a) (homQatUnit (homQpsX k)) where
  app W :=
    { toFun := fun s => (homQgpOn W (homQatDualIso k a).symm).toLinearMap.comp
        ((homQatProd k a (homQatDualFrame k a)).app W s)
      map_add' := by
        intro s t
        rw [map_add, LinearMap.comp_add]
      map_smul' := by
        intro r s
        rw [map_smul, LinearMap.comp_smul]
        rfl }
  res W V e s t := by
    let p := homQatProd k a (homQatDualFrame k a)
    let f := (homQatDualIso k a).inv
    change homQgpMap _ e (f.val.app (op W) (p.app W s t)) =
      f.val.app (op V) (p.app V _ _)
    rw [← p.res]
    exact (PresheafOfModules.naturality_apply f.val (homOfLE e).op _).symm

theorem hom_qat_eval (i : I₄) (W : (homQpsX k).Opens) (hi : W ≤ homQgpOpen k i)
    (s : M.val.obj (op W)) (t : (homQatDualLine k a).val.obj (op W)) :
    (homQatEval k a).app W s t =
      (a.coord i W hi s * (homQatDualFrame k a).coord i W hi t : HomQgpR W) := by
  let b := homQatDualFrame k a
  let l := homQgpLocal (homQgpCycle k (homQgpData k a * homQgpData k b))
  let e := homQgpOn W (homQatDualIso k a)
  change e.symm (homQatValue k a b W s t) = _
  apply e.symm_apply_eq.mpr
  apply (l.coord i W hi).injective
  exact (hom_qat_value k a b W i hi s t).trans
    (hom_qat_zero k (homQgpData k a * homQgpData k (homQatDualFrame k a))
      (by rw [homQatDualFrame, hom_qgp_roundtrip, mul_inv_cancel])
      W i hi _).symm

theorem hom_qat_inverse_tensor : HomQatTensor (homQatEval k a) :=
  hom_qat_rank_one _ (hom_qgp_cover k) a (homQatDualFrame k a)
    (homQatTrivial (homQgpOpen k)) (hom_qat_eval k a)

theorem hom_qat_inverse (hm : HomQgpRankOne M) :
    letI := homQatGroup k
    homQatClass k (hom_qgp_rank (hom_qgp_cover k) (homQatDualFrame k a)) =
      (homQatClass k hm)⁻¹ := by
  letI := homQatGroup k
  apply (homQatComparison k).injective
  rw [map_inv, hom_qat_class k hm a, hom_qgp_inv]
  exact hom_qat_bundle k (homQgpData k a)⁻¹

theorem hom_qat_one :
    letI := homQatGroup k
    homQatClass k (hom_qgp_rank (hom_qgp_cover k) (homQatTrivial (homQgpOpen k))) = 1 := by
  letI := homQatGroup k
  apply (homQatComparison k).injective
  rw [map_one]
  have h : homQgpBundle k 1 = 1 := by
    apply (homQgpEquiv k).injective
    rw [hom_qgp_bundle, map_one, map_one]
  rw [← h]
  exact Quotient.sound (show Nonempty (homQatUnit (homQpsX k) ≅ homQgpRealize k 1) from
    ⟨homQatZero k 1 rfl⟩)

end Dual
end
end Manin
