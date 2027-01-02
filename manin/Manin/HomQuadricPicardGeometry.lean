import Manin.HomQuadricFiberCharacters
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The Picard geometry of X = ℙ¹ × ℙ¹ with the diagonal D, and of U = X ∖ D = T\SL₂ (Proposition 1.1
and §13 of arXiv:2612.37749v1, for this example).

X is covered by four charts p_c ≠ 0, q_d ≠ 0. Everything is stated with the rings of functions on the charts
and their intersections, inside the function field F = k(x, y), where x = p₁/p₀ and y = q₁/q₀.

* `HomQpgCech`: cocycles of units modulo coboundaries. `HomQpgInvertible`: invertible subsheaves of the
  constant sheaf F modulo principal ones. Both are ℤ² for X, by the bidegree, and ℤ for U.
* The extensions to X of `HomOhcDiagonal` and `HomOhcLine` have the bidegrees (1, 1) and (−1, 0). This is
  derived from their frames at points and from the section x₀y₁ − x₁y₀ with divisor D.
* Restriction from X to U is (a, b) ↦ b − a. This is also the exponent of the stabilizer T at the base
  point on the fiber of 𝒪(a, b), which agrees with `HomQuadricFiberCharacters`.

Mathlib has no Picard group of a scheme. That the groups above are Pic(X) and Pic(U) is not proved here,
and Proposition 1.1 is not claimed. -/

namespace Manin

section Cover

open Function Set
open scoped Pointwise

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- Data modelled on the rings of a cover of an integral scheme by affine open sets V_i, all inside the
function field F: `ring i j` stands for the functions on V_i ∩ V_j, and `ring i i` for those on V_i.
No geometric condition is imposed. -/
structure HomQpgCover (k F ι : Type*) [Field k] [Field F] [Algebra k F] where
  ring : ι → ι → Subalgebra k F
  left : ∀ i j, ring i i ≤ ring i j
  right : ∀ i j, ring j j ≤ ring i j

/-- The units of a subring T of F, as a subgroup of Fˣ. -/
def homQpgUnits (T : Subalgebra k F) : Subgroup Fˣ where
  carrier := {u | (u : F) ∈ T ∧ ((u⁻¹ : Fˣ) : F) ∈ T}
  one_mem' := by simp [T.one_mem]
  mul_mem' {u v} hu hv := by
    refine ⟨by simpa using T.mul_mem hu.1 hv.1, ?_⟩
    rw [mul_inv, Units.val_mul]
    exact T.mul_mem hu.2 hv.2
  inv_mem' {u} hu := ⟨hu.2, by simpa using hu.1⟩

/-- Membership in the unit group. -/
theorem hom_qpg_units_mem {T : Subalgebra k F} {u : Fˣ} :
    u ∈ homQpgUnits T ↔ (u : F) ∈ T ∧ ((u⁻¹ : Fˣ) : F) ∈ T := Iff.rfl

/-- A larger ring has more units. -/
theorem hom_qpg_units_mono {T T' : Subalgebra k F} (h : T ≤ T') :
    homQpgUnits T ≤ homQpgUnits T' := fun _ hu => ⟨h hu.1, h hu.2⟩

/-- The coboundary (h_i) ↦ (h_j / h_i). -/
def homQpgDelta (F ι : Type*) [Field F] : (ι → Fˣ) →* (ι → ι → Fˣ) where
  toFun h i j := h j / h i
  map_one' := by funext i j; simp
  map_mul' h h' := by funext i j; simp [mul_div_mul_comm]

/-- The coboundary, by components. -/
@[simp] theorem hom_qpg_delta_apply (h : ι → Fˣ) (i j : ι) :
    homQpgDelta F ι h i j = h j / h i := rfl

/-- The 1-cocycles of units: g_ij is a unit on V_i ∩ V_j, and g_ij g_jl = g_il. These are
the transition functions e_j = g_ij e_i of frames e_i of a line bundle over the V_i. -/
def homQpgCocycles (S : HomQpgCover k F ι) : Subgroup (ι → ι → Fˣ) where
  carrier := {g | (∀ i j, g i j ∈ homQpgUnits (S.ring i j)) ∧ ∀ i j l, g i j * g j l = g i l}
  one_mem' := ⟨fun _ _ => one_mem _, fun _ _ _ => mul_one _⟩
  mul_mem' {g h} hg hh := ⟨fun i j => mul_mem (hg.1 i j) (hh.1 i j), fun i j l => by
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, hg.2, hh.2]⟩
  inv_mem' {g} hg := ⟨fun i j => inv_mem (hg.1 i j), fun i j l => by
    simp only [Pi.inv_apply]
    rw [← mul_inv, hg.2]⟩

/-- The coboundaries h_j / h_i of units h_i on the V_i, that is, changes of frames. -/
def homQpgCoboundaries (S : HomQpgCover k F ι) : Subgroup (ι → ι → Fˣ) :=
  (Subgroup.pi univ fun i => homQpgUnits (S.ring i i)).map (homQpgDelta F ι)

/-- Coboundaries are given by units on the V_i. -/
theorem hom_qpg_coboundaries_mem {S : HomQpgCover k F ι} {g : ι → ι → Fˣ} :
    g ∈ homQpgCoboundaries S ↔
      ∃ h : ι → Fˣ, (∀ i, h i ∈ homQpgUnits (S.ring i i)) ∧ homQpgDelta F ι h = g := by
  simp [homQpgCoboundaries, Subgroup.mem_map, Subgroup.mem_pi]

/-- Every coboundary is a cocycle. -/
theorem hom_qpg_coboundaries_le (S : HomQpgCover k F ι) :
    homQpgCoboundaries S ≤ homQpgCocycles S := by
  intro g hg
  obtain ⟨h, hh, rfl⟩ := hom_qpg_coboundaries_mem.1 hg
  exact ⟨fun i j => div_mem (hom_qpg_units_mono (S.right i j) (hh j))
    (hom_qpg_units_mono (S.left i j) (hh i)), fun i j l => by simp⟩

/-- The first Čech group of the units for the cover. On paper it is the group of line
bundles which are trivial on every V_i. -/
abbrev HomQpgCech (S : HomQpgCover k F ι) :=
  homQpgCocycles S ⧸ (homQpgCoboundaries S).subgroupOf (homQpgCocycles S)

/-- The class of a cocycle. -/
abbrev homQpgClass (S : HomQpgCover k F ι) : homQpgCocycles S →* HomQpgCech S :=
  QuotientGroup.mk' _

/-! ### Invertible submodules of the function field -/

/-- A T-module generated by a T'-span is the T-span, for T' ≤ T. -/
theorem hom_qpg_span_span {T T' : Subalgebra k F} (h : T ≤ T') (s : Set F) :
    Submodule.span T' (Submodule.span T s : Set F) = Submodule.span T' s := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_mono Submodule.subset_span)
  refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ => Submodule.add_mem _) (fun a y _ hy => ?_) hx
  exact Submodule.smul_mem _ (⟨a, h a.2⟩ : T') hy

/-- Restriction to a smaller open set: a T-submodule of F generates a T'-submodule. -/
def homQpgExtend {T T' : Subalgebra k F} (h : T ≤ T') : Submodule T F →* Submodule T' F where
  toFun J := Submodule.span T' (J : Set F)
  map_one' := by
    rw [Submodule.one_eq_span_one_set, hom_qpg_span_span h, Submodule.one_eq_span_one_set]
  map_mul' J K := by
    rw [Submodule.mul_eq_span_mul_set, hom_qpg_span_span h, Submodule.span_mul_span]

/-- The invertible T-module f·T ⊂ F, for f ∈ Fˣ. -/
def homQpgSpan (T : Subalgebra k F) : Fˣ →* (Submodule T F)ˣ :=
  Units.map
    { toFun := fun x => Submodule.span T {x}
      map_one' := Submodule.one_eq_span.symm
      map_mul' := fun x y => by rw [Submodule.span_mul_span, singleton_mul_singleton] }

/-- The submodule f·T. -/
@[simp] theorem hom_qpg_span_val (T : Subalgebra k F) (f : Fˣ) :
    (homQpgSpan T f : Submodule T F) = Submodule.span T {(f : F)} := rfl

/-- f·T = T exactly if f is a unit of T. -/
theorem hom_qpg_span_eq_one {T : Subalgebra k F} {f : Fˣ} :
    homQpgSpan T f = 1 ↔ f ∈ homQpgUnits T := by
  rw [Units.ext_iff, hom_qpg_span_val, Units.val_one, Submodule.one_eq_span_one_set]
  constructor
  · intro h
    have h1 : (f : F) ∈ Submodule.span T (1 : Set F) := h ▸ Submodule.mem_span_singleton_self _
    have h2 : (1 : F) ∈ Submodule.span T {(f : F)} := h ▸ Submodule.subset_span rfl
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2
    have ha' : (a : F) * 1 = f := ha
    have hb' : (b : F) * f = 1 := hb
    refine ⟨by rw [← ha', mul_one]; exact a.2, ?_⟩
    rw [Units.val_inv_eq_inv_val, ← eq_inv_of_mul_eq_one_left hb']
    exact b.2
  · intro h
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ rfl
      exact Submodule.mem_span_singleton.2 ⟨⟨f, h.1⟩, mul_one (f : F)⟩
    · rintro _ rfl
      exact Submodule.mem_span_singleton.2 ⟨⟨_, h.2⟩, f.inv_mul⟩

/-- Restriction of f·T. -/
theorem hom_qpg_extend_span {T T' : Subalgebra k F} (h : T ≤ T') (f : Fˣ) :
    Units.map (homQpgExtend h) (homQpgSpan T f) = homQpgSpan T' f :=
  Units.ext (hom_qpg_span_span h _)

/-- The invertible subsheaves of the constant sheaf F for the cover: an invertible submodule I_i of
F over the ring of every V_i, with the same restriction to V_i ∩ V_j from both sides. -/
def homQpgSheaves (S : HomQpgCover k F ι) : Subgroup (∀ i, (Submodule (S.ring i i) F)ˣ) where
  carrier := {I | ∀ i j, Units.map (homQpgExtend (S.left i j)) (I i) =
    Units.map (homQpgExtend (S.right i j)) (I j)}
  one_mem' _ _ := by simp
  mul_mem' hI hJ i j := by simp only [Pi.mul_apply, map_mul, hI i j, hJ i j]
  inv_mem' hI i j := by simp only [Pi.inv_apply, map_inv, hI i j]

/-- The principal subsheaf f·𝒪. It is isomorphic to 𝒪. -/
def homQpgPrincipal (S : HomQpgCover k F ι) : Fˣ →* homQpgSheaves S where
  toFun f := ⟨fun i => homQpgSpan (S.ring i i) f, fun i j => by simp only [hom_qpg_extend_span]⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' f g := Subtype.ext (funext fun _ => map_mul _ f g)

/-- The group of invertible subsheaves is commutative, so the principal ones are a normal subgroup. -/
instance homQpgPrincipalNormal (S : HomQpgCover k F ι) : (homQpgPrincipal S).range.Normal :=
  ⟨fun I hI J => by
    have h : J * I = I * J := Subtype.ext (funext fun i => Units.ext (mul_comm _ _))
    rwa [h, mul_inv_cancel_right]⟩

/-- Invertible subsheaves of the constant sheaf F modulo the principal ones. On paper two such
subsheaves are isomorphic exactly if they differ by a factor f ∈ Fˣ. -/
abbrev HomQpgInvertible (S : HomQpgCover k F ι) :=
  homQpgSheaves S ⧸ (homQpgPrincipal S).range

/-- The invertible submodules of F over T are the f·T. On paper this says that line bundles on
Spec T are trivial, for an integral domain T with fraction field F. -/
def HomQpgTrivial (T : Subalgebra k F) : Prop := Surjective (homQpgSpan T)

/-- Families (f_i) with f_j / f_i a unit on V_i ∩ V_j. -/
def homQpgData (S : HomQpgCover k F ι) : Subgroup (ι → Fˣ) :=
  (homQpgCocycles S).comap (homQpgDelta F ι)

/-- The subsheaf which is f_i·𝒪 on V_i. -/
def homQpgDataSheaf (S : HomQpgCover k F ι) : homQpgData S →* homQpgSheaves S where
  toFun f := ⟨fun i => homQpgSpan (S.ring i i) (f.1 i), fun i j => by
    have h1 : f.1 j / f.1 i ∈ homQpgUnits (S.ring i j) := f.2.1 i j
    have h2 := hom_qpg_span_eq_one.2 h1
    rw [map_div, div_eq_one] at h2
    rw [hom_qpg_extend_span, hom_qpg_extend_span, h2]⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

/-- The transition functions f_j / f_i of that subsheaf, for the frames f_i. -/
def homQpgDataCocycle (S : HomQpgCover k F ι) : homQpgData S →* homQpgCocycles S where
  toFun f := ⟨homQpgDelta F ι f.1, f.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The two kernels agree: both consist of the c·(units). -/
theorem hom_qpg_ker_eq [Nonempty ι] (S : HomQpgCover k F ι) :
    ((QuotientGroup.mk' (homQpgPrincipal S).range).comp (homQpgDataSheaf S)).ker =
      ((homQpgClass S).comp (homQpgDataCocycle S)).ker := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  ext f
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, hom_qpg_coboundaries_mem]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => f.1 i / c, fun i => ?_, ?_⟩
    · rw [← hom_qpg_span_eq_one, map_div, div_eq_one]
      exact (congrFun (congrArg Subtype.val hc) i).symm
    · funext i j
      exact div_div_div_cancel_right _ _ _
  · rintro ⟨h, hh, he⟩
    refine ⟨f.1 o / h o, Subtype.ext (funext fun i => ?_)⟩
    have h1 : h i / h o = f.1 i / f.1 o := congrFun (congrFun he o) i
    have h2 : f.1 i = f.1 o / h o * h i := by
      rw [div_mul_eq_mul_div, mul_div_assoc, h1, mul_div_cancel]
    show homQpgSpan _ (f.1 o / h o) = homQpgSpan _ (f.1 i)
    rw [h2, map_mul, hom_qpg_span_eq_one.2 (hh i), mul_one]

/-- **Invertible subsheaves and cocycles.** If the invertible modules over every V_i are
principal, then the group of invertible subsheaves modulo principal ones is the Čech group of the
cover. The subsheaf with the generators f_i corresponds to the cocycle f_j / f_i. -/
theorem hom_qpg_invertible_equiv [Nonempty ι] (S : HomQpgCover k F ι)
    (hS : ∀ i, HomQpgTrivial (S.ring i i)) :
    ∃ e : HomQpgInvertible S ≃* HomQpgCech S, ∀ f : homQpgData S,
      e (QuotientGroup.mk (homQpgDataSheaf S f)) = homQpgClass S (homQpgDataCocycle S f) := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  have h1 : Surjective ((QuotientGroup.mk' (homQpgPrincipal S).range).comp (homQpgDataSheaf S)) := by
    intro x
    obtain ⟨I, rfl⟩ := QuotientGroup.mk'_surjective _ x
    choose f hf using fun i => hS i (I.1 i)
    refine ⟨⟨f, fun i j => ?_, fun i j l => by simp⟩,
      congrArg (QuotientGroup.mk' (homQpgPrincipal S).range) (Subtype.ext (funext hf))⟩
    have h2 := I.2 i j
    rw [← hf, ← hf, hom_qpg_extend_span, hom_qpg_extend_span] at h2
    exact hom_qpg_span_eq_one.1 (by rw [hom_qpg_delta_apply, map_div, h2, div_self'])
  have h3 : Surjective ((homQpgClass S).comp (homQpgDataCocycle S)) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    have h4 : homQpgDelta F ι (g.1 o) = g.1 := by
      funext i j
      rw [hom_qpg_delta_apply, div_eq_iff_eq_mul, mul_comm]
      exact (g.2.2 o i j).symm
    exact ⟨⟨g.1 o, show homQpgDelta F ι (g.1 o) ∈ _ from h4 ▸ g.2⟩,
      congrArg (homQpgClass S) (Subtype.ext h4)⟩
  refine ⟨((QuotientGroup.quotientKerEquivOfSurjective _ h1).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (hom_qpg_ker_eq S))).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ h3), fun f => ?_⟩
  have h5 : (QuotientGroup.quotientKerEquivOfSurjective _ h1).symm
      (QuotientGroup.mk (homQpgDataSheaf S f)) = QuotientGroup.mk f :=
    (MulEquiv.symm_apply_eq _).2 rfl
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h5]
  rfl

/-! ### Invertible modules over a ring with greatest common divisors -/

/-- Greatest common divisors for finite sets of elements of F, with respect to T. -/
def HomQpgGcd (T : Subalgebra k F) : Prop :=
  ∀ s : Finset F, (∃ a ∈ s, a ≠ 0) → ∃ g : Fˣ, (∀ a ∈ s, a ∈ Submodule.span T {(g : F)}) ∧
    ∀ b : F, (∀ a ∈ s, a * b ∈ T) → (g : F) * b ∈ T

/-- If T has greatest common divisors, then every invertible T-submodule of F is principal. -/
theorem hom_qpg_gcd_trivial {T : Subalgebra k F} (hT : HomQpgGcd T) : HomQpgTrivial T := by
  intro I
  have h1 : (1 : F) ∈ (I : Submodule T F) * ((I⁻¹ : (Submodule T F)ˣ) : Submodule T F) := by
    rw [I.mul_inv]
    exact Submodule.one_le.1 le_rfl
  obtain ⟨s, s', hs, hs', h2⟩ := Submodule.mem_span_mul_finite_of_mem_mul h1
  have h3 : ∃ a ∈ s, a ≠ 0 := by
    by_contra h
    push_neg at h
    have h4 : Submodule.span T ((s : Set F) * (s' : Set F)) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, -, rfl⟩
      simp [h a ha]
    simpa using h4 h2
  obtain ⟨g, hg, hg'⟩ := hT s h3
  have h5 : (homQpgSpan T g : Submodule T F) *
      ((I⁻¹ : (Submodule T F)ˣ) : Submodule T F) = 1 := by
    refine le_antisymm ?_ (Submodule.one_le.2 ?_)
    · refine Submodule.mul_le.2 fun x hx b hb => ?_
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have h6 : (g : F) * b ∈ T := hg' b fun a ha => by
        have h7 : a * b ∈ (I : Submodule T F) * ((I⁻¹ : (Submodule T F)ˣ) : Submodule T F) :=
          Submodule.mul_mem_mul (hs ha) hb
        rw [I.mul_inv] at h7
        obtain ⟨y, hy⟩ := Submodule.mem_one.1 h7
        exact hy ▸ y.2
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.mem_one.2 ⟨⟨_, h6⟩, rfl⟩)
    · refine Submodule.span_le.2 ?_ h2
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.mul_mem_mul (hg a ha) (hs' hb)
  exact ⟨g, mul_right_cancel (b := I⁻¹) (by rw [mul_inv_cancel]; exact Units.ext h5)⟩

/-- A unique factorization domain with fraction field F has greatest common divisors. -/
theorem hom_qpg_ufd_gcd (T : Subalgebra k F) [UniqueFactorizationMonoid T] [IsFractionRing T F] :
    HomQpgGcd T := by
  classical
  intro s hs
  letI : NormalizationMonoid T := UniqueFactorizationMonoid.normalizationMonoid
  letI : NormalizedGCDMonoid T := UniqueFactorizationMonoid.toNormalizedGCDMonoid T
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors T) s
  have hd0 : ((d : T) : F) ≠ 0 := by
    simp
  have hr : ∀ a : F, ∃ r : T, a ∈ s → (r : F) = (d : T) * a := by
    intro a
    by_cases ha : a ∈ s
    · obtain ⟨r, hr⟩ := hd a ha
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose r hr using hr
  have hg0 : s.gcd r ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hs
    intro h
    have h1 := Finset.gcd_eq_zero_iff.1 h a ha
    have h2 := hr a ha
    rw [h1] at h2
    exact mul_ne_zero hd0 h0 h2.symm
  have hg0' : ((s.gcd r : T) : F) ≠ 0 := by simpa using hg0
  refine ⟨Units.mk0 (((s.gcd r : T) : F) / (d : T)) (div_ne_zero hg0' hd0), fun a ha => ?_,
    fun b hb => ?_⟩
  · obtain ⟨c, hc⟩ := Finset.gcd_dvd (f := r) ha
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    have h1 : ((s.gcd r : T) : F) * c = (d : T) * a := by rw [← hr a ha, hc]; rfl
    show (c : F) * (((s.gcd r : T) : F) / (d : T)) = a
    rw [← mul_div_assoc, mul_comm, h1, mul_div_cancel_left₀ _ hd0]
  · obtain ⟨n, m, hm, hb'⟩ : ∃ n m : T, (m : F) ≠ 0 ∧ b = (n : F) / m := by
      obtain ⟨n, m, hm, h⟩ := IsFractionRing.div_surjective (A := T) b
      exact ⟨n, m, by simpa using nonZeroDivisors.ne_zero hm, h.symm⟩
    have h1 : (d : T) * m ∣ s.gcd fun a => r a * n := by
      refine Finset.dvd_gcd fun a ha => ?_
      refine ⟨⟨a * b, hb a ha⟩, Subtype.ext ?_⟩
      show (r a : F) * n = ((d : T) : F) * m * (a * b)
      rw [hr a ha, hb']
      field_simp
      ring
    rw [Finset.gcd_mul_right] at h1
    obtain ⟨c, hc⟩ := h1.trans (mul_dvd_mul_left _ (normalize_associated n).dvd)
    have h2 : ((s.gcd r : T) : F) * n = (d : T) * m * c := congrArg Subtype.val hc
    have h3 : ((s.gcd r : T) : F) / (d : T) * b = c := by
      rw [hb', div_mul_div_comm, h2, mul_div_cancel_left₀ _ (mul_ne_zero hd0 hm)]
    show ((s.gcd r : T) : F) / (d : T) * b ∈ T
    rw [h3]
    exact c.2

end Cover

section Laurent

open Function Set

variable {k : Type*} [Field k]

/-- The Laurent ring k[x^±, y^±], with the monomial x^a y^b at the exponent (a, b). -/
abbrev HomQpgLaurent (k : Type*) [Field k] := AddMonoidAlgebra k (ℤ × ℤ)

/-- The monomial x^a y^b as a unit. -/
noncomputable def homQpgMono (k : Type*) [Field k] : Multiplicative (ℤ × ℤ) →* (HomQpgLaurent k)ˣ :=
  MonoidHom.toHomUnits (AddMonoidAlgebra.of k (ℤ × ℤ))

/-- The monomial as an element. -/
theorem hom_qpg_mono_val (d : ℤ × ℤ) :
    (homQpgMono k (.ofAdd d) : HomQpgLaurent k) = AddMonoidAlgebra.single d 1 := rfl

/-- The constants as units. -/
noncomputable def homQpgConst (k : Type*) [Field k] : kˣ →* (HomQpgLaurent k)ˣ :=
  Units.map (algebraMap k (HomQpgLaurent k)).toMonoidHom

/-- c·x^a·y^b. -/
theorem hom_qpg_const_mono (c : kˣ) (d : ℤ × ℤ) :
    ((homQpgConst k c * homQpgMono k (.ofAdd d) : (HomQpgLaurent k)ˣ) : HomQpgLaurent k) =
      AddMonoidAlgebra.single d (c : k) := by
  show algebraMap k (HomQpgLaurent k) c * AddMonoidAlgebra.single d 1 = _
  rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **Units of the Laurent ring.** Every unit of k[x^±, y^±] is c·x^a·y^b with c ∈ kˣ. -/
theorem hom_qpg_laurent_units (u : (HomQpgLaurent k)ˣ) :
    ∃ (c : kˣ) (d : ℤ × ℤ), u = homQpgConst k c * homQpgMono k (.ofAdd d) := by
  classical
  have huv : (u : HomQpgLaurent k) * ((u⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k) = 1 := u.mul_inv
  have hsum : ∀ a b, UniqueAdd (u : HomQpgLaurent k).support
      ((u⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k).support a b →
      a ∈ (u : HomQpgLaurent k).support →
      b ∈ ((u⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k).support → a + b = 0 := by
    intro a b h ha hb
    have h1 := AddMonoidAlgebra.mul_apply_add_eq_mul_of_uniqueAdd h
    rw [huv, AddMonoidAlgebra.one_def] at h1
    by_contra h2
    rw [Finsupp.single_eq_of_ne (Ne.symm h2)] at h1
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) h1.symm
  have hcard : ¬ 1 < (u : HomQpgLaurent k).support.card *
      ((u⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k).support.card := by
    intro h
    obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card h
    rw [Finset.mem_product] at hp hq
    have h3 := h1 hq.1 hq.2 ((hsum _ _ h2 hq.1 hq.2).trans (hsum _ _ h1 hp.1 hp.2).symm)
    exact hpq (Prod.ext h3.1.symm h3.2.symm)
  have hu0 : (u : HomQpgLaurent k).support.card ≠ 0 := by
    rw [Finset.card_ne_zero, Finsupp.support_nonempty_iff]
    exact u.ne_zero
  have hv0 : ((u⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k).support.card ≠ 0 := by
    rw [Finset.card_ne_zero, Finsupp.support_nonempty_iff]
    exact (u⁻¹).ne_zero
  have h1 : (u : HomQpgLaurent k).support.card = 1 := by
    have : (u : HomQpgLaurent k).support.card ≤ (u : HomQpgLaurent k).support.card *
        ((u⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k).support.card :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hv0)
    omega
  obtain ⟨d, c, hc, h2⟩ := Finsupp.card_support_eq_one'.1 h1
  exact ⟨Units.mk0 c hc, d, Units.ext (h2.trans (hom_qpg_const_mono (Units.mk0 c hc) d).symm)⟩

/-- The constant and the exponent of c·x^a·y^b are unique. -/
theorem hom_qpg_const_mono_inj {c c' : kˣ} {d d' : ℤ × ℤ}
    (h : homQpgConst k c * homQpgMono k (.ofAdd d) = homQpgConst k c' * homQpgMono k (.ofAdd d')) :
    c = c' ∧ d = d' := by
  have h1 := congrArg Units.val h
  rw [hom_qpg_const_mono, hom_qpg_const_mono] at h1
  rcases (Finsupp.single_eq_single_iff _ _ _ _).1 h1 with h2 | h2
  · exact ⟨Units.ext h2.2, h2.1⟩
  · exact absurd h2.1 c.ne_zero

/-! ### The charts -/

/-- The sign condition on one exponent n for the charts c and c' of ℙ¹. On chart 0 the coordinate
is x = p₁/p₀, and n ≥ 0. On chart 1 it is x⁻¹, and n ≤ 0. On the overlap n is arbitrary. -/
def HomQpgSide (c c' : Fin 2) (n : ℤ) : Prop :=
  (c = 0 → c' = 0 → 0 ≤ n) ∧ (c = 1 → c' = 1 → n ≤ 0)

/-- The sign of the coordinate on a chart of ℙ¹. -/
def homQpgSign (c : Fin 2) : ℤ := 1 - 2 * (c : ℕ)

/-- The ring of functions on the chart i = (c, d) of ℙ¹ × ℙ¹, where p_c ≠ 0 and q_d ≠ 0. It is the
polynomial ring in x^{±1} and y^{±1}, with the signs of the chart. -/
noncomputable def homQpgChart (k : Type*) [Field k] (i : Fin 2 × Fin 2) : Subalgebra k (HomQpgLaurent k) :=
  Algebra.adjoin k {AddMonoidAlgebra.single (homQpgSign i.1, 0) 1,
    AddMonoidAlgebra.single (0, homQpgSign i.2) 1}

/-- The ring of functions on the intersection of two charts. Since ℙ¹ × ℙ¹ is separated, it is
generated by the rings of the two charts. -/
noncomputable def homQpgOverlap (k : Type*) [Field k] (i j : Fin 2 × Fin 2) :
    Subalgebra k (HomQpgLaurent k) :=
  homQpgChart k i ⊔ homQpgChart k j

/-- Laurent polynomials with exponents that satisfy the sign conditions of i and j. -/
noncomputable def homQpgCone (k : Type*) [Field k] (i j : Fin 2 × Fin 2) :
    Subalgebra k (HomQpgLaurent k) where
  carrier := {f | ∀ m ∈ f.support, HomQpgSide i.1 j.1 m.1 ∧ HomQpgSide i.2 j.2 m.2}
  mul_mem' {f g} hf hg m hm := by
    classical
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_mul f g hm)
    have h1 := hf a ha
    have h2 := hg b hb
    simp only [HomQpgSide, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    exact ⟨⟨fun h h' => add_nonneg (h1.1.1 h h') (h2.1.1 h h'),
      fun h h' => add_nonpos (h1.1.2 h h') (h2.1.2 h h')⟩,
      ⟨fun h h' => add_nonneg (h1.2.1 h h') (h2.2.1 h h'),
      fun h h' => add_nonpos (h1.2.2 h h') (h2.2.2 h h')⟩⟩
  add_mem' {f g} hf hg m hm := by
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h
    · exact hf m h
    · exact hg m h
  algebraMap_mem' c m hm := by
    have h1 : m = 0 := by
      have h2 := Finsupp.support_single_subset hm
      simpa using h2
    subst h1
    exact ⟨⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩, ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩⟩

/-- Monomials in the cone. -/
theorem hom_qpg_cone_single {i j : Fin 2 × Fin 2} {m : ℤ × ℤ} {c : k} (hc : c ≠ 0) :
    (AddMonoidAlgebra.single m c : HomQpgLaurent k) ∈ homQpgCone k i j ↔
      HomQpgSide i.1 j.1 m.1 ∧ HomQpgSide i.2 j.2 m.2 := by
  constructor
  · intro h
    exact h m (by rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact hc)
  · intro h m' hm'
    have h1 := Finsupp.support_single_subset hm'
    rw [Finset.mem_singleton] at h1
    exact h1 ▸ h

/-- A power of the coordinate of a chart: x^n is in the ring if n has the sign of the chart. -/
theorem hom_qpg_chart_single (i : Fin 2 × Fin 2) (a b : ℕ) :
    (AddMonoidAlgebra.single (homQpgSign i.1 * a, homQpgSign i.2 * b) 1 : HomQpgLaurent k) ∈
      homQpgChart k i := by
  have h1 : (AddMonoidAlgebra.single (homQpgSign i.1 * a, homQpgSign i.2 * b) 1 :
      HomQpgLaurent k) = AddMonoidAlgebra.single (homQpgSign i.1, 0) 1 ^ a *
        AddMonoidAlgebra.single (0, homQpgSign i.2) 1 ^ b := by
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
    simp [mul_comm]
  rw [h1]
  have h2 : (AddMonoidAlgebra.single (homQpgSign i.1, 0) 1 : HomQpgLaurent k) ∈ homQpgChart k i :=
    Algebra.subset_adjoin (mem_insert _ _)
  have h3 : (AddMonoidAlgebra.single (0, homQpgSign i.2) 1 : HomQpgLaurent k) ∈ homQpgChart k i :=
    Algebra.subset_adjoin (mem_insert_of_mem _ (mem_singleton _))
  exact mul_mem (pow_mem h2 _) (pow_mem h3 _)

/-- One exponent with the sign conditions of c and c' is a sum of exponents of the two charts. -/
theorem hom_qpg_side_split {c c' : Fin 2} {n : ℤ} (h : HomQpgSide c c' n) :
    ∃ a b : ℕ, n = homQpgSign c * a + homQpgSign c' * b := by
  have hc : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  have hs0 : homQpgSign 0 = 1 := by decide
  have hs1 : homQpgSign 1 = -1 := by decide
  rcases hc c with rfl | rfl <;> rcases hc c' with rfl | rfl
  · have h1 : 0 ≤ n := h.1 rfl rfl
    exact ⟨n.toNat, 0, by rw [hs0]; omega⟩
  · exact ⟨n.toNat, (-n).toNat, by rw [hs0, hs1]; omega⟩
  · exact ⟨(-n).toNat, n.toNat, by rw [hs0, hs1]; omega⟩
  · have h1 : n ≤ 0 := h.2 rfl rfl
    exact ⟨(-n).toNat, 0, by rw [hs1]; omega⟩

/-- **The ring of an overlap by exponents.** -/
theorem hom_qpg_overlap_eq (i j : Fin 2 × Fin 2) : homQpgOverlap k i j = homQpgCone k i j := by
  have hc : ∀ c c' : Fin 2, HomQpgSide c c' (homQpgSign c) ∧ HomQpgSide c c' (homQpgSign c') ∧
      HomQpgSide c c' 0 := by
    unfold HomQpgSide homQpgSign; decide
  apply le_antisymm
  · refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_) <;>
      rintro _ (rfl | rfl) <;> refine (hom_qpg_cone_single one_ne_zero).2 ⟨?_, ?_⟩ <;>
      first
        | exact (hc _ _).1
        | exact (hc _ _).2.1
        | exact (hc _ _).2.2
  · intro f hf
    rw [← f.sum_single]
    refine sum_mem fun m hm => ?_
    obtain ⟨h1, h2⟩ := hf m hm
    obtain ⟨a, b, hab⟩ := hom_qpg_side_split h1
    obtain ⟨a', b', hab'⟩ := hom_qpg_side_split h2
    have h3 : (AddMonoidAlgebra.single m (f m) : HomQpgLaurent k) = f m •
        ((AddMonoidAlgebra.single (homQpgSign i.1 * a, homQpgSign i.2 * a') 1 : HomQpgLaurent k) *
          AddMonoidAlgebra.single (homQpgSign j.1 * b, homQpgSign j.2 * b') 1) := by
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.smul_single]
      simp only [Prod.mk_add_mk, ← hab, ← hab', smul_eq_mul, mul_one]
    rw [h3]
    exact Subalgebra.smul_mem _ (mul_mem ((le_sup_left : homQpgChart k i ≤ _)
      (hom_qpg_chart_single i a a')) ((le_sup_right : homQpgChart k j ≤ _)
      (hom_qpg_chart_single j b b'))) _

/-- The ring of a chart is that of its overlap with itself. -/
theorem hom_qpg_overlap_self (i : Fin 2 × Fin 2) : homQpgOverlap k i i = homQpgChart k i := sup_idem _

/-! ### The equation of the diagonal -/

/-- The exponent (c, d) of the chart i. -/
def homQpgVec (i : Fin 2 × Fin 2) : ℤ × ℤ := ((i.1 : ℕ), (i.2 : ℕ))

/-- The exponent of the transition function from chart i to chart j in bidegree n. -/
def homQpgShift (n : ℤ × ℤ) (i j : Fin 2 × Fin 2) : ℤ × ℤ :=
  (n.1 * ((homQpgVec j).1 - (homQpgVec i).1), n.2 * ((homQpgVec j).2 - (homQpgVec i).2))

/-- The diagonal section x₀y₁ − x₁y₀ divided by x₀y₀, that is y − x. -/
noncomputable def homQpgDiag (k : Type*) [Field k] : HomQpgLaurent k :=
  AddMonoidAlgebra.single (0, 1) 1 - AddMonoidAlgebra.single (1, 0) 1

/-- **The local equation of D on the chart i = (c, d)**: the section x₀y₁ − x₁y₀ divided by the
frame x_c·y_d of 𝒪(1, 1). -/
noncomputable def homQpgLocal (k : Type*) [Field k] (i : Fin 2 × Fin 2) : HomQpgLaurent k :=
  homQpgDiag k * homQpgMono k (.ofAdd (-homQpgVec i))

/-- The local equation, as a difference of two monomials. -/
theorem hom_qpg_local_eq (i : Fin 2 × Fin 2) : homQpgLocal k i =
    AddMonoidAlgebra.single (-(homQpgVec i).1, 1 - (homQpgVec i).2) 1 -
      AddMonoidAlgebra.single (1 - (homQpgVec i).1, -(homQpgVec i).2) 1 := by
  rw [homQpgLocal, homQpgDiag, hom_qpg_mono_val, sub_mul, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 2 <;> ext <;> simp [sub_eq_add_neg]

/-- The local equation is a function on the chart. -/
theorem hom_qpg_local_mem (i : Fin 2 × Fin 2) : homQpgLocal k i ∈ homQpgChart k i := by
  have hc : ∀ c : Fin 2, HomQpgSide c c (-((c : ℕ) : ℤ)) ∧ HomQpgSide c c (1 - ((c : ℕ) : ℤ)) := by
    unfold HomQpgSide; decide
  rw [← hom_qpg_overlap_self, hom_qpg_overlap_eq, hom_qpg_local_eq]
  exact sub_mem ((hom_qpg_cone_single one_ne_zero).2 ⟨(hc _).1, (hc _).2⟩)
    ((hom_qpg_cone_single one_ne_zero).2 ⟨(hc _).2, (hc _).1⟩)

/-- Restriction to the diagonal, x ↦ t and y ↦ t. -/
noncomputable def homQpgRestrict (k : Type*) [Field k] :
    HomQpgLaurent k →ₐ[k] AddMonoidAlgebra k ℤ :=
  AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)

/-- Restriction of a monomial. -/
theorem hom_qpg_restrict_single (m : ℤ × ℤ) (c : k) :
    homQpgRestrict k (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single (m.1 + m.2) c :=
  Finsupp.mapDomain_single

/-- y − x divides exactly the functions which vanish on the diagonal. -/
theorem hom_qpg_restrict_eq_zero (f : HomQpgLaurent k) :
    homQpgRestrict k f = 0 ↔ homQpgDiag k ∣ f := by
  constructor
  · intro h
    let q := Ideal.Quotient.mkₐ k (Ideal.span {homQpgDiag k})
    let qm : HomQpgLaurent k →* (HomQpgLaurent k ⧸ Ideal.span {homQpgDiag k}) := q
    let s : AddMonoidAlgebra k ℤ →ₐ[k] HomQpgLaurent k :=
      AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl ℤ ℤ)
    have h1 : q (AddMonoidAlgebra.single (0, 1) 1) = q (AddMonoidAlgebra.single (1, 0) 1) :=
      Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
    have h2 : Units.map qm (homQpgMono k (.ofAdd (0, 1))) =
        Units.map qm (homQpgMono k (.ofAdd (1, 0))) := Units.ext h1
    have h3 : q = (q.comp s).comp (homQpgRestrict k) := by
      refine AddMonoidAlgebra.algHom_ext fun m => ?_
      show q _ = q (s (homQpgRestrict k _))
      rw [hom_qpg_restrict_single]
      have h4 : s (AddMonoidAlgebra.single (m.1 + m.2) 1) =
          AddMonoidAlgebra.single (m.1 + m.2, 0) 1 := Finsupp.mapDomain_single
      rw [h4]
      have h5 : Multiplicative.ofAdd m = .ofAdd ((1, 0) : ℤ × ℤ) ^ m.1 * .ofAdd (0, 1) ^ m.2 := by
        rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]; simp
      have h6 : Multiplicative.ofAdd (m.1 + m.2, (0 : ℤ)) =
          .ofAdd ((1, 0) : ℤ × ℤ) ^ m.1 * .ofAdd (1, 0) ^ m.2 := by
        rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]; simp
      have h7 : Units.map qm (homQpgMono k (.ofAdd m)) =
          Units.map qm (homQpgMono k (.ofAdd (m.1 + m.2, 0))) := by
        rw [h5, h6]
        simp only [map_mul, map_zpow, h2]
      exact congrArg Units.val h7
    have h8 : q f = 0 := by rw [h3, AlgHom.comp_apply, h, map_zero]
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h8)
  · rintro ⟨g, rfl⟩
    rw [map_mul, homQpgDiag, map_sub, hom_qpg_restrict_single, hom_qpg_restrict_single]
    simp

/-- y − x is a prime element of the Laurent ring. -/
theorem hom_qpg_diag_prime : Prime (homQpgDiag k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun a b h => ?_⟩
  · have h1 : (Finsupp.single (0, 1) 1 - Finsupp.single (1, 0) 1 : ℤ × ℤ →₀ k) (0, 1) = 0 :=
      congrArg (fun f : ℤ × ℤ →₀ k => f (0, 1)) h
    rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at h1
    simp at h1
  · have h1 := h.map (homQpgRestrict k)
    rw [(hom_qpg_restrict_eq_zero _).2 dvd_rfl] at h1
    exact not_isUnit_zero h1
  · rw [← hom_qpg_restrict_eq_zero, map_mul, mul_eq_zero] at h
    exact h.imp (hom_qpg_restrict_eq_zero _).1 (hom_qpg_restrict_eq_zero _).1

/-- Division by a binomial keeps a half plane ℓ ≥ 0, if ℓ = 0 at one exponent of the binomial and
ℓ > 0 at the other. -/
theorem hom_qpg_half_plane (ℓ : ℤ × ℤ →+ ℤ) {w w' : ℤ × ℤ} {ε ε' : k} (hw : ℓ w = 0)
    (hw' : 0 < ℓ w') (hε : ε ≠ 0) (f : HomQpgLaurent k)
    (h : ∀ m ∈ (f * (AddMonoidAlgebra.single w ε + AddMonoidAlgebra.single w' ε')).support,
      0 ≤ ℓ m) : ∀ m ∈ f.support, 0 ≤ ℓ m := by
  intro m0 hm0
  obtain ⟨m, hm, hmin⟩ := f.support.exists_min_image ℓ ⟨m0, hm0⟩
  refine le_trans ?_ (hmin m0 hm0)
  have h1 : f (m + w - w') = 0 := by
    by_contra h2
    have h3 := hmin _ (Finsupp.mem_support_iff.2 h2)
    rw [map_sub, map_add, hw] at h3
    omega
  have h4 : (f * (AddMonoidAlgebra.single w ε + AddMonoidAlgebra.single w' ε')) (m + w) =
      f m * ε := by
    rw [mul_add, Finsupp.add_apply]
    have h5 := AddMonoidAlgebra.mul_single_apply_aux f ε (x := w) (y := m) (z := m + w)
      fun a _ => add_left_inj w
    have h6 := AddMonoidAlgebra.mul_single_apply_aux f ε' (x := w') (y := m + w - w')
      (z := m + w) fun a _ => eq_sub_iff_add_eq.symm
    rw [h5, h6, h1, zero_mul, add_zero]
  have h7 := h (m + w) (Finsupp.mem_support_iff.2
    (by rw [h4]; exact mul_ne_zero (Finsupp.mem_support_iff.1 hm) hε))
  rwa [map_add, hw, add_zero] at h7

/-- If f times the local equation of D is a function on the overlap, so is f. -/
theorem hom_qpg_local_cancel (i j : Fin 2 × Fin 2) (f : HomQpgLaurent k)
    (h : f * homQpgLocal k i ∈ homQpgOverlap k i j) : f ∈ homQpgOverlap k i j := by
  rw [hom_qpg_overlap_eq] at h ⊢
  have e1 : homQpgLocal k i =
      AddMonoidAlgebra.single (-(homQpgVec i).1, 1 - (homQpgVec i).2) 1 +
        AddMonoidAlgebra.single (1 - (homQpgVec i).1, -(homQpgVec i).2) (-1) := by
    rw [hom_qpg_local_eq, sub_eq_add_neg]
    congr 1
    exact (Finsupp.single_neg _ _).symm
  have e2 := e1.trans (add_comm _ _)
  have n1 : (-1 : k) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have v1 : ∀ c, i.1 = c → (homQpgVec i).1 = (c : ℕ) := by rintro _ rfl; rfl
  have v2 : ∀ c, i.2 = c → (homQpgVec i).2 = (c : ℕ) := by rintro _ rfl; rfl
  intro m hm
  refine ⟨⟨fun hi hj => ?_, fun hi hj => ?_⟩, ⟨fun hi hj => ?_, fun hi hj => ?_⟩⟩
  · rw [e1] at h
    refine hom_qpg_half_plane (AddMonoidHom.fst ℤ ℤ) ?_ ?_ one_ne_zero f
      (fun m hm => (h m hm).1.1 hi hj) m hm <;> simp [v1 _ hi]
  · rw [e2] at h
    have := hom_qpg_half_plane (-AddMonoidHom.fst ℤ ℤ) ?_ ?_ n1 f
      (fun m hm => neg_nonneg.2 ((h m hm).1.2 hi hj)) m hm
    · exact neg_nonneg.1 this
    all_goals simp [v1 _ hi]
  · rw [e2] at h
    refine hom_qpg_half_plane (AddMonoidHom.snd ℤ ℤ) ?_ ?_ n1 f
      (fun m hm => (h m hm).2.1 hi hj) m hm <;> simp [v2 _ hi]
  · rw [e1] at h
    have := hom_qpg_half_plane (-AddMonoidHom.snd ℤ ℤ) ?_ ?_ one_ne_zero f
      (fun m hm => neg_nonneg.2 ((h m hm).2.2 hi hj)) m hm
    · exact neg_nonneg.1 this
    all_goals simp [v2 _ hi]

/-- **The ideal of D.** On the chart i, the functions that vanish on the diagonal are the multiples
of the local equation. So the section x₀y₁ − x₁y₀ vanishes on D with multiplicity one, and nowhere
else. -/
theorem hom_qpg_ideal (i : Fin 2 × Fin 2) (f : HomQpgLaurent k) (hf : f ∈ homQpgChart k i) :
    homQpgRestrict k f = 0 ↔ ∃ h ∈ homQpgChart k i, f = h * homQpgLocal k i := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := (hom_qpg_restrict_eq_zero f).1 h
    have h1 : homQpgDiag k * g = g * homQpgMono k (.ofAdd (homQpgVec i)) * homQpgLocal k i := by
      have h2 : (homQpgMono k (.ofAdd (homQpgVec i)) : HomQpgLaurent k) *
          homQpgMono k (.ofAdd (-homQpgVec i)) = 1 := by
        rw [ofAdd_neg, map_inv, Units.mul_inv]
      rw [homQpgLocal]
      linear_combination (-(homQpgDiag k * g)) * h2
    refine ⟨g * homQpgMono k (.ofAdd (homQpgVec i)), ?_, h1⟩
    rw [← hom_qpg_overlap_self] at hf ⊢
    exact hom_qpg_local_cancel i i _ (h1 ▸ hf)
  · rintro ⟨h, -, rfl⟩
    rw [hom_qpg_restrict_eq_zero]
    exact (Dvd.intro _ rfl).trans (dvd_mul_left _ h)

end Laurent

section Product

open Function Set

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
  [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

variable (k F) in
/-- The Laurent ring inside the function field. -/
noncomputable abbrev homQpgIncl : HomQpgLaurent k →ₐ[k] F :=
  IsScalarTower.toAlgHom k (HomQpgLaurent k) F

variable (k F) in
/-- The inclusion is injective. -/
theorem hom_qpg_incl_injective : Injective (homQpgIncl k F) :=
  IsFractionRing.injective (HomQpgLaurent k) F

variable (k F) in
/-- The inclusion on units. -/
noncomputable abbrev homQpgInclUnits : (HomQpgLaurent k)ˣ →* Fˣ :=
  Units.map (homQpgIncl k F : HomQpgLaurent k →* F)

variable (k F) in
/-- The inclusion on units is injective. -/
theorem hom_qpg_incl_units_injective : Injective (homQpgInclUnits k F) :=
  Units.map_injective (hom_qpg_incl_injective k F)

variable (F) in
/-- The rational function x^a y^b on ℙ¹ × ℙ¹. -/
noncomputable def homQpgX (k : Type*) [Field k] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] : Multiplicative (ℤ × ℤ) →* Fˣ :=
  (homQpgInclUnits k F).comp (homQpgMono k)

variable (F) in
/-- The constant functions in Fˣ. -/
noncomputable def homQpgC (k : Type*) [Field k] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] : kˣ →* Fˣ :=
  (homQpgInclUnits k F).comp (homQpgConst k)

/-- Uniqueness of the constant and the exponent, in F. -/
theorem hom_qpg_X_inj {c c' : kˣ} {d d' : ℤ × ℤ}
    (h : homQpgC F k c * homQpgX F k (.ofAdd d) = homQpgC F k c' * homQpgX F k (.ofAdd d')) :
    c = c' ∧ d = d' := by
  refine hom_qpg_const_mono_inj (hom_qpg_incl_units_injective k F ?_)
  rw [map_mul, map_mul]
  exact h

variable (k F) in
/-- **The cover of X = ℙ¹ × ℙ¹** by the four charts p_c ≠ 0, q_d ≠ 0, in the function field. -/
noncomputable def homQpgX4 : HomQpgCover k F (Fin 2 × Fin 2) where
  ring i j := (homQpgOverlap k i j).map (homQpgIncl k F)
  left i j := Subalgebra.map_mono (by rw [hom_qpg_overlap_self]; exact le_sup_left)
  right i j := Subalgebra.map_mono (by rw [hom_qpg_overlap_self]; exact le_sup_right)

/-- Membership in the rings of the cover. -/
theorem hom_qpg_ring_mem {i j : Fin 2 × Fin 2} {f : HomQpgLaurent k} :
    homQpgIncl k F f ∈ (homQpgX4 k F).ring i j ↔ f ∈ homQpgOverlap k i j := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact hom_qpg_incl_injective k F h ▸ hg
  · exact fun h => ⟨f, h, rfl⟩

/-- Constants are units. -/
theorem hom_qpg_C_unit (i j : Fin 2 × Fin 2) (c : kˣ) :
    homQpgC F k c ∈ homQpgUnits ((homQpgX4 k F).ring i j) :=
  ⟨hom_qpg_ring_mem.2 (Subalgebra.algebraMap_mem _ (c : k)),
    hom_qpg_ring_mem.2 (Subalgebra.algebraMap_mem _ ((c⁻¹ : kˣ) : k))⟩

/-- An exponent is allowed in both directions if it is 0 in every coordinate where the two charts
agree. -/
theorem hom_qpg_X_unit {i j : Fin 2 × Fin 2} {d : ℤ × ℤ} :
    homQpgX F k (.ofAdd d) ∈ homQpgUnits ((homQpgX4 k F).ring i j) ↔
      (i.1 = j.1 → d.1 = 0) ∧ (i.2 = j.2 → d.2 = 0) := by
  have h0 : ∀ d : ℤ × ℤ, ((homQpgX F k (.ofAdd d) : Fˣ) : F) ∈ (homQpgX4 k F).ring i j ↔
      HomQpgSide i.1 j.1 d.1 ∧ HomQpgSide i.2 j.2 d.2 := fun d => by
    have h1 : ((homQpgX F k (.ofAdd d) : Fˣ) : F) =
        homQpgIncl k F (AddMonoidAlgebra.single d 1) := rfl
    rw [h1, hom_qpg_ring_mem, hom_qpg_overlap_eq, hom_qpg_cone_single one_ne_zero]
  have h2 : ∀ (c c' : Fin 2) (n : ℤ),
      HomQpgSide c c' n ∧ HomQpgSide c c' (-n) ↔ (c = c' → n = 0) := by
    intro c c' n
    have hc : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
    rcases hc c with rfl | rfl <;> rcases hc c' with rfl | rfl <;> simp [HomQpgSide] <;> omega
  rw [hom_qpg_units_mem, ← map_inv, ← ofAdd_neg, h0, h0, ← h2, ← h2]
  exact and_and_and_comm

/-- **Units on the overlaps**: c·x^a·y^b, with a = 0 (b = 0) if the charts agree in the first
(second) coordinate. -/
theorem hom_qpg_units_overlap {i j : Fin 2 × Fin 2} {u : Fˣ}
    (hu : u ∈ homQpgUnits ((homQpgX4 k F).ring i j)) :
    ∃ (c : kˣ) (d : ℤ × ℤ), u = homQpgC F k c * homQpgX F k (.ofAdd d) ∧
      (i.1 = j.1 → d.1 = 0) ∧ (i.2 = j.2 → d.2 = 0) := by
  obtain ⟨⟨f, hf, h1⟩, ⟨g, hg, h2⟩⟩ := id hu
  have h3 : f * g = 1 := hom_qpg_incl_injective k F (by
    rw [map_mul, map_one]
    exact (congrArg₂ (· * ·) h1 h2).trans u.mul_inv)
  obtain ⟨c, d, h4⟩ := hom_qpg_laurent_units (Units.mkOfMulEqOne f g h3)
  have h5 : u = homQpgC F k c * homQpgX F k (.ofAdd d) := by
    have h6 := congrArg (homQpgInclUnits k F) h4
    rw [map_mul] at h6
    exact (Units.ext h1.symm).trans h6
  refine ⟨c, d, h5, (hom_qpg_X_unit (k := k) (F := F)).1 ?_⟩
  rw [show homQpgX F k (.ofAdd d) = (homQpgC F k c)⁻¹ * u by rw [h5, inv_mul_cancel_left]]
  exact mul_mem (inv_mem (hom_qpg_C_unit i j c)) hu

/-- The units on a chart are the constants. -/
theorem hom_qpg_units_chart {i : Fin 2 × Fin 2} {u : Fˣ} :
    u ∈ homQpgUnits ((homQpgX4 k F).ring i i) ↔ ∃ c : kˣ, u = homQpgC F k c := by
  constructor
  · intro hu
    obtain ⟨c, d, h, h1, h2⟩ := hom_qpg_units_overlap hu
    have h3 : d = 0 := Prod.ext (h1 rfl) (h2 rfl)
    exact ⟨c, by rw [h, h3, ofAdd_zero, map_one, mul_one]⟩
  · rintro ⟨c, rfl⟩
    exact hom_qpg_C_unit i i c

/-! ### The cocycles of bidegree (a, b) -/

variable (k F) in
/-- **The transition functions of bidegree (a, b).** With the frames p_c^a·q_d^b of 𝒪(a, b), they are
g_ij = (p_c'/p_c)^a (q_d'/q_d)^b, for i = (c, d) and j = (c', d'). -/
noncomputable def homQpgTwistCocycle :
    Multiplicative (ℤ × ℤ) →* homQpgCocycles (homQpgX4 k F) where
  toFun n := ⟨fun i j => homQpgX F k (.ofAdd (homQpgShift n.toAdd i j)), fun i j => by
      refine hom_qpg_X_unit.2 ⟨fun h => ?_, fun h => ?_⟩ <;> simp [homQpgShift, homQpgVec, h],
    fun i j l => by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      ext <;> simp only [homQpgShift, Prod.fst_add, Prod.snd_add] <;> ring⟩
  map_one' := Subtype.ext (by
    funext i j
    show homQpgX F k (.ofAdd (homQpgShift 0 i j)) = 1
    rw [show homQpgShift 0 i j = 0 by ext <;> simp [homQpgShift], ofAdd_zero, map_one])
  map_mul' m n := Subtype.ext (by
    funext i j
    show homQpgX F k (.ofAdd (homQpgShift (m.toAdd + n.toAdd) i j)) = homQpgX F k _ * homQpgX F k _
    rw [← map_mul, ← ofAdd_add]
    congr 2
    ext <;> simp only [homQpgShift, Prod.fst_add, Prod.snd_add] <;> ring)

/-- The transition function of bidegree n. -/
theorem hom_qpg_twist_val (n : ℤ × ℤ) (i j : Fin 2 × Fin 2) :
    (homQpgTwistCocycle k F (.ofAdd n)).1 i j = homQpgX F k (.ofAdd (homQpgShift n i j)) := rfl

/-- A cocycle on the four charts is, up to a change of frames by constants, one of bidegree n. -/
theorem hom_qpg_cocycle_bidegree (g : homQpgCocycles (homQpgX4 k F)) :
    ∃ n : ℤ × ℤ, ∃ c : Fin 2 × Fin 2 → kˣ,
      g.1 = homQpgDelta F _ (fun i => homQpgC F k (c i)) *
        (homQpgTwistCocycle k F (.ofAdd n)).1 := by
  choose c d hcd h1 h2 using fun i j => hom_qpg_units_overlap (g.2.1 i j)
  have hadd : ∀ i j l, c i j * c j l = c i l ∧ d i j + d j l = d i l := fun i j l => by
    refine hom_qpg_X_inj (F := F) ?_
    rw [← hcd i l, ← g.2.2 i j l, hcd i j, hcd j l, map_mul, ofAdd_add, map_mul, mul_mul_mul_comm]
  have hd1 : ∀ i j, (d i j).1 + (d j (0, 0)).1 = (d i (0, 0)).1 := fun i j =>
    congrArg Prod.fst (hadd i j (0, 0)).2
  have hd2 : ∀ i j, (d i j).2 + (d j (0, 0)).2 = (d i (0, 0)).2 := fun i j =>
    congrArg Prod.snd (hadd i j (0, 0)).2
  refine ⟨((d (0, 0) (1, 0)).1, (d (0, 0) (0, 1)).2), fun i => c (0, 0) i, ?_⟩
  have h3 : ∀ i j, d i j = homQpgShift ((d (0, 0) (1, 0)).1, (d (0, 0) (0, 1)).2) i j := by
    have a1 := h1 (0, 1) (0, 0) rfl
    have a2 := h1 (1, 1) (1, 0) rfl
    have a3 := h1 (0, 0) (0, 0) rfl
    have b1 := h2 (1, 0) (0, 0) rfl
    have b2 := h2 (1, 1) (0, 1) rfl
    have b3 := h2 (0, 0) (0, 0) rfl
    have p1 := hd1 (0, 0) (1, 0)
    have p2 := hd1 (1, 1) (1, 0)
    have q1 := hd2 (0, 0) (0, 1)
    have q2 := hd2 (1, 1) (0, 1)
    have hc : ∀ c : Fin 2 × Fin 2, c = (0, 0) ∨ c = (1, 0) ∨ c = (0, 1) ∨ c = (1, 1) := by decide
    have key1 : ∀ i, (d i (0, 0)).1 = -((d (0, 0) (1, 0)).1 * (homQpgVec i).1) := fun i => by
      rcases hc i with rfl | rfl | rfl | rfl <;>
        simp only [homQpgVec, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
          mul_one] <;> omega
    have key2 : ∀ i, (d i (0, 0)).2 = -((d (0, 0) (0, 1)).2 * (homQpgVec i).2) := fun i => by
      rcases hc i with rfl | rfl | rfl | rfl <;>
        simp only [homQpgVec, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
          mul_one] <;> omega
    intro i j
    have r1 := hd1 i j
    have r2 := hd2 i j
    rw [key1, key1] at r1
    rw [key2, key2] at r2
    exact Prod.ext (by simp only [homQpgShift]; linear_combination r1)
      (by simp only [homQpgShift]; linear_combination r2)
  funext i j
  show g.1 i j = homQpgC F k (c (0, 0) j) / homQpgC F k (c (0, 0) i) *
    homQpgX F k (.ofAdd (homQpgShift _ i j))
  rw [toAdd_ofAdd, ← h3, hcd i j, ← map_div, ← (hadd (0, 0) i j).1, mul_div_cancel_left]

variable (k F) in
/-- The bidegree is determined by the class. -/
theorem hom_qpg_twist_injective :
    Injective ((homQpgClass (homQpgX4 k F)).comp (homQpgTwistCocycle k F)) := by
  rw [injective_iff_map_eq_one]
  intro n hn
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, hom_qpg_coboundaries_mem] at hn
  obtain ⟨h, hh, he⟩ := hn
  choose c hc using fun i => hom_qpg_units_chart.1 (hh i)
  have h1 : ∀ i j, homQpgShift n.toAdd i j = 0 := fun i j => by
    refine (hom_qpg_X_inj (F := F) (c := 1) (c' := c j / c i) ?_).2
    rw [map_one, one_mul, ofAdd_zero, map_one, mul_one, map_div, ← hc, ← hc]
    exact (congrFun (congrFun he i) j).symm
  have h2 := congrArg Prod.fst (h1 (0, 0) (1, 0))
  have h3 := congrArg Prod.snd (h1 (0, 0) (0, 1))
  simp [homQpgShift, homQpgVec] at h2 h3
  exact Prod.ext h2 h3

variable (k F) in
/-- **The Čech group of X = ℙ¹ × ℙ¹ is ℤ².** The pair (a, b) is the class of the transition functions
of bidegree (a, b). -/
noncomputable def homQpgBidegree :
    HomQpgCech (homQpgX4 k F) ≃* Multiplicative (ℤ × ℤ) :=
  (MulEquiv.ofBijective _ ⟨hom_qpg_twist_injective k F, fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨n, c, h⟩ := hom_qpg_cocycle_bidegree g
    refine ⟨.ofAdd n, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf, hom_qpg_coboundaries_mem]
    refine ⟨fun i => homQpgC F k (c i), fun i => hom_qpg_C_unit i i _, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, h, mul_comm (homQpgDelta F _ _), inv_mul_cancel_left]⟩
      ).symm

/-- The bidegree of the cocycle of bidegree n. -/
theorem hom_qpg_bidegree_twist (n : ℤ × ℤ) :
    homQpgBidegree k F (homQpgClass _ (homQpgTwistCocycle k F (.ofAdd n))) = .ofAdd n :=
  (MulEquiv.symm_apply_eq _).2 rfl

/-! ### Invertible modules on the charts -/

/-- The chart ring is a polynomial ring in two variables. -/
theorem hom_qpg_chart_polynomial (i : Fin 2 × Fin 2) :
    Nonempty (MvPolynomial (Fin 2) k ≃ₐ[k] homQpgChart k i) := by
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
  exact ⟨(AlgEquiv.ofInjective φ h1).trans (Subalgebra.equivOfEq _ _ h2)⟩

/-- Every Laurent polynomial becomes a function on the chart after multiplication with a
monomial. -/
theorem hom_qpg_clear (i : Fin 2 × Fin 2) (f : HomQpgLaurent k) : ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
    f * homQpgMono k (.ofAdd (homQpgSign i.1 * M, homQpgSign i.2 * M)) ∈ homQpgChart k i := by
  classical
  refine ⟨f.support.sup fun m => m.1.natAbs + m.2.natAbs, fun M hM => ?_⟩
  rw [← hom_qpg_overlap_self, hom_qpg_overlap_eq]
  intro m hm
  rw [hom_qpg_mono_val] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_mul _ _ hm)
  have h1 := Finsupp.support_single_subset hb
  rw [Finset.mem_singleton] at h1
  subst h1
  have h2 : a.1.natAbs + a.2.natAbs ≤ M :=
    (Finset.le_sup (f := fun m : ℤ × ℤ => m.1.natAbs + m.2.natAbs) ha).trans hM
  have hs0 : homQpgSign 0 = 1 := by decide
  have hs1 : homQpgSign 1 = -1 := by decide
  refine ⟨⟨fun h _ => ?_, fun h _ => ?_⟩, ⟨fun h _ => ?_, fun h _ => ?_⟩⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, h, hs0, hs1] <;> omega

/-- The function field is the fraction field of every chart. -/
theorem hom_qpg_chart_fraction (i : Fin 2 × Fin 2) :
    IsFractionRing ((homQpgX4 k F).ring i i) F := by
  refine IsFractionRing.of_field (R := (homQpgX4 k F).ring i i) (K := F) fun z => ?_
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := HomQpgLaurent k) z
  obtain ⟨N, hN⟩ := hom_qpg_clear i f
  obtain ⟨N', hN'⟩ := hom_qpg_clear i g
  let u := homQpgMono k (.ofAdd (homQpgSign i.1 * (N + N' : ℕ), homQpgSign i.2 * (N + N' : ℕ)))
  have h1 : ∀ f, f * (u : HomQpgLaurent k) ∈ homQpgChart k i →
      homQpgIncl k F (f * u) ∈ (homQpgX4 k F).ring i i := fun f h =>
    hom_qpg_ring_mem.2 (by rwa [hom_qpg_overlap_self])
  refine ⟨⟨_, h1 f (hN _ (Nat.le_add_right _ _))⟩, ⟨_, h1 g (hN' _ (Nat.le_add_left _ _))⟩, ?_⟩
  show algebraMap _ F f / algebraMap _ F g = algebraMap _ F (f * u) / algebraMap _ F (g * u)
  rw [map_mul, map_mul, mul_div_mul_right]
  exact (homQpgInclUnits k F u).ne_zero

/-- The chart rings have greatest common divisors. -/
theorem hom_qpg_chart_gcd (i : Fin 2 × Fin 2) : HomQpgGcd ((homQpgX4 k F).ring i i) := by
  obtain ⟨e⟩ := hom_qpg_chart_polynomial (k := k) i
  have h1 : (homQpgX4 k F).ring i i = (homQpgChart k i).map (homQpgIncl k F) := by
    rw [← hom_qpg_overlap_self]; rfl
  haveI : UniqueFactorizationMonoid ((homQpgX4 k F).ring i i) :=
    ((e.trans ((homQpgChart k i).equivMapOfInjective _ (hom_qpg_incl_injective k F))).trans
      (Subalgebra.equivOfEq _ _ h1.symm)).toMulEquiv.uniqueFactorizationMonoid inferInstance
  haveI := hom_qpg_chart_fraction (k := k) (F := F) i
  exact hom_qpg_ufd_gcd _

/-- **Invertible modules on the charts are principal.** Every invertible submodule of F over the
polynomial ring of a chart is principal. -/
theorem hom_qpg_chart_trivial (i : Fin 2 × Fin 2) : HomQpgTrivial ((homQpgX4 k F).ring i i) :=
  hom_qpg_gcd_trivial (hom_qpg_chart_gcd i)

variable (k F) in
/-- **Invertible subsheaves on ℙ¹ × ℙ¹.** The group of invertible subsheaves of the constant sheaf F,
modulo principal ones, is ℤ². The subsheaf with the generators f_i on the charts has the bidegree of
the cocycle f_j / f_i. No premise on line bundles over the plane is left. -/
theorem hom_qpg_invertible_bidegree :
    ∃ e : HomQpgInvertible (homQpgX4 k F) ≃* Multiplicative (ℤ × ℤ),
      ∀ f : homQpgData (homQpgX4 k F), e (QuotientGroup.mk (homQpgDataSheaf _ f)) =
        homQpgBidegree k F (homQpgClass _ (homQpgDataCocycle _ f)) := by
  obtain ⟨e, he⟩ := hom_qpg_invertible_equiv (homQpgX4 k F) hom_qpg_chart_trivial
  exact ⟨e.trans (homQpgBidegree k F), fun f => by rw [MulEquiv.trans_apply, he]⟩

end Product

section Away

open Function Set

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The ring T[1/δ] inside F. -/
def homQpgAway (T : Subalgebra k F) (δ : Fˣ) (hδ : (δ : F) ∈ T) : Subalgebra k F where
  carrier := {z | ∃ n : ℕ, z * (δ : F) ^ n ∈ T}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [pow_add, mul_mul_mul_comm]; exact T.mul_mem hn hm⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have h : (a + b) * (δ : F) ^ (n + m) =
        a * (δ : F) ^ n * (δ : F) ^ m + b * (δ : F) ^ m * (δ : F) ^ n := by ring
    rw [h]
    exact T.add_mem (T.mul_mem hn (T.pow_mem hδ m)) (T.mul_mem hm (T.pow_mem hδ n))
  algebraMap_mem' c := ⟨0, by rw [pow_zero, mul_one]; exact T.algebraMap_mem c⟩

/-- T is contained in T[1/δ]. -/
theorem hom_qpg_le_away (T : Subalgebra k F) (δ : Fˣ) (hδ : (δ : F) ∈ T) :
    T ≤ homQpgAway T δ hδ := fun z hz => ⟨0, by rwa [pow_zero, mul_one]⟩

/-- δ is a unit of T[1/δ]. -/
theorem hom_qpg_away_unit (T : Subalgebra k F) (δ : Fˣ) (hδ : (δ : F) ∈ T) :
    δ ∈ homQpgUnits (homQpgAway T δ hδ) :=
  ⟨hom_qpg_le_away T δ hδ hδ, 1, by simp [T.one_mem]⟩

/-- Greatest common divisors in T[1/δ] come from those in T. -/
theorem hom_qpg_away_gcd {T : Subalgebra k F} (δ : Fˣ) (hδ : (δ : F) ∈ T) (hT : HomQpgGcd T) :
    HomQpgGcd (homQpgAway T δ hδ) := by
  classical
  intro s hs
  obtain ⟨g, h1, h2⟩ := hT s hs
  refine ⟨g, fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h1 a ha)
    exact Submodule.mem_span_singleton.2 ⟨⟨c, hom_qpg_le_away T δ hδ c.2⟩, hc⟩
  · have h3 : ∀ a : F, ∃ n : ℕ, a ∈ s → a * b * (δ : F) ^ n ∈ T := fun a => by
      by_cases ha : a ∈ s
      · obtain ⟨n, hn⟩ := hb a ha
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun h => absurd h ha⟩
    choose n hn using h3
    refine ⟨s.sup n, ?_⟩
    rw [mul_assoc]
    refine h2 _ fun a ha => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) ha)
    rw [hm, pow_add, ← mul_assoc, ← mul_assoc]
    exact T.mul_mem (hn a ha) (T.pow_mem hδ m)

end Away

section Open

open Function Set

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
  [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

variable (k F) in
/-- The rational function y − x on ℙ¹ × ℙ¹. -/
noncomputable def homQpgDiagF : Fˣ :=
  Units.mk0 (homQpgIncl k F (homQpgDiag k)) fun h => hom_qpg_diag_prime.ne_zero
    (hom_qpg_incl_injective k F (h.trans (map_zero _).symm))

variable (k F) in
/-- The local equation of D on the chart i, as a rational function. -/
noncomputable def homQpgLocalF (i : Fin 2 × Fin 2) : Fˣ :=
  homQpgDiagF k F * homQpgX F k (.ofAdd (-homQpgVec i))

/-- It is the function `homQpgLocal`. -/
theorem hom_qpg_localF_val (i : Fin 2 × Fin 2) :
    (homQpgLocalF k F i : F) = homQpgIncl k F (homQpgLocal k i) :=
  (map_mul (homQpgIncl k F) _ _).symm

/-- It is regular on the chart and on every smaller overlap. -/
theorem hom_qpg_localF_mem (i j : Fin 2 × Fin 2) :
    (homQpgLocalF k F i : F) ∈ (homQpgX4 k F).ring i j := by
  rw [hom_qpg_localF_val, hom_qpg_ring_mem]
  exact (le_sup_left : homQpgChart k i ≤ _) (hom_qpg_local_mem i)

/-- **The transition functions of 𝒪(D)**: f_i / f_j, where f_i is the local equation of D. This is the
transition function for the frames 1/f_i of 𝒪(D). It has bidegree (1, 1). -/
theorem hom_qpg_local_ratio (i j : Fin 2 × Fin 2) : homQpgLocalF k F i / homQpgLocalF k F j =
    (homQpgTwistCocycle k F (.ofAdd (1, 1))).1 i j := by
  rw [homQpgLocalF, homQpgLocalF, mul_div_mul_left_eq_div, ← map_div, hom_qpg_twist_val,
    ← ofAdd_sub]
  congr 2
  ext <;> simp [homQpgShift] <;> ring

/-- The ring of V_i ∩ V_j ∩ U does not depend on which local equation is inverted. -/
theorem hom_qpg_away_le (i j : Fin 2 × Fin 2) :
    homQpgAway ((homQpgX4 k F).ring j j) (homQpgLocalF k F j) (hom_qpg_localF_mem j j) ≤
      homQpgAway ((homQpgX4 k F).ring i j) (homQpgLocalF k F i) (hom_qpg_localF_mem i j) := by
  rintro z ⟨n, hn⟩
  have h1 : homQpgLocalF k F i / homQpgLocalF k F j ∈ homQpgUnits ((homQpgX4 k F).ring i j) := by
    rw [hom_qpg_local_ratio]
    exact (homQpgTwistCocycle k F (.ofAdd (1, 1))).2.1 i j
  refine ⟨n, ?_⟩
  have h2 : z * (homQpgLocalF k F i : F) ^ n = z * (homQpgLocalF k F j : F) ^ n *
      ((homQpgLocalF k F i / homQpgLocalF k F j : Fˣ) : F) ^ n := by
    rw [mul_assoc, ← mul_pow, ← Units.val_mul, mul_div_cancel]
  rw [h2]
  exact Subalgebra.mul_mem _ ((homQpgX4 k F).right i j hn) (Subalgebra.pow_mem _ h1.1 n)

variable (k F) in
/-- **The cover of U = X ∖ D** by the four sets V_i ∖ D, where the local equation is inverted. -/
noncomputable def homQpgU4 : HomQpgCover k F (Fin 2 × Fin 2) where
  ring i j := homQpgAway ((homQpgX4 k F).ring i j) (homQpgLocalF k F i) (hom_qpg_localF_mem i j)
  left i j := fun _ ⟨n, hn⟩ => ⟨n, (homQpgX4 k F).left i j hn⟩
  right := hom_qpg_away_le

/-- A nonzero power of y − x is not a monomial. -/
theorem hom_qpg_diag_pow {n : ℤ} {c : kˣ} {d : ℤ × ℤ}
    (h : homQpgDiagF k F ^ n = homQpgC F k c * homQpgX F k (.ofAdd d)) : n = 0 := by
  have key : ∀ (m : ℕ) (u : (HomQpgLaurent k)ˣ),
      homQpgDiagF k F ^ m = homQpgInclUnits k F u → m = 0 := by
    intro m u hu
    by_contra hm
    have h1 : homQpgDiag k ^ m = u := hom_qpg_incl_injective k F (by
      rw [map_pow]
      exact congrArg Units.val hu)
    exact hom_qpg_diag_prime.not_unit ((isUnit_pow_iff hm).1 (h1 ▸ u.isUnit))
  have h1 : homQpgDiagF k F ^ n = homQpgInclUnits k F (homQpgConst k c * homQpgMono k (.ofAdd d)) :=
    h.trans (map_mul (homQpgInclUnits k F) (homQpgConst k c) (homQpgMono k (.ofAdd d))).symm
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast] at h1
    simpa using key m _ h1
  · rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, ← map_inv] at h1
    simpa using key m _ h1

/-- **Units on V_i ∩ V_j ∖ D**: a unit on V_i ∩ V_j times a power of the local equation of D. -/
theorem hom_qpg_units_away {i j : Fin 2 × Fin 2} {u : Fˣ}
    (hu : u ∈ homQpgUnits ((homQpgU4 k F).ring i j)) :
    ∃ v ∈ homQpgUnits ((homQpgX4 k F).ring i j), ∃ n : ℤ, u = v * homQpgLocalF k F i ^ n := by
  obtain ⟨⟨n, f, hf, h1⟩, ⟨m, g, hg, h2⟩⟩ := id hu
  have h3 : f * g = homQpgLocal k i ^ (n + m) := hom_qpg_incl_injective k F (by
    rw [map_mul, map_pow, ← hom_qpg_localF_val, pow_add]
    refine (congrArg₂ (· * ·) h1 h2).trans ?_
    rw [mul_mul_mul_comm, u.mul_inv, one_mul])
  have hp : Prime (homQpgLocal k i) :=
    (associated_mul_unit_right (homQpgDiag k) _
      (homQpgMono k (.ofAdd (-homQpgVec i))).isUnit).prime hom_qpg_diag_prime
  obtain ⟨a, -, ha⟩ := (dvd_prime_pow hp _).1 (Dvd.intro _ h3)
  obtain ⟨w, hw⟩ := ha.symm
  have hcancel : ∀ (N : ℕ) (x : HomQpgLaurent k),
      x * homQpgLocal k i ^ N ∈ homQpgOverlap k i j → x ∈ homQpgOverlap k i j := by
    intro N
    induction N with
    | zero => intro x hx; simpa using hx
    | succ N ih =>
      intro x hx
      exact ih x (hom_qpg_local_cancel i j _ (by rwa [mul_assoc, ← pow_succ]))
  have hw1 : (w : HomQpgLaurent k) ∈ homQpgOverlap k i j :=
    hcancel a _ (by rw [mul_comm, hw]; exact hf)
  have hw2 : ((w⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k) ∈ homQpgOverlap k i j := by
    refine hcancel (n + m) _ ?_
    rw [← h3, ← hw]
    have h4 : ((w⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k) * (homQpgLocal k i ^ a * w * g) =
        homQpgLocal k i ^ a * g := by
      rw [show ((w⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k) * (homQpgLocal k i ^ a * w * g) =
        ((w⁻¹ : (HomQpgLaurent k)ˣ) : HomQpgLaurent k) * w * (homQpgLocal k i ^ a * g) by ring,
        Units.inv_mul, one_mul]
    rw [h4]
    exact mul_mem (pow_mem ((le_sup_left : homQpgChart k i ≤ _) (hom_qpg_local_mem i)) _) hg
  refine ⟨homQpgInclUnits k F w, ⟨hom_qpg_ring_mem.2 hw1, hom_qpg_ring_mem.2 hw2⟩,
    (a : ℤ) - n, ?_⟩
  have h5 : u * homQpgLocalF k F i ^ n = homQpgInclUnits k F w * homQpgLocalF k F i ^ a := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_pow_eq_pow_val,
      hom_qpg_localF_val]
    refine ((hom_qpg_localF_val (k := k) (F := F) i ▸ h1.symm :
      (u : F) * (homQpgIncl k F (homQpgLocal k i)) ^ n = homQpgIncl k F f)).trans ?_
    rw [← hw, map_mul, map_pow, mul_comm]
    rfl
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← mul_assoc, ← h5, mul_inv_cancel_right]

/-- A cocycle for X restricts to one for U. -/
theorem hom_qpg_cocycles_le : homQpgCocycles (homQpgX4 k F) ≤ homQpgCocycles (homQpgU4 k F) :=
  fun _ hg => ⟨fun i j => hom_qpg_units_mono
    (hom_qpg_le_away _ _ (hom_qpg_localF_mem i j)) (hg.1 i j), hg.2⟩

variable (k F) in
/-- **Restriction from X to U** on the Čech groups: the same transition functions, over the smaller
open sets V_i ∖ D. -/
noncomputable def homQpgRes : HomQpgCech (homQpgX4 k F) →* HomQpgCech (homQpgU4 k F) :=
  QuotientGroup.map _ _ (Subgroup.inclusion hom_qpg_cocycles_le) fun g hg => by
    obtain ⟨h, hh, he⟩ := hom_qpg_coboundaries_mem.1 (Subgroup.mem_subgroupOf.1 hg)
    exact Subgroup.mem_subgroupOf.2 (hom_qpg_coboundaries_mem.2
      ⟨h, fun i => hom_qpg_units_mono (hom_qpg_le_away _ _ (hom_qpg_localF_mem i i)) (hh i), he⟩)

/-- Restriction on classes. -/
theorem hom_qpg_res_class (g : homQpgCocycles (homQpgX4 k F)) :
    homQpgRes k F (homQpgClass _ g) = homQpgClass _ (Subgroup.inclusion hom_qpg_cocycles_le g) :=
  rfl

/-- The coboundary of the n-th powers of the local equations is the cocycle of bidegree (−n, −n). -/
theorem hom_qpg_delta_local (n : ℤ) : homQpgDelta F _ (fun i => homQpgLocalF k F i ^ n) =
    (homQpgTwistCocycle k F (.ofAdd (-n, -n))).1 := by
  funext i j
  have h1 : Multiplicative.ofAdd ((-n, -n) : ℤ × ℤ) = .ofAdd (1, 1) ^ (-n) := by
    rw [← ofAdd_zsmul]
    exact congrArg _ (Prod.ext (by simp) (by simp))
  rw [h1, map_zpow, Subgroup.coe_zpow, Pi.pow_apply, Pi.pow_apply, ← hom_qpg_local_ratio,
    hom_qpg_delta_apply, ← div_zpow, zpow_neg, ← inv_zpow, inv_div]

variable (k F) in
/-- Every class of cocycles for U is the restriction of a class for X. -/
theorem hom_qpg_res_surjective : Surjective (homQpgRes k F) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
  choose v hv n hn using fun i j => hom_qpg_units_away (g.2.1 i j)
  choose c d hcd _ _ using fun i j => hom_qpg_units_overlap (hv i j)
  have hX : ∀ i j, g.1 i j = homQpgDiagF k F ^ n i j *
      (homQpgC F k (c i j) * homQpgX F k (.ofAdd (d i j) * .ofAdd (-homQpgVec i) ^ n i j)) := by
    intro i j
    rw [hn, hcd, homQpgLocalF, mul_zpow, map_mul, map_zpow]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hadd : ∀ i j l, n i j + n j l = n i l := by
    intro i j l
    have h1 := g.2.2 i j l
    rw [hX i j, hX j l, hX i l, mul_mul_mul_comm, mul_mul_mul_comm (homQpgC F k (c i j)),
      ← map_mul, ← map_mul, ← zpow_add] at h1
    have h2 : homQpgDiagF k F ^ (n i j + n j l - n i l) = homQpgC F k (c i l / (c i j * c j l)) *
        homQpgX F k (.ofAdd (Multiplicative.toAdd ((.ofAdd (d i l) * .ofAdd (-homQpgVec i) ^ n i l) /
          (.ofAdd (d i j) * .ofAdd (-homQpgVec i) ^ n i j *
            (.ofAdd (d j l) * .ofAdd (-homQpgVec j) ^ n j l))))) := by
      rw [ofAdd_toAdd, map_div, map_div, div_mul_div_comm, zpow_sub, ← div_eq_mul_inv,
        div_eq_div_iff_mul_eq_mul, h1, mul_comm]
    have h3 := hom_qpg_diag_pow h2
    omega
  let o : Fin 2 × Fin 2 := (0, 0)
  let h : Fin 2 × Fin 2 → Fˣ := fun i => homQpgLocalF k F i ^ n o i
  have h1 : g.1 / homQpgDelta F _ h ∈ homQpgCocycles (homQpgX4 k F) := by
    refine ⟨fun i j => ?_, fun i j l => ?_⟩
    · have h2 : (g.1 / homQpgDelta F _ h) i j =
          v i j * (homQpgLocalF k F i / homQpgLocalF k F j) ^ n o j := by
        have h3 : n i j = n o j - n o i := by have := hadd o i j; omega
        rw [Pi.div_apply, Pi.div_apply, hom_qpg_delta_apply, hn, h3, div_zpow, zpow_sub]
        simp only [h, div_eq_mul_inv, mul_inv, inv_inv, mul_assoc]
        congr 2
        rw [mul_comm (homQpgLocalF k F j ^ n o j)⁻¹, inv_mul_cancel_left]
      rw [h2, hom_qpg_local_ratio]
      exact mul_mem (hv i j) (zpow_mem ((homQpgTwistCocycle k F (.ofAdd (1, 1))).2.1 i j) _)
    · simp only [Pi.div_apply]
      rw [div_mul_div_comm, g.2.2]
      simp
  refine ⟨homQpgClass _ ⟨_, h1⟩, ?_⟩
  rw [hom_qpg_res_class, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, hom_qpg_coboundaries_mem]
  refine ⟨h, fun i => zpow_mem (hom_qpg_away_unit _ _ (hom_qpg_localF_mem i i)) _, ?_⟩
  show _ = (g.1 / homQpgDelta F _ h)⁻¹ * g.1
  rw [inv_div, div_mul_cancel]

variable (k F) in
/-- **The kernel of restriction to U is generated by 𝒪(D).** -/
theorem hom_qpg_res_twist (n : ℤ × ℤ) :
    homQpgRes k F (homQpgClass _ (homQpgTwistCocycle k F (.ofAdd n))) = 1 ↔ n.1 = n.2 := by
  rw [hom_qpg_res_class, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, hom_qpg_coboundaries_mem]
  constructor
  · rintro ⟨h, hh, he⟩
    choose v hv m hm using fun i => hom_qpg_units_away (hh i)
    choose c hc using fun i => hom_qpg_units_chart.1 (hv i)
    have h1 : ∀ i j, homQpgDiagF k F ^ (m j - m i) = homQpgC F k (c i / c j) *
        homQpgX F k (.ofAdd (homQpgShift n i j + m j • homQpgVec j - m i • homQpgVec i)) := by
      intro i j
      have h2 : h j / h i = homQpgX F k (.ofAdd (homQpgShift n i j)) := congrFun (congrFun he i) j
      have h3 : ∀ i, h i = homQpgC F k (c i) * (homQpgDiagF k F ^ m i *
          (homQpgX F k (.ofAdd (m i • homQpgVec i)))⁻¹) := fun i => by
        rw [hm, hc, homQpgLocalF, mul_zpow, ← map_zpow, ← ofAdd_zsmul, smul_neg, ofAdd_neg, map_inv]
      have key : ∀ a b c d x y : Fˣ,
          a * b⁻¹ = c / d * (d * (a * y⁻¹) / (c * (b * x⁻¹)) * y / x) := fun a b c d x y => by
        refine Units.ext ?_
        simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
        field_simp
        ring
      rw [ofAdd_sub, ofAdd_add, map_div, map_div, map_mul, ← h2, h3 j, h3 i, zpow_sub]
      exact key _ _ _ _ _ _
    have h4 : ∀ i j, homQpgShift n i j + m j • homQpgVec j - m i • homQpgVec i = 0 := by
      intro i j
      have h5 := h1 i j
      rw [hom_qpg_diag_pow h5, zpow_zero] at h5
      refine (hom_qpg_X_inj (F := F) (c := c i / c j) (c' := 1) ?_).2
      rw [← h5, map_one, ofAdd_zero, map_one, mul_one]
    have h6 : ∀ i j, m j = m i := fun i j => by have := hom_qpg_diag_pow (h1 i j); omega
    have h7 := congrArg Prod.fst (h4 (0, 0) (1, 0))
    have h8 := congrArg Prod.snd (h4 (0, 0) (0, 1))
    have h9 := h6 (1, 0) (0, 1)
    simp [homQpgShift, homQpgVec] at h7 h8
    omega
  · intro h
    refine ⟨fun i => homQpgLocalF k F i ^ (-n.1),
      fun i => zpow_mem (hom_qpg_away_unit _ _ (hom_qpg_localF_mem i i)) _, ?_⟩
    rw [hom_qpg_delta_local, neg_neg]
    congr 3
    exact Prod.ext rfl h

/-- The character exponent b − a of the bidegree (a, b). -/
def homQpgChar : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ - AddMonoidHom.fst ℤ ℤ)

/-- b − a. -/
theorem hom_qpg_char_apply (n : ℤ × ℤ) : homQpgChar (.ofAdd n) = .ofAdd (n.2 - n.1) := rfl

variable (k F) in
/-- **The Čech group of U = T\SL₂ is ℤ**, and restriction from X is (a, b) ↦ b − a. -/
theorem hom_qpg_open_equiv : ∃ e : HomQpgCech (homQpgU4 k F) ≃* Multiplicative ℤ,
    ∀ x : HomQpgCech (homQpgX4 k F), e (homQpgRes k F x) = homQpgChar (homQpgBidegree k F x) := by
  have h1 : (homQpgRes k F).ker = (homQpgChar.comp (homQpgBidegree k F).toMonoidHom).ker := by
    ext x
    obtain ⟨n, rfl⟩ : ∃ n : ℤ × ℤ, homQpgClass _ (homQpgTwistCocycle k F (.ofAdd n)) = x :=
      ⟨(homQpgBidegree k F x).toAdd, (homQpgBidegree k F).symm_apply_apply x⟩
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hom_qpg_res_twist, MonoidHom.comp_apply]
    show _ ↔ homQpgChar (homQpgBidegree k F _) = 1
    rw [hom_qpg_bidegree_twist, hom_qpg_char_apply, ofAdd_eq_one, sub_eq_zero, eq_comm]
  have h2 : Surjective (homQpgChar.comp (homQpgBidegree k F).toMonoidHom) := by
    intro m
    obtain ⟨x, hx⟩ := (homQpgBidegree k F).surjective (.ofAdd (0, m.toAdd))
    refine ⟨x, (congrArg homQpgChar hx).trans ?_⟩
    rw [hom_qpg_char_apply, sub_zero, ofAdd_toAdd]
  refine ⟨((QuotientGroup.quotientKerEquivOfSurjective _ (hom_qpg_res_surjective k F)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq h1)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ h2), fun x => ?_⟩
  have h5 : (QuotientGroup.quotientKerEquivOfSurjective _ (hom_qpg_res_surjective k F)).symm
      (homQpgRes k F x) = QuotientGroup.mk x := (MulEquiv.symm_apply_eq _).2 rfl
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h5]
  rfl

/-- Invertible modules on the affine sets V_i ∖ D are principal. -/
theorem hom_qpg_open_trivial (i : Fin 2 × Fin 2) : HomQpgTrivial ((homQpgU4 k F).ring i i) :=
  hom_qpg_gcd_trivial (hom_qpg_away_gcd _ (hom_qpg_localF_mem i i) (hom_qpg_chart_gcd i))

/-- **Regular functions without zeros on U are constant** (the term 𝔛(G) = 0 of (1.1)): a function
which is a unit on every V_i ∖ D is a constant. -/
theorem hom_qpg_open_units {u : Fˣ} (hu : ∀ i, u ∈ homQpgUnits ((homQpgU4 k F).ring i i)) :
    ∃ c : kˣ, u = homQpgC F k c := by
  choose v hv m hm using fun i => hom_qpg_units_away (hu i)
  choose c hc using fun i => hom_qpg_units_chart.1 (hv i)
  have h1 : ∀ i, u = homQpgC F k (c i) * (homQpgDiagF k F ^ m i *
      homQpgX F k (.ofAdd (-(m i • homQpgVec i)))) := fun i => by
    rw [← smul_neg, ofAdd_zsmul, map_zpow, ← mul_zpow, ← hc]
    exact hm i
  have h2 : ∀ i j, homQpgDiagF k F ^ (m j - m i) = homQpgC F k (c i / c j) *
      homQpgX F k (.ofAdd (m j • homQpgVec j - m i • homQpgVec i)) := fun i j => by
    have h3 := (h1 i).symm.trans (h1 j)
    rw [ofAdd_neg, ofAdd_neg, map_inv, map_inv] at h3
    rw [ofAdd_sub, map_div, map_div, zpow_sub, ← div_eq_mul_inv, div_mul_div_comm,
      div_eq_div_iff_mul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_eq_div_iff_mul_eq_mul] at h3
    calc _ = homQpgC F k (c j) * homQpgDiagF k F ^ m j * homQpgX F k (.ofAdd (m i • homQpgVec i)) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = _ := by rw [← h3]; simp only [mul_comm, mul_left_comm, mul_assoc]
  have h4 := h2 (0, 0) (1, 0)
  have h5 := hom_qpg_diag_pow h4
  rw [h5, zpow_zero] at h4
  have h6 : m (1, 0) • homQpgVec (1, 0) - m (0, 0) • homQpgVec (0, 0) = 0 := by
    refine (hom_qpg_X_inj (k := k) (F := F) (c := c (0, 0) / c (1, 0)) (c' := 1) ?_).2
    rw [← h4, map_one, ofAdd_zero, map_one, mul_one]
  have h7 : m (0, 0) = 0 := by
    have h8 := congrArg Prod.fst h6
    simp [homQpgVec] at h8
    omega
  refine ⟨c (0, 0), ?_⟩
  rw [h1 (0, 0), h7, zpow_zero, zero_smul, neg_zero, ofAdd_zero, map_one, mul_one, mul_one]

end Open

section Points

open Function Set Matrix MulOpposite
open scoped RightActions LinearAlgebra.Projectivization

variable {K : Type*} [Field K]

/-! ### Points of U as pairs of distinct points of ℙ¹ -/

/-- The value x₀y₁ − x₁y₀ of the diagonal section on two row vectors. -/
def homQpgDet (p q : Fin 2 → K) : K := p 0 * q 1 - p 1 * q 0

/-- The projection on the line of p along the line of q, for independent p and q. -/
def homQpgPoint (p q : Fin 2 → K) (h : homQpgDet p q ≠ 0) : HomOhcQuadric K :=
  ⟨(homQpgDet p q)⁻¹ • !![q 1 * p 0, q 1 * p 1; -(q 0 * p 0), -(q 0 * p 1)], by
    rw [trace_smul, trace_fin_two_of, smul_eq_mul, inv_mul_eq_one₀ h, homQpgDet]
    ring, by
    rw [det_smul, det_fin_two_of]
    ring⟩

/-- The opposite projection 1 − M. It exchanges the two lines. -/
def homQpgFlip (M : HomOhcQuadric K) : HomOhcQuadric K :=
  ⟨1 - M.1, by rw [trace_sub, M.2.1, trace_one]; norm_num, by
    have h1 := M.2.1
    have h2 := M.2.2
    rw [trace_fin_two] at h1
    rw [det_fin_two] at h2 ⊢
    simp only [sub_apply, one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
      one_ne_zero]
    linear_combination h2 - h1⟩

/-- The flip commutes with the group. -/
theorem hom_qpg_flip_act (M : HomOhcQuadric K) (g : SpecialLinearGroup (Fin 2) K) :
    homQpgFlip (M <• g) = homQpgFlip M <• g := by
  refine Subtype.ext ?_
  show 1 - (M <• g).1 = ((homQpgFlip M) <• g).1
  rw [hom_ohc_quadric_act, hom_ohc_quadric_act]
  show _ = (g⁻¹).1 * (1 - M.1) * g.1
  rw [mul_sub, sub_mul, mul_one, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one]

/-- The lines of M and of 1 − M are different. -/
theorem hom_qpg_det_ne {e e' : HomOhcLine K} (h : e'.pt = homQpgFlip e.pt) :
    homQpgDet e.vec e'.vec ≠ 0 := by
  intro h0
  have h1 : ∃ c : K, e'.vec = c • e.vec := by
    rw [homQpgDet] at h0
    by_cases h2 : e.vec 0 = 0
    · have h3 : e.vec 1 ≠ 0 := fun h => e.ne (by funext j; fin_cases j <;> simp [h2, h])
      have h4 : e'.vec 0 = 0 := by simpa [h2, h3] using h0
      exact ⟨e'.vec 1 / e.vec 1, funext fun j => by fin_cases j <;> simp [h2, h3, h4]⟩
    · refine ⟨e'.vec 0 / e.vec 0, funext fun j => ?_⟩
      fin_cases j
      · simp [h2]
      · show e'.vec 1 = e'.vec 0 / e.vec 0 * e.vec 1
        rw [div_mul_eq_mul_div, eq_div_iff h2]
        linear_combination h0
  obtain ⟨c, hc⟩ := h1
  have h2 := e'.fix
  rw [h] at h2
  have h3 : e'.vec ᵥ* (1 - e.pt.1) = e'.vec := h2
  rw [vecMul_sub, vecMul_one, hc, vecMul_smul, e.fix, sub_self] at h3
  exact e'.ne (hc.trans h3.symm)

/-- A matrix M with the lines of p and q is the projection `homQpgPoint p q`. -/
theorem hom_qpg_point_eq {e e' : HomOhcLine K} (h : e'.pt = homQpgFlip e.pt) :
    e.pt = homQpgPoint e.vec e'.vec (hom_qpg_det_ne h) := by
  have hd := hom_qpg_det_ne h
  have h3 : e'.vec ᵥ* (1 - e.pt.1) = e'.vec := by
    have h2 := e'.fix
    rw [h] at h2
    exact h2
  rw [vecMul_sub, vecMul_one, sub_eq_self] at h3
  have f0 := congrFun e.fix 0
  have f1 := congrFun e.fix 1
  have g0 := congrFun h3 0
  have g1 := congrFun h3 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at f0 f1 g0 g1
  refine Subtype.ext ?_
  ext i j
  show _ = (homQpgDet e.vec e'.vec)⁻¹ * _
  rw [eq_inv_mul_iff_mul_eq₀ hd, homQpgDet]
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination e'.vec 1 * f0 - e.vec 1 * g0
  · linear_combination e'.vec 1 * f1 - e.vec 1 * g1
  · linear_combination e.vec 0 * g0 - e'.vec 0 * f0
  · linear_combination e.vec 0 * g1 - e'.vec 0 * f1

/-- p as a vector of the first line over the point (p, q). -/
def homQpgFirst (p q : Fin 2 → K) (h : homQpgDet p q ≠ 0) : HomOhcLine K :=
  ⟨homQpgPoint p q h, p, fun h0 => h (by simp [homQpgDet, h0]), by
    show p ᵥ* ((homQpgDet p q)⁻¹ • _) = p
    have h1 := inv_mul_cancel₀ h
    have h2 : p 0 * q 1 - p 1 * q 0 = homQpgDet p q := rfl
    funext j
    fin_cases j <;> simp only [vecMul, dotProduct, Fin.sum_univ_two]
    · show p 0 * ((homQpgDet p q)⁻¹ * (q 1 * p 0)) + p 1 * ((homQpgDet p q)⁻¹ * -(q 0 * p 0)) = p 0
      linear_combination p 0 * h1 + p 0 * (homQpgDet p q)⁻¹ * h2
    · show p 0 * ((homQpgDet p q)⁻¹ * (q 1 * p 1)) + p 1 * ((homQpgDet p q)⁻¹ * -(q 0 * p 1)) = p 1
      linear_combination p 1 * h1 + p 1 * (homQpgDet p q)⁻¹ * h2⟩

/-- q as a vector of the second line over the point (p, q). -/
def homQpgSecond (p q : Fin 2 → K) (h : homQpgDet p q ≠ 0) : HomOhcLine K :=
  ⟨homQpgFlip (homQpgPoint p q h), q, fun h0 => h (by simp [homQpgDet, h0]), by
    show q ᵥ* (1 - (homQpgDet p q)⁻¹ • _) = q
    rw [vecMul_sub, vecMul_one, sub_eq_self]
    funext j
    fin_cases j <;> simp only [vecMul, dotProduct, Fin.sum_univ_two]
    · show q 0 * ((homQpgDet p q)⁻¹ * (q 1 * p 0)) + q 1 * ((homQpgDet p q)⁻¹ * -(q 0 * p 0)) = 0
      ring
    · show q 0 * ((homQpgDet p q)⁻¹ * (q 1 * p 1)) + q 1 * ((homQpgDet p q)⁻¹ * -(q 0 * p 1)) = 0
      ring⟩

/-- Two points of ℙ¹ agree exactly if the diagonal section vanishes. -/
theorem hom_qpg_det_eq_zero {p q : Fin 2 → K} (hp : p ≠ 0) (hq : q ≠ 0) :
    homQpgDet p q = 0 ↔ Projectivization.mk K p hp = Projectivization.mk K q hq := by
  constructor
  · intro h
    by_contra hne
    apply hne
    rw [Projectivization.mk_eq_mk_iff']
    rw [homQpgDet] at h
    by_cases h2 : q 0 = 0
    · have h3 : q 1 ≠ 0 := fun h => hq (by funext j; fin_cases j <;> simp [h2, h])
      have h4 : p 0 = 0 := by simpa [h2, h3] using h
      exact ⟨p 1 / q 1, funext fun j => by fin_cases j <;> simp [h2, h3, h4]⟩
    · refine ⟨p 0 / q 0, funext fun j => ?_⟩
      fin_cases j
      · simp [h2]
      · show p 0 / q 0 * q 1 = p 1
        rw [div_mul_eq_mul_div, div_eq_iff h2]
        linear_combination h
  · intro h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K p q hp hq).1 h
    rw [← hc, homQpgDet]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **U = ℙ¹ × ℙ¹ ∖ D on points**, for every field K. The matrix M corresponds to the pair of its
row line and its kernel line. -/
theorem hom_qpg_points (K : Type*) [Field K] :
    ∃ Φ : HomOhcQuadric K ≃ {P : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K) // P.1 ≠ P.2},
      (∀ e e' : HomOhcLine K, e'.pt = homQpgFlip e.pt →
        (Φ e.pt).1 = (Projectivization.mk K e.vec e.ne, Projectivization.mk K e'.vec e'.ne)) := by
  choose a ha using fun M : HomOhcQuadric K => hom_ohc_line_frame M
  have hb : ∀ M, (a (homQpgFlip M)).pt = homQpgFlip (a M).pt := fun M => by rw [ha, ha]
  let Φ : HomOhcQuadric K → {P : ℙ K (Fin 2 → K) × ℙ K (Fin 2 → K) // P.1 ≠ P.2} := fun M =>
    ⟨(Projectivization.mk K (a M).vec (a M).ne,
      Projectivization.mk K (a (homQpgFlip M)).vec (a (homQpgFlip M)).ne),
      fun h => hom_qpg_det_ne (hb M) ((hom_qpg_det_eq_zero _ _).2 h)⟩
  have hmk : ∀ e e' : HomOhcLine K, e.pt = e'.pt →
      Projectivization.mk K e.vec e.ne = Projectivization.mk K e'.vec e'.ne := fun e e' h => by
    obtain ⟨c, rfl⟩ := hom_ohc_line_line e e' h
    exact ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, rfl⟩).symm
  have hΦ : ∀ e e' : HomOhcLine K, e'.pt = homQpgFlip e.pt →
      (Φ e.pt).1 = (Projectivization.mk K e.vec e.ne, Projectivization.mk K e'.vec e'.ne) :=
    fun e e' h => Prod.ext (hmk _ _ (ha _)) (hmk _ _ ((ha _).trans h.symm))
  refine ⟨Equiv.ofBijective Φ ⟨fun M M' h => ?_, fun P => ?_⟩, hΦ⟩
  · have h1 := congrArg Prod.fst (congrArg Subtype.val h)
    have h2 := congrArg Prod.snd (congrArg Subtype.val h)
    obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h1
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h2
    have e1 := hom_qpg_point_eq (hb M)
    have e2 := hom_qpg_point_eq (hb M')
    rw [ha] at e1 e2
    have hs0 := s.ne_zero
    have ht0 := t.ne_zero
    rw [e1, e2]
    refine Subtype.ext ?_
    ext i j
    have hd := hom_qpg_det_ne (hb M')
    simp only [homQpgPoint, ← hs, ← ht, homQpgDet, Units.smul_def, Pi.smul_apply, smul_eq_mul,
      smul_apply] at hd ⊢
    have hd' : (s : K) * (a M').vec 0 * ((t : K) * (a (homQpgFlip M')).vec 1) -
        (s : K) * (a M').vec 1 * ((t : K) * (a (homQpgFlip M')).vec 0) ≠ 0 := by
      have h3 := mul_ne_zero (mul_ne_zero hs0 ht0) hd
      intro h4
      exact h3 (by linear_combination h4)
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hd' hd]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · obtain ⟨⟨x, y⟩, hxy⟩ := P
    induction x using Projectivization.ind with | h p hp => ?_
    induction y using Projectivization.ind with | h q hq => ?_
    have hd : homQpgDet p q ≠ 0 := fun h => hxy ((hom_qpg_det_eq_zero hp hq).1 h)
    exact ⟨homQpgPoint p q hd, Subtype.ext (hΦ (homQpgFirst p q hd) (homQpgSecond p q hd) rfl)⟩

/-! ### The homogeneous line bundles 𝒪(a, b) on U -/

/-- A nonzero vector of 𝒪(a, b) over a point M of U, given by its value c on a pair of nonzero vectors
(p, q) of the two lines of M. The vector is the form φ with φ(p, q) = c and
φ(s·p, t·q) = s^a·t^b·φ(p, q). -/
structure HomQpgValue (a b : ℤ) (K : Type*) [Field K] where
  fst : HomOhcLine K
  snd : HomOhcLine K
  opp : snd.pt = homQpgFlip fst.pt
  val : Kˣ

variable {a b : ℤ}

/-- Two values give the same form. -/
def homQpgSetoid (a b : ℤ) (K : Type*) [Field K] : Setoid (HomQpgValue a b K) where
  r v w := ∃ s t : Kˣ, w.fst = s • v.fst ∧ w.snd = t • v.snd ∧ w.val = s ^ a * t ^ b * v.val
  iseqv :=
    { refl := fun v => ⟨1, 1, (one_smul _ _).symm, (one_smul _ _).symm, by simp⟩
      symm := by
        rintro v w ⟨s, t, h1, h2, h3⟩
        refine ⟨s⁻¹, t⁻¹, by rw [h1, inv_smul_smul], by rw [h2, inv_smul_smul], ?_⟩
        rw [h3, inv_zpow, inv_zpow, mul_mul_mul_comm, ← mul_assoc]
        simp [mul_comm, mul_left_comm, mul_assoc]
      trans := by
        rintro u v w ⟨s, t, h1, h2, h3⟩ ⟨s', t', h1', h2', h3'⟩
        refine ⟨s' * s, t' * t, by rw [h1', h1, MulAction.mul_smul],
          by rw [h2', h2, MulAction.mul_smul], ?_⟩
        rw [h3', h3, mul_zpow, mul_zpow]
        simp only [mul_comm, mul_left_comm, mul_assoc] }

/-- The nonzero vectors of 𝒪(a, b) over the points of U(K). -/
def HomQpgTwist (a b : ℤ) (K : Type*) [Field K] := Quotient (homQpgSetoid a b K)

/-- The form with a given value. -/
def homQpgForm (v : HomQpgValue a b K) : HomQpgTwist a b K := Quotient.mk (homQpgSetoid a b K) v

/-- The point under a form. -/
def homQpgBasePoint : HomQpgTwist a b K → HomOhcQuadric K :=
  Quotient.lift (fun v => v.fst.pt) (by rintro v w ⟨s, t, h1, -, -⟩; exact (congrArg HomOhcLine.pt h1).symm)

/-- Scalars act on the value. -/
def homQpgScale (c : Kˣ) : HomQpgTwist a b K → HomQpgTwist a b K :=
  Quotient.map' (s₁ := homQpgSetoid a b K) (s₂ := homQpgSetoid a b K)
    (fun v => ⟨v.fst, v.snd, v.opp, c * v.val⟩) (by
      rintro v w ⟨s, t, h1, h2, h3⟩
      exact ⟨s, t, h1, h2, by simp only [h3, mul_comm, mul_left_comm, mul_assoc]⟩)

/-- Scalars commute with the group on the line bundle. -/
theorem hom_qpg_line_comm (c : Kˣ) (e : HomOhcLine K) (g : SpecialLinearGroup (Fin 2) K) :
    op g • (c • e) = c • (op g • e) := HomOhcLine.ext rfl (vecMul_smul g.1 (c : K) e.vec)

/-- The group acts on forms by (φ·g)(p·g, q·g) = φ(p, q). -/
def homQpgAct (g : SpecialLinearGroup (Fin 2) K) : HomQpgTwist a b K → HomQpgTwist a b K :=
  Quotient.map' (s₁ := homQpgSetoid a b K) (s₂ := homQpgSetoid a b K)
    (fun v => ⟨op g • v.fst, op g • v.snd,
      (congrArg (fun M => M <• g) v.opp).trans (hom_qpg_flip_act _ g).symm, v.val⟩) (by
      rintro v w ⟨s, t, h1, h2, h3⟩
      exact ⟨s, t, by simp only [h1, hom_qpg_line_comm], by simp only [h2, hom_qpg_line_comm], h3⟩)

/-- The second line over the base point has the character t⁻¹. -/
theorem hom_qpg_opposite_character (t : Kˣ) (e : HomOhcLine K)
    (he : e.pt = homQpgFlip (homOhcBase K).pt) : op (homQohTorus K t) • e = t⁻¹ • e := by
  have h1 : e.vec 0 = 0 := by
    have h2 := congrFun e.fix 0
    rw [he] at h2
    have h3 : (e.vec ᵥ* (1 - !![1, 0; 0, 0])) 0 = e.vec 0 := h2
    simpa [vecMul, dotProduct, Fin.sum_univ_two] using h3.symm
  refine HomOhcLine.ext ?_ (funext fun i => ?_)
  · show e.pt <• homQohTorus K t = e.pt
    rw [he, ← hom_qpg_flip_act, (hom_qoh_stabilizer_torus (homQohTorus K t)).2 ⟨t, rfl⟩]
  · show (e.vec ᵥ* (homQohTorus K t).1) i = ((t⁻¹ : Kˣ) : K) • e.vec i
    fin_cases i <;> simp [homQohTorus, vecMul, dotProduct, Fin.sum_univ_two, h1, mul_comm]

/-- **The stabilizer character of 𝒪(a, b).** The element diag(t, t⁻¹) of the stabilizer of z₀ acts on
the fiber of 𝒪(a, b) at z₀ by t^(b − a). -/
theorem hom_qpg_fiber_character (t : Kˣ) (φ : HomQpgTwist a b K)
    (hφ : homQpgBasePoint φ = (homOhcBase K).pt) :
    homQpgAct (homQohTorus K t) φ = homQpgScale (t ^ (b - a)) φ := by
  induction φ using Quotient.inductionOn with | h v => ?_
  have h0 : v.fst.pt = (homOhcBase K).pt := hφ
  have h1 : op (homQohTorus K t) • v.fst = t • v.fst := by
    obtain ⟨c, hc⟩ := hom_ohc_line_line (homOhcBase K) v.fst h0.symm
    rw [hc, hom_qpg_line_comm, hom_qfc_line_character, smul_smul, smul_smul, mul_comm]
  have h2 := hom_qpg_opposite_character t v.snd (by rw [v.opp, h0])
  refine Quotient.sound (s := homQpgSetoid a b K) ⟨t⁻¹, t, ?_, ?_, ?_⟩
  · show v.fst = t⁻¹ • (op (homQohTorus K t) • v.fst)
    rw [h1, inv_smul_smul]
  · show v.snd = t • (op (homQohTorus K t) • v.snd)
    rw [h2, smul_inv_smul]
  · show t ^ (b - a) * v.val = t⁻¹ ^ a * t ^ b * v.val
    rw [inv_zpow, zpow_sub, mul_comm (t ^ b)]

/-- **𝒪(−1, 0) is the bundle `HomOhcLine`**, with its scalars and its group action. A form φ of
bidegree (−1, 0) corresponds to the vector φ(p, q)·p. -/
theorem hom_qpg_line_equiv (K : Type*) [Field K] : ∃ Ψ : HomQpgTwist (-1) 0 K ≃ HomOhcLine K,
    (∀ v, Ψ (homQpgForm v) = v.val • v.fst) ∧ (∀ φ, (Ψ φ).pt = homQpgBasePoint φ) ∧
    (∀ c φ, Ψ (homQpgScale c φ) = c • Ψ φ) ∧ ∀ g φ, Ψ (homQpgAct g φ) = op g • Ψ φ := by
  let Ψ : HomQpgTwist (-1) 0 K → HomOhcLine K := Quotient.lift (fun v => v.val • v.fst) (by
    rintro v w ⟨s, t, h1, -, h3⟩
    show v.val • v.fst = w.val • w.fst
    rw [h1, h3, smul_smul, zpow_zero, mul_one, zpow_neg_one, mul_right_comm, inv_mul_cancel,
      one_mul])
  refine ⟨Equiv.ofBijective Ψ ⟨fun φ ψ h => ?_, fun e => ?_⟩, fun _ => rfl, fun φ => ?_,
    fun c φ => ?_, fun g φ => ?_⟩
  · induction φ using Quotient.inductionOn with | h v => ?_
    induction ψ using Quotient.inductionOn with | h w => ?_
    have h1 : v.val • v.fst = w.val • w.fst := h
    have h2 : w.fst = (w.val⁻¹ * v.val) • v.fst := by
      rw [MulAction.mul_smul, h1, inv_smul_smul]
    have h3 : v.fst.pt = w.fst.pt := (congrArg HomOhcLine.pt h2).symm
    obtain ⟨t, ht⟩ := hom_ohc_line_line v.snd w.snd (by rw [v.opp, w.opp, h3])
    refine Quotient.sound (s := homQpgSetoid (-1) 0 K) ⟨_, t, h2, ht, ?_⟩
    rw [zpow_zero, mul_one, zpow_neg_one, mul_inv, inv_inv, inv_mul_cancel_right]
  · obtain ⟨e', he'⟩ := hom_ohc_line_frame (homQpgFlip e.pt)
    exact ⟨homQpgForm ⟨e, e', he', 1⟩, one_smul _ _⟩
  · induction φ using Quotient.inductionOn with | h v => rfl
  · induction φ using Quotient.inductionOn with | h v => exact MulAction.mul_smul _ _ _
  · induction φ using Quotient.inductionOn with | h v => exact (hom_qpg_line_comm _ _ _).symm

/-- The diagonal section is invariant under SL₂. -/
theorem hom_qpg_det_act (p q : Fin 2 → K) (g : SpecialLinearGroup (Fin 2) K) :
    homQpgDet (p ᵥ* g.1) (q ᵥ* g.1) = homQpgDet p q := by
  have h := g.2
  rw [det_fin_two] at h
  simp only [homQpgDet, vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (p 0 * q 1 - p 1 * q 0) * h

/-- The value of the diagonal section at a point of U, as a unit. -/
def homQpgDetUnit (v : HomQpgValue a b K) : Kˣ :=
  Units.mk0 (homQpgDet v.fst.vec v.snd.vec) (hom_qpg_det_ne v.opp)

/-- **𝒪(D) on U is 𝒪(1, 1)**, with the scalars and the group action of `HomOhcDiagonal`. The form φ is
c·s_D with c = φ(p, q) / (p₀q₁ − p₁q₀). So the canonical section s_D is the form
x₀y₁ − x₁y₀. -/
theorem hom_qpg_diagonal_equiv (K : Type*) [Field K] :
    ∃ Ψ : HomQpgTwist 1 1 K ≃ HomOhcDiagonal K,
      (∀ v, Ψ (homQpgForm v) = ⟨v.fst.pt, v.val / homQpgDetUnit v⟩) ∧
      (∀ φ, (Ψ φ).pt = homQpgBasePoint φ) ∧
      (∀ c φ, Ψ (homQpgScale c φ) = c • Ψ φ) ∧ ∀ g φ, Ψ (homQpgAct g φ) = op g • Ψ φ := by
  have hdet : ∀ (v w : HomQpgValue 1 1 K) (s t : Kˣ), w.fst = s • v.fst → w.snd = t • v.snd →
      homQpgDetUnit w = s * t * homQpgDetUnit v := fun v w s t h1 h2 => Units.ext (by
    show homQpgDet w.fst.vec w.snd.vec = s * t * homQpgDet v.fst.vec v.snd.vec
    rw [h1, h2]
    show (s : K) * v.fst.vec 0 * ((t : K) * v.snd.vec 1) -
      (s : K) * v.fst.vec 1 * ((t : K) * v.snd.vec 0) = _
    rw [homQpgDet]
    ring)
  let Ψ : HomQpgTwist 1 1 K → HomOhcDiagonal K :=
    Quotient.lift (fun v => ⟨v.fst.pt, v.val / homQpgDetUnit v⟩) (by
      rintro v w ⟨s, t, h1, h2, h3⟩
      refine HomOhcDiagonal.ext (congrArg HomOhcLine.pt h1).symm ?_
      show v.val / homQpgDetUnit v = w.val / homQpgDetUnit w
      rw [h3, hdet v w s t h1 h2, zpow_one, zpow_one, mul_div_mul_left_eq_div])
  refine ⟨Equiv.ofBijective Ψ ⟨fun φ ψ h => ?_, fun e => ?_⟩, fun _ => rfl, fun φ => ?_,
    fun c φ => ?_, fun g φ => ?_⟩
  · induction φ using Quotient.inductionOn with | h v => ?_
    induction ψ using Quotient.inductionOn with | h w => ?_
    have h1 : v.fst.pt = w.fst.pt := congrArg HomOhcDiagonal.pt h
    have h2 : v.val / homQpgDetUnit v = w.val / homQpgDetUnit w := congrArg HomOhcDiagonal.coef h
    obtain ⟨s, hs⟩ := hom_ohc_line_line v.fst w.fst h1
    obtain ⟨t, ht⟩ := hom_ohc_line_line v.snd w.snd (by rw [v.opp, w.opp, h1])
    refine Quotient.sound (s := homQpgSetoid 1 1 K) ⟨s, t, hs, ht, ?_⟩
    rw [hdet v w s t hs ht, eq_div_iff_mul_eq', div_eq_mul_inv] at h2
    rw [zpow_one, zpow_one, ← h2]
    simp [mul_comm, mul_left_comm, mul_assoc]
  · obtain ⟨p, hp⟩ := hom_ohc_line_frame e.pt
    obtain ⟨q, hq⟩ := hom_ohc_line_frame (homQpgFlip p.pt)
    refine ⟨homQpgForm ⟨p, q, hq, e.coef * homQpgDetUnit (a := 1) (b := 1) ⟨p, q, hq, 1⟩⟩,
      HomOhcDiagonal.ext hp ?_⟩
    exact mul_div_cancel_right _ _
  · induction φ using Quotient.inductionOn with | h v => rfl
  · induction φ using Quotient.inductionOn with
    | h v => exact HomOhcDiagonal.ext rfl (mul_div_assoc _ _ _)
  · induction φ using Quotient.inductionOn with | h v => ?_
    refine HomOhcDiagonal.ext rfl ?_
    show v.val / _ = v.val / _
    congr 1
    exact Units.ext (hom_qpg_det_act _ _ g)

end Points

/-! ### Transition functions at points -/

section Values

open Function Set Matrix MulOpposite
open scoped RightActions LinearAlgebra.Projectivization

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Powers of s = p₁/p₀ multiply if the exponents satisfy the sign conditions of charts which contain
p. The conventions 1/0 = 0 and 0^n = 0 for n ≠ 0 give the right value of (p₀/p₁)^(−n) also at the point
p₀ = 0. -/
theorem hom_qpg_zpow_add {p : Fin 2 → K} {c c' : Fin 2} (hc : p c ≠ 0) (hc' : p c' ≠ 0) {m n : ℤ}
    (hm : HomQpgSide c c' m) (hn : HomQpgSide c c' n) :
    (p 1 / p 0) ^ (m + n) = (p 1 / p 0) ^ m * (p 1 / p 0) ^ n := by
  by_cases h : p 1 / p 0 = 0
  · have h1 : (0 ≤ m ∧ 0 ≤ n) ∨ (m ≤ 0 ∧ n ≤ 0) := by
      have h2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
      rcases h2 c with rfl | rfl <;> rcases h2 c' with rfl | rfl
      · exact Or.inl ⟨hm.1 rfl rfl, hn.1 rfl rfl⟩
      · exact absurd h (div_ne_zero hc' hc)
      · exact absurd h (div_ne_zero hc hc')
      · exact Or.inr ⟨hm.2 rfl rfl, hn.2 rfl rfl⟩
    rw [h, zero_zpow_eq, zero_zpow_eq, zero_zpow_eq]
    split_ifs <;> first | omega | simp
  · exact zpow_add₀ h m n

variable (k) in
/-- The value of a Laurent polynomial at x = p₁/p₀, y = q₁/q₀. -/
noncomputable def homQpgValueLin (p q : Fin 2 → K) : HomQpgLaurent k →ₗ[k] K :=
  Finsupp.linearCombination k fun m : ℤ × ℤ => (p 1 / p 0) ^ m.1 * (q 1 / q 0) ^ m.2

/-- The value of a monomial. -/
theorem hom_qpg_value_single (p q : Fin 2 → K) (m : ℤ × ℤ) (c : k) :
    homQpgValueLin k p q (AddMonoidAlgebra.single m c) =
      c • ((p 1 / p 0) ^ m.1 * (q 1 / q 0) ^ m.2) := Finsupp.linearCombination_single _ _ _

/-- The point (p, q) lies on the chart i. -/
def HomQpgOn (i : Fin 2 × Fin 2) (p q : Fin 2 → K) : Prop := p i.1 ≠ 0 ∧ q i.2 ≠ 0

variable (k) in
/-- **Evaluation at a K-point of V_i ∩ V_j**, a ring homomorphism from the ring of the overlap to K. The
points on D are included. -/
noncomputable def homQpgEval {i j : Fin 2 × Fin 2} {p q : Fin 2 → K} (hi : HomQpgOn i p q)
    (hj : HomQpgOn j p q) : homQpgOverlap k i j →ₐ[k] K :=
  AlgHom.ofLinearMap ((homQpgValueLin k p q).comp (homQpgOverlap k i j).val.toLinearMap)
    (by
      show homQpgValueLin k p q (AddMonoidAlgebra.single 0 1) = 1
      rw [hom_qpg_value_single]; simp)
    (by
      rintro ⟨f, hf⟩ ⟨g, hg⟩
      show homQpgValueLin k p q (f * g) = homQpgValueLin k p q f * homQpgValueLin k p q g
      rw [hom_qpg_overlap_eq] at hf hg
      conv_rhs => rw [← f.sum_single, ← g.sum_single]
      rw [AddMonoidAlgebra.mul_def, Finsupp.sum, Finsupp.sum, Finsupp.sum, map_sum, map_sum,
        map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      erw [hom_qpg_value_single, hom_qpg_value_single, hom_qpg_value_single]
      rw [Prod.fst_add, Prod.snd_add, hom_qpg_zpow_add hi.1 hj.1 (hf m hm).1 (hg n hn).1,
        hom_qpg_zpow_add hi.2 hj.2 (hf m hm).2 (hg n hn).2, smul_mul_smul_comm,
        mul_mul_mul_comm])

/-- The value of an element of the overlap ring. -/
theorem hom_qpg_eval_apply {i j : Fin 2 × Fin 2} {p q : Fin 2 → K} (hi : HomQpgOn i p q)
    (hj : HomQpgOn j p q) (f : homQpgOverlap k i j) :
    homQpgEval k hi hj f = homQpgValueLin k p q f := rfl

/-- The function x^(n(c' − c)) has the value (p_c'/p_c)^n. -/
theorem hom_qpg_value_shift {p : Fin 2 → K} {c c' : Fin 2} (hc : p c ≠ 0) (hc' : p c' ≠ 0)
    (n : ℤ) : (p 1 / p 0) ^ (n * (((c' : ℕ) : ℤ) - ((c : ℕ) : ℤ))) = (p c' / p c) ^ n := by
  have h2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  rcases h2 c with rfl | rfl <;> rcases h2 c' with rfl | rfl
  · simp [hc]
  · simp
  · simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_sub, mul_neg, mul_one]
    rw [zpow_neg, ← inv_zpow, inv_div]
  · simp [hc]

variable (k) in
/-- The value of the transition function of bidegree n at a point. -/
theorem hom_qpg_value_twist {i j : Fin 2 × Fin 2} {p q : Fin 2 → K} (hi : HomQpgOn i p q)
    (hj : HomQpgOn j p q) (n : ℤ × ℤ) :
    homQpgValueLin k p q (homQpgMono k (.ofAdd (homQpgShift n i j)) : (HomQpgLaurent k)ˣ) =
      (p j.1 / p i.1) ^ n.1 * (q j.2 / q i.2) ^ n.2 := by
  rw [hom_qpg_mono_val, hom_qpg_value_single, one_smul]
  exact congrArg₂ (· * ·) (hom_qpg_value_shift hi.1 hj.1 n.1) (hom_qpg_value_shift hi.2 hj.2 n.2)

variable (k) in
/-- **The diagonal section on the chart i.** At every point (p, q) of the chart, the value of the local
equation is (p₀q₁ − p₁q₀) / (p_c q_d). -/
theorem hom_qpg_value_local {i : Fin 2 × Fin 2} {p q : Fin 2 → K} (hi : HomQpgOn i p q) :
    homQpgValueLin k p q (homQpgLocal k i) = homQpgDet p q / (p i.1 * q i.2) := by
  have h2 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  obtain ⟨c, d⟩ := i
  obtain ⟨hp, hq⟩ := hi
  rw [hom_qpg_local_eq, map_sub, hom_qpg_value_single, hom_qpg_value_single, one_smul, one_smul,
    homQpgDet]
  rcases h2 c with rfl | rfl <;> rcases h2 d with rfl | rfl <;>
    (simp [homQpgVec] at hp hq ⊢; field_simp; try ring)

variable (k) in
/-- **The zero locus of the diagonal section is D**: at a point of a chart, the local equation vanishes
exactly if the two points of ℙ¹ agree. -/
theorem hom_qpg_local_zero {i : Fin 2 × Fin 2} {p q : Fin 2 → K} (hi : HomQpgOn i p q)
    (hp : p ≠ 0) (hq : q ≠ 0) : homQpgValueLin k p q (homQpgLocal k i) = 0 ↔
      Projectivization.mk K p hp = Projectivization.mk K q hq := by
  rw [hom_qpg_value_local k hi, div_eq_zero_iff, or_iff_left (mul_ne_zero hi.1 hi.2),
    hom_qpg_det_eq_zero]

/-- The frame p_c^a·q_d^b of 𝒪(a, b) on the chart i = (c, d), at a point (p, q) of U. -/
def homQpgFrame (a b : ℤ) (i : Fin 2 × Fin 2) (e e' : HomOhcLine K)
    (h : e'.pt = homQpgFlip e.pt) (hi : HomQpgOn i e.vec e'.vec) : HomQpgTwist a b K :=
  homQpgForm ⟨e, e', h, Units.mk0 _ hi.1 ^ a * Units.mk0 _ hi.2 ^ b⟩

/-- The frame does not depend on the vectors p and q on the two lines. -/
theorem hom_qpg_frame_eq (a b : ℤ) (i : Fin 2 × Fin 2) (e e' : HomOhcLine K)
    (h : e'.pt = homQpgFlip e.pt) (hi : HomQpgOn i e.vec e'.vec) (s t : Kˣ)
    (h' : (t • e').pt = homQpgFlip (s • e).pt) (hi' : HomQpgOn i (s • e).vec (t • e').vec) :
    homQpgFrame a b i (s • e) (t • e') h' hi' = homQpgFrame a b i e e' h hi := by
  refine (Quotient.sound (s := homQpgSetoid a b K) ⟨s, t, rfl, rfl, ?_⟩).symm
  have h1 : Units.mk0 _ hi'.1 = s * Units.mk0 _ hi.1 := Units.ext rfl
  have h2 : Units.mk0 _ hi'.2 = t * Units.mk0 _ hi.2 := Units.ext rfl
  show Units.mk0 _ hi'.1 ^ a * Units.mk0 _ hi'.2 ^ b = _ * (_ * _)
  rw [h1, h2, mul_zpow, mul_zpow, mul_mul_mul_comm]

variable (k) in
/-- **The transition functions of 𝒪(a, b) at points.** At every K-point of V_i ∩ V_j ∩ U the frame of
the chart j is g_ij times the frame of the chart i, where g_ij is the cocycle of bidegree
(a, b). -/
theorem hom_qpg_frame_transition (a b : ℤ) (i j : Fin 2 × Fin 2) (e e' : HomOhcLine K)
    (h : e'.pt = homQpgFlip e.pt) (hi : HomQpgOn i e.vec e'.vec) (hj : HomQpgOn j e.vec e'.vec) :
    ∃ c : Kˣ, (c : K) = homQpgValueLin k e.vec e'.vec
        (homQpgMono k (.ofAdd (homQpgShift (a, b) i j)) : (HomQpgLaurent k)ˣ) ∧
      homQpgFrame a b j e e' h hj = homQpgScale c (homQpgFrame a b i e e' h hi) := by
  refine ⟨(Units.mk0 _ hj.1 / Units.mk0 _ hi.1) ^ a * (Units.mk0 _ hj.2 / Units.mk0 _ hi.2) ^ b,
    ?_, ?_⟩
  · rw [hom_qpg_value_twist k hi hj]
    simp
  · show homQpgForm _ = homQpgForm _
    congr 2
    rw [div_zpow, div_zpow, mul_mul_mul_comm, div_mul_cancel, div_mul_cancel]

variable (k) in
/-- **The frames of `HomOhcLine` have bidegree (−1, 0).** On the chart i = (c, d) the frame is the vector
on the line of M with c-th coordinate one. The frames of two charts differ by the cocycle of bidegree
(−1, 0). The type `HomOhcLine` lives only over U, where the bundle determines only b − a. The bidegree on
X is that of the extension given by these frames. The vector e′ on the second line
enters only through the conditions of the charts. -/
theorem hom_qpg_line_transition (i j : Fin 2 × Fin 2) (ei ej : HomOhcLine K) (h : ei.pt = ej.pt)
    (e' : HomOhcLine K) (hi : ei.vec i.1 = 1) (hj : ej.vec j.1 = 1)
    (hi' : e'.vec i.2 ≠ 0) (hj' : e'.vec j.2 ≠ 0) :
    ∃ c : Kˣ, (c : K) = homQpgValueLin k ei.vec e'.vec
      (homQpgMono k (.ofAdd (homQpgShift (-1, 0) i j)) : (HomQpgLaurent k)ˣ) ∧ ej = c • ei := by
  obtain ⟨c, rfl⟩ := hom_ohc_line_line ei ej h
  have h1 : (c : K) * ei.vec j.1 = 1 := hj
  refine ⟨c, ?_, rfl⟩
  rw [hom_qpg_value_twist k (p := ei.vec) (q := e'.vec) ⟨by rw [hi]; exact one_ne_zero, hi'⟩
    ⟨right_ne_zero_of_mul_eq_one h1, hj'⟩, hi, div_one, zpow_neg_one, zpow_zero, mul_one]
  exact eq_inv_of_mul_eq_one_left h1

variable (k) in
/-- **The bundle `HomOhcDiagonal` with the section s_D has bidegree (1, 1).** On the chart i the frame of
𝒪(D) is s_D / f_i, where f_i is the local equation of D. The frames of two charts differ by the
cocycle of bidegree (1, 1). -/
theorem hom_qpg_diagonal_transition (i j : Fin 2 × Fin 2) (e e' : HomOhcLine K)
    (h : e'.pt = homQpgFlip e.pt) (hi : HomQpgOn i e.vec e'.vec) (hj : HomQpgOn j e.vec e'.vec)
    (εi εj : HomOhcDiagonal K) (hεi : εi.pt = e.pt) (hεj : εj.pt = e.pt)
    (hi' : (εi.coef : K) * homQpgValueLin k e.vec e'.vec (homQpgLocal k i) = 1)
    (hj' : (εj.coef : K) * homQpgValueLin k e.vec e'.vec (homQpgLocal k j) = 1) :
    ∃ c : Kˣ, (c : K) = homQpgValueLin k e.vec e'.vec
      (homQpgMono k (.ofAdd (homQpgShift (1, 1) i j)) : (HomQpgLaurent k)ˣ) ∧ εj = c • εi := by
  refine ⟨εj.coef / εi.coef, ?_, HomOhcDiagonal.ext (hεj.trans hεi.symm)
    (div_mul_cancel _ _).symm⟩
  rw [hom_qpg_value_local k hi] at hi'
  rw [hom_qpg_value_local k hj] at hj'
  rw [hom_qpg_value_twist k hi hj, Units.val_div_eq_div_val, eq_inv_of_mul_eq_one_left hi',
    eq_inv_of_mul_eq_one_left hj', zpow_one, zpow_one]
  have h1 := hom_qpg_det_ne h
  have h2 := hi.1
  have h3 := hi.2
  have h4 := hj.1
  have h5 := hj.2
  field_simp

/-- **The metric of 𝒪(D) in the frame of a chart.** The norm of `homOhcDiagonalBundle` takes on the frame
s_D / f_i the value |p_c| |q_d| / (max |p| · max |q|). This extends to the points of D, where it is not
zero. So s_D / f_i is a frame of the metrized bundle on the whole chart. -/
theorem hom_qpg_frame_norm {α : K →*₀ ℝ} (h0 : ∀ x, 0 ≤ α x) (i : Fin 2 × Fin 2)
    (e e' : HomOhcLine K) (h : e'.pt = homQpgFlip e.pt) (hi : HomQpgOn i e.vec e'.vec) :
    α ((homQpgValueLin k e.vec e'.vec (homQpgLocal k i))⁻¹) / homOhcMatMax α e.pt.1 =
      α (e.vec i.1) * α (e'.vec i.2) / (homOhcMax α e.vec * homOhcMax α e'.vec) := by
  have hd := hom_qpg_det_ne h
  have h1 : homOhcMatMax α e.pt.1 =
      (α (homQpgDet e.vec e'.vec))⁻¹ * (homOhcMax α e.vec * homOhcMax α e'.vec) := by
    have h2 : e.pt.1 = ![((homQpgDet e.vec e'.vec)⁻¹ * e'.vec 1) • e.vec,
        (-((homQpgDet e.vec e'.vec)⁻¹ * e'.vec 0)) • e.vec] := by
      rw [congrArg Subtype.val (hom_qpg_point_eq h)]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [homQpgPoint] <;> ring
    rw [h2, homOhcMatMax]
    show max (homOhcMax α (_ • e.vec)) (homOhcMax α (_ • e.vec)) = _
    rw [hom_ohc_max_smul h0, hom_ohc_max_smul h0, hom_ohc_abs_neg h0, map_mul, map_mul, map_inv₀,
      ← max_mul_of_nonneg _ _ ((h0 _).trans (hom_ohc_le_max e.vec 0)),
      ← mul_max_of_nonneg _ _ (inv_nonneg.2 (h0 _)), max_comm]
    show _ * homOhcMax α e'.vec * _ = _
    ring
  have h3 : α (homQpgDet e.vec e'.vec) ≠ 0 := (map_ne_zero α).2 hd
  have h4 := (hom_ohc_max_pos h0 e.ne).ne'
  have h5 := (hom_ohc_max_pos h0 e'.ne).ne'
  rw [h1, hom_qpg_value_local k hi, inv_div, map_div₀, map_mul]
  field_simp

end Values

section Sequence

open Function Set Matrix MulOpposite
open scoped RightActions

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
  [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

/-! ### The two bundles as invertible subsheaves -/

variable (k F) in
/-- **𝒪(D) as a subsheaf of the function field.** On the chart i it is generated by 1/f_i, where f_i is
the local equation of D. The canonical section is the constant 1. -/
noncomputable def homQpgDiagonalData : homQpgData (homQpgX4 k F) :=
  ⟨fun i => (homQpgLocalF k F i)⁻¹, by
    have h : homQpgDelta F _ (fun i => (homQpgLocalF k F i)⁻¹) =
        (homQpgTwistCocycle k F (.ofAdd (1, 1))).1 := by
      funext i j
      rw [← hom_qpg_local_ratio, hom_qpg_delta_apply, inv_div_inv]
    rw [homQpgData, Subgroup.mem_comap, h]
    exact (homQpgTwistCocycle k F (.ofAdd (1, 1))).2⟩

variable (k F) in
/-- **𝒪(−1, 0) as a subsheaf of the function field.** The vector s·(1, x) on the line of the generic
point corresponds to the function s. On the chart (c, d) the generator is the vector with c-th coordinate
one, that is x^(−c)·(1, x). -/
noncomputable def homQpgLineData : homQpgData (homQpgX4 k F) :=
  ⟨fun i => homQpgX F k (.ofAdd (-(homQpgVec i).1, 0)), by
    have h : homQpgDelta F _ (fun i => homQpgX F k (.ofAdd (-(homQpgVec i).1, 0))) =
        (homQpgTwistCocycle k F (.ofAdd (-1, 0))).1 := by
      funext i j
      rw [hom_qpg_delta_apply, ← map_div, hom_qpg_twist_val, ← ofAdd_sub]
      refine congrArg (fun d : ℤ × ℤ => homQpgX F k (.ofAdd d)) (Prod.ext ?_ ?_)
      · simp only [homQpgShift, Prod.fst_sub]
        ring
      · simp [homQpgShift]
    rw [homQpgData, Subgroup.mem_comap, h]
    exact (homQpgTwistCocycle k F (.ofAdd (-1, 0))).2⟩

/-- The cocycle of 𝒪(D) is that of bidegree (1, 1). -/
theorem hom_qpg_diagonal_cocycle : homQpgDataCocycle _ (homQpgDiagonalData k F) =
    homQpgTwistCocycle k F (.ofAdd (1, 1)) := Subtype.ext (by
  funext i j
  show (homQpgLocalF k F j)⁻¹ / (homQpgLocalF k F i)⁻¹ = _
  rw [inv_div_inv, hom_qpg_local_ratio])

/-- The cocycle of 𝒪(−1, 0) is that of bidegree (−1, 0). -/
theorem hom_qpg_line_cocycle : homQpgDataCocycle _ (homQpgLineData k F) =
    homQpgTwistCocycle k F (.ofAdd (-1, 0)) := Subtype.ext (by
  funext i j
  show homQpgX F k _ / homQpgX F k _ = _
  rw [← map_div, hom_qpg_twist_val, ← ofAdd_sub]
  refine congrArg (fun d : ℤ × ℤ => homQpgX F k (.ofAdd d)) (Prod.ext ?_ ?_)
  · simp only [homQpgShift, Prod.fst_sub]
    ring
  · simp [homQpgShift])

variable (k F) in
/-- **The two bidegrees**: 𝒪(D) has bidegree (1, 1), and 𝒪(−1, 0) has bidegree (−1, 0). -/
theorem hom_qpg_bidegrees :
    homQpgBidegree k F (homQpgClass _ (homQpgDataCocycle _ (homQpgDiagonalData k F))) =
      .ofAdd (1, 1) ∧
    homQpgBidegree k F (homQpgClass _ (homQpgDataCocycle _ (homQpgLineData k F))) =
      .ofAdd (-1, 0) := by
  rw [hom_qpg_diagonal_cocycle, hom_qpg_line_cocycle, hom_qpg_bidegree_twist,
    hom_qpg_bidegree_twist]
  exact ⟨rfl, rfl⟩

/-- The canonical section 1 of 𝒪(D) is f_i times the generator 1/f_i. So it is a section on every
chart, and its divisor has the local equation f_i. -/
theorem hom_qpg_canonical_section (i : Fin 2 × Fin 2) :
    (1 : F) = homQpgLocalF k F i * ((homQpgDiagonalData k F).1 i : F) ∧
      (1 : F) ∈ ((homQpgDataSheaf _ (homQpgDiagonalData k F)).1 i :
        Submodule ((homQpgX4 k F).ring i i) F) := by
  have h1 : (1 : F) = homQpgLocalF k F i * ((homQpgDiagonalData k F).1 i : F) :=
    (homQpgLocalF k F i).mul_inv.symm
  exact ⟨h1, Submodule.mem_span_singleton.2 ⟨⟨_, hom_qpg_localF_mem i i⟩, h1.symm⟩⟩

variable (k F) in
/-- **The two classes are a basis**: every class is [𝒪(D)]^m·[𝒪(−1, 0)]^n for exactly one (m, n). -/
theorem hom_qpg_basis (x : HomQpgCech (homQpgX4 k F)) : ∃! m : ℤ × ℤ,
    x = homQpgClass _ (homQpgDataCocycle _ (homQpgDiagonalData k F)) ^ m.1 *
      homQpgClass _ (homQpgDataCocycle _ (homQpgLineData k F)) ^ m.2 := by
  have h1 : ∀ m : ℤ × ℤ, x = homQpgClass _ (homQpgDataCocycle _ (homQpgDiagonalData k F)) ^ m.1 *
      homQpgClass _ (homQpgDataCocycle _ (homQpgLineData k F)) ^ m.2 ↔
      (homQpgBidegree k F x).toAdd = (m.1 - m.2, m.1) := fun m => by
    rw [← (homQpgBidegree k F).injective.eq_iff, map_mul, map_zpow, map_zpow,
      (hom_qpg_bidegrees k F).1, (hom_qpg_bidegrees k F).2, ← ofAdd_zsmul, ← ofAdd_zsmul,
      ← ofAdd_add, ← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd]
    have h2 : m.1 • ((1, 1) : ℤ × ℤ) + m.2 • (-1, 0) = (m.1 - m.2, m.1) :=
      Prod.ext (by simp [sub_eq_add_neg]) (by simp)
    rw [h2]
  refine ⟨((homQpgBidegree k F x).toAdd.2,
    (homQpgBidegree k F x).toAdd.2 - (homQpgBidegree k F x).toAdd.1), (h1 _).2 ?_, fun m hm => ?_⟩
  · ext <;> simp
  · have h2 := (h1 m).1 hm
    rw [h2]
    ext <;> simp

/-- The matrix of the two bidegrees has determinant one. -/
theorem hom_qpg_unimodular : (!![1, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
  rw [det_fin_two_of]; norm_num

variable (k F) in
omit [IsFractionRing (HomQpgLaurent k) F] in
/-- At the generic point p = (1, x), q = (1, y), with values in the function field F, a Laurent
polynomial has itself as its value. -/
theorem hom_qpg_value_generic (f : HomQpgLaurent k) :
    homQpgValueLin k ![1, (homQpgX F k (.ofAdd (1, 0)) : F)] ![1, (homQpgX F k (.ofAdd (0, 1)) : F)] f =
      homQpgIncl k F f := by
  have h : homQpgValueLin k ![1, (homQpgX F k (.ofAdd (1, 0)) : F)]
      ![1, (homQpgX F k (.ofAdd (0, 1)) : F)] = (homQpgIncl k F).toLinearMap := by
    refine Finsupp.lhom_ext fun m c => (hom_qpg_value_single _ _ m c).trans ?_
    have h1 : (AddMonoidAlgebra.single m c : HomQpgLaurent k) =
        c • (homQpgMono k (.ofAdd m) : HomQpgLaurent k) := by
      rw [hom_qpg_mono_val, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have h2 : homQpgX F k (.ofAdd m) =
        homQpgX F k (.ofAdd (1, 0)) ^ m.1 * homQpgX F k (.ofAdd (0, 1)) ^ m.2 := by
      have h0 : Multiplicative.ofAdd m = .ofAdd ((1, 0) : ℤ × ℤ) ^ m.1 * .ofAdd (0, 1) ^ m.2 := by
        rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
        exact congrArg _ (Prod.ext (by simp) (by simp))
      rw [h0, map_mul, map_zpow, map_zpow]
    show _ = homQpgIncl k F (AddMonoidAlgebra.single m c)
    rw [h1, map_smul]
    have h3 : homQpgIncl k F (homQpgMono k (.ofAdd m) : HomQpgLaurent k) =
        ((homQpgX F k (.ofAdd m) : Fˣ) : F) := rfl
    rw [h3, h2]
    simp
  exact DFunLike.congr_fun h f

variable (F) in
/-- **The values at points determine the transition function.** Two Laurent polynomials with equal values
at all F-points of U on all four charts are equal. -/
theorem hom_qpg_value_determines (f g : HomQpgLaurent k)
    (h : ∀ p q : Fin 2 → F, homQpgDet p q ≠ 0 → (∀ i, HomQpgOn i p q) →
      homQpgValueLin k p q f = homQpgValueLin k p q g) : f = g := by
  refine hom_qpg_incl_injective k F ?_
  rw [← hom_qpg_value_generic, ← hom_qpg_value_generic]
  refine h _ _ ?_ fun i => ?_
  · have h1 := (homQpgDiagF k F).ne_zero
    have h2 : ((homQpgDiagF k F : Fˣ) : F) =
        (homQpgX F k (.ofAdd (0, 1)) : F) - (homQpgX F k (.ofAdd (1, 0)) : F) :=
      map_sub (homQpgIncl k F) _ _
    rw [h2] at h1
    simpa [homQpgDet] using h1
  · have hc : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
    constructor
    · rcases hc i.1 with h | h <;> rw [h] <;> simp
    · rcases hc i.2 with h | h <;> rw [h] <;> simp

/-! ### The sequence for the pair (X, U) -/

variable (k F) in
/-- **The sequence 0 → ℤ·D → H¹(X) → H¹(U) → 0** on the Čech groups: the class of 𝒪(D) has infinite
order, it generates the kernel of restriction to U, and restriction is surjective. -/
theorem hom_qpg_exact :
    (∀ n : ℤ, homQpgClass _ (homQpgDataCocycle _ (homQpgDiagonalData k F)) ^ n = 1 → n = 0) ∧
    (∀ x, homQpgRes k F x = 1 ↔
      ∃ n : ℤ, x = homQpgClass _ (homQpgDataCocycle _ (homQpgDiagonalData k F)) ^ n) ∧
    Surjective (homQpgRes k F) := by
  have h1 : ∀ n : ℤ, homQpgBidegree k F (homQpgClass _ (homQpgDataCocycle _
      (homQpgDiagonalData k F)) ^ n) = .ofAdd (n, n) := fun n => by
    rw [map_zpow, (hom_qpg_bidegrees k F).1, ← ofAdd_zsmul]
    exact congrArg _ (Prod.ext (by simp) (by simp))
  refine ⟨fun n hn => ?_, fun x => ?_, hom_qpg_res_surjective k F⟩
  · have h2 := h1 n
    rw [hn, map_one] at h2
    exact (congrArg (fun y => (Multiplicative.toAdd y).1) h2).symm
  · obtain ⟨n, rfl⟩ : ∃ n : ℤ × ℤ, homQpgClass _ (homQpgTwistCocycle k F (.ofAdd n)) = x :=
      ⟨(homQpgBidegree k F x).toAdd, (homQpgBidegree k F).symm_apply_apply x⟩
    rw [hom_qpg_res_twist]
    constructor
    · intro h
      refine ⟨n.1, (homQpgBidegree k F).injective ?_⟩
      rw [h1, hom_qpg_bidegree_twist]
      exact congrArg _ (Prod.ext rfl h.symm)
    · rintro ⟨m, hm⟩
      have h2 := congrArg (homQpgBidegree k F) hm
      rw [h1, hom_qpg_bidegree_twist] at h2
      have h3 := Multiplicative.ofAdd.injective h2
      rw [h3]

/-- Generators for X are generators for U. -/
theorem hom_qpg_data_le : homQpgData (homQpgX4 k F) ≤ homQpgData (homQpgU4 k F) :=
  fun _ hf => hom_qpg_cocycles_le hf

/-- Every class of invertible subsheaves on X is given by generators f_i on the charts. -/
theorem hom_qpg_invertible_generators (x : HomQpgInvertible (homQpgX4 k F)) :
    ∃ f : homQpgData (homQpgX4 k F), QuotientGroup.mk (homQpgDataSheaf _ f) = x := by
  obtain ⟨e, he⟩ := hom_qpg_invertible_equiv (homQpgX4 k F) hom_qpg_chart_trivial
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (e x)
  have h4 : homQpgDelta F _ (g.1 (0, 0)) = g.1 := by
    funext i j
    rw [hom_qpg_delta_apply, div_eq_iff_eq_mul, mul_comm]
    exact (g.2.2 (0, 0) i j).symm
  refine ⟨⟨g.1 (0, 0), show homQpgDelta F _ (g.1 (0, 0)) ∈ _ from h4 ▸ g.2⟩, e.injective ?_⟩
  rw [he, ← hg]
  exact congrArg (homQpgClass _) (Subtype.ext h4)

variable (k F) in
/-- **Invertible subsheaves on X and on U.** The groups of invertible subsheaves of the constant sheaf F,
modulo principal ones, are ℤ² for X and ℤ for U. If a subsheaf on X has the generators f_i, then the
subsheaf on U with the same generators has the class b − a, where (a, b) is the class on X. By
`hom_qpg_invertible_generators` every class on X has such generators. The classes of
𝒪(D) and 𝒪(−1, 0) are (1, 1) and (−1, 0). -/
theorem hom_qpg_invertible_restriction :
    ∃ (eX : HomQpgInvertible (homQpgX4 k F) ≃* Multiplicative (ℤ × ℤ))
      (eU : HomQpgInvertible (homQpgU4 k F) ≃* Multiplicative ℤ),
      (∀ f : homQpgData (homQpgX4 k F), eU (QuotientGroup.mk (homQpgDataSheaf _
        (Subgroup.inclusion hom_qpg_data_le f))) =
          homQpgChar (eX (QuotientGroup.mk (homQpgDataSheaf _ f)))) ∧
      eX (QuotientGroup.mk (homQpgDataSheaf _ (homQpgDiagonalData k F))) = .ofAdd (1, 1) ∧
      eX (QuotientGroup.mk (homQpgDataSheaf _ (homQpgLineData k F))) = .ofAdd (-1, 0) := by
  obtain ⟨eX, hX⟩ := hom_qpg_invertible_bidegree k F
  obtain ⟨e, he⟩ := hom_qpg_invertible_equiv (homQpgU4 k F) hom_qpg_open_trivial
  obtain ⟨eU, hU⟩ := hom_qpg_open_equiv k F
  refine ⟨eX, e.trans eU, fun f => ?_, ?_, ?_⟩
  · rw [MulEquiv.trans_apply, he, hX, ← hU]
    rfl
  · rw [hX, (hom_qpg_bidegrees k F).1]
  · rw [hX, (hom_qpg_bidegrees k F).2]

/-! ### The stabilizer character -/

variable (k F) in
/-- **The stabilizer character from the bidegree.** diag(t, t⁻¹) acts on the fiber of 𝒪(a, b) at z₀ by the
power of t with exponent `homQpgChar` of the bidegree of the class. The link to the group of U is
`hom_qpg_open_equiv`, used in `hom_qpg_restriction_character`. -/
theorem hom_qpg_character_match {K : Type*} [Field K] (a b : ℤ) (t : Kˣ) (φ : HomQpgTwist a b K)
    (hφ : homQpgBasePoint φ = (homOhcBase K).pt) :
    homQpgAct (homQohTorus K t) φ = homQpgScale (t ^ (Multiplicative.toAdd (homQpgChar
      (homQpgBidegree k F (homQpgClass _ (homQpgTwistCocycle k F (.ofAdd (a, b)))))))) φ := by
  rw [hom_qpg_bidegree_twist, hom_qpg_char_apply, toAdd_ofAdd]
  exact hom_qpg_fiber_character t φ hφ

variable (k F) in
/-- **Restriction to U is the stabilizer character.** There is an isomorphism e of the Čech group of U
with ℤ which takes the restriction of a class of bidegree (a, b) to b − a. diag(t, t⁻¹) acts on the fiber
of 𝒪(a, b) at z₀ by the power of t with exponent e of the restriction of the class to U. -/
theorem hom_qpg_restriction_character : ∃ e : HomQpgCech (homQpgU4 k F) ≃* Multiplicative ℤ,
    (∀ x, e (homQpgRes k F x) = homQpgChar (homQpgBidegree k F x)) ∧
    ∀ {K : Type*} [Field K] (a b : ℤ) (t : Kˣ) (φ : HomQpgTwist a b K),
      homQpgBasePoint φ = (homOhcBase K).pt →
      homQpgAct (homQohTorus K t) φ = homQpgScale (t ^ (Multiplicative.toAdd (e (homQpgRes k F
        (homQpgClass _ (homQpgTwistCocycle k F (.ofAdd (a, b)))))))) φ := by
  obtain ⟨e, he⟩ := hom_qpg_open_equiv k F
  refine ⟨e, he, fun a b t φ h => ?_⟩
  rw [he]
  exact hom_qpg_character_match k F a b t φ h

/-- The case (1, 1): the exponent is 0. At the boundary vector this is `hom_qfc_boundary_character`. -/
theorem hom_qpg_boundary_match {K : Type*} [Field K] (t : Kˣ) (e : HomOhcDiagonal K)
    (he : e.pt = (homOhcBase K).pt) : op (homQohTorus K t) • e = e := by
  obtain ⟨Ψ, -, h1, h2, h3⟩ := hom_qpg_diagonal_equiv K
  obtain ⟨φ, rfl⟩ := Ψ.surjective e
  rw [← h3, hom_qpg_fiber_character t φ ((h1 φ).symm.trans he), h2, sub_self, zpow_zero, one_smul]

/-- The case (−1, 0): the exponent is 1. At the base vector this is `hom_qfc_line_character`. -/
theorem hom_qpg_line_match {K : Type*} [Field K] (t : Kˣ) (e : HomOhcLine K)
    (he : e.pt = (homOhcBase K).pt) : op (homQohTorus K t) • e = t • e := by
  obtain ⟨Ψ, -, h1, h2, h3⟩ := hom_qpg_line_equiv K
  obtain ⟨φ, rfl⟩ := Ψ.surjective e
  rw [← h3, hom_qpg_fiber_character t φ ((h1 φ).symm.trans he), h2, zero_sub, neg_neg, zpow_one]

end Sequence

/-! ### Extension of the base field -/

section Galois

open Function Set Matrix MulOpposite
open scoped RightActions

variable {k F k' F' : Type*} [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
  [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]
  [Field k'] [Field F'] [Algebra k' F'] [Algebra (HomQpgLaurent k') F']
  [IsScalarTower k' (HomQpgLaurent k') F'] [IsFractionRing (HomQpgLaurent k') F']

/-- The map φ of function fields extends σ on constants and fixes the coordinates x and y. -/
def HomQpgExtends (σ : k →+* k') (φ : F →+* F') : Prop :=
  (∀ c, φ (algebraMap k F c) = algebraMap k' F' (σ c)) ∧
    ∀ d, Units.map (φ : F →* F') (homQpgX F k d) = homQpgX F' k' d

variable (F F') in
/-- Every σ : k → k' extends to the function fields. -/
theorem hom_qpg_extends_exists (σ : k →+* k') : ∃ φ : F →+* F', HomQpgExtends σ φ := by
  let g : HomQpgLaurent k →+* HomQpgLaurent k' := AddMonoidAlgebra.liftNCRingHom
    ((algebraMap k' (HomQpgLaurent k')).comp σ) (AddMonoidAlgebra.of k' (ℤ × ℤ))
    fun _ _ => Commute.all _ _
  have hg : ∀ m c, g (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single m (σ c) :=
    fun m c => by
      refine (AddMonoidAlgebra.liftNC_single _ _ _ _).trans ?_
      show algebraMap k' (HomQpgLaurent k') (σ c) * AddMonoidAlgebra.single m 1 = _
      rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have h1 : Injective g := by
    have h3 : (g : HomQpgLaurent k →+ HomQpgLaurent k') =
        Finsupp.mapRange.addMonoidHom (σ : k →+ k') :=
      Finsupp.addHom_ext fun m c => (hg m c).trans
        (Finsupp.mapRange_single (f := σ) (hf := map_zero σ)).symm
    intro f f' h
    exact Finsupp.mapRange_injective σ (map_zero σ) σ.injective
      ((DFunLike.congr_fun h3 f).symm.trans (h.trans (DFunLike.congr_fun h3 f')))
  have h2 : Injective ((homQpgIncl k' F' : HomQpgLaurent k' →+* F').comp g) :=
    (hom_qpg_incl_injective k' F').comp h1
  refine ⟨IsFractionRing.lift h2, fun c => ?_, fun d => Units.ext ?_⟩
  · rw [IsScalarTower.algebraMap_apply k (HomQpgLaurent k) F, IsFractionRing.lift_algebraMap,
      IsScalarTower.algebraMap_apply k' (HomQpgLaurent k') F']
    exact congrArg _ (hg 0 c)
  · show IsFractionRing.lift h2 (algebraMap (HomQpgLaurent k) F (AddMonoidAlgebra.single d.toAdd 1))
      = algebraMap (HomQpgLaurent k') F' (AddMonoidAlgebra.single d.toAdd 1)
    rw [IsFractionRing.lift_algebraMap]
    exact congrArg _ ((hg _ _).trans (by rw [map_one]))

/-- **Bidegree and extension of the base field.** If the map φ is applied to the transition functions
of a line bundle on X over k, the result is a cocycle over k' of the same bidegree. -/
theorem hom_qpg_base_change {σ : k →+* k'} {φ : F →+* F'} (h : HomQpgExtends σ φ)
    (g : homQpgCocycles (homQpgX4 k F)) :
    ∃ g' : homQpgCocycles (homQpgX4 k' F'), (∀ i j, g'.1 i j = Units.map (φ : F →* F') (g.1 i j)) ∧
      homQpgBidegree k' F' (homQpgClass _ g') = homQpgBidegree k F (homQpgClass _ g) := by
  obtain ⟨n, c, hg⟩ := hom_qpg_cocycle_bidegree g
  have hC : ∀ c : kˣ, Units.map (φ : F →* F') (homQpgC F k c) =
      homQpgC F' k' (Units.map (σ : k →* k') c) := fun c => Units.ext (by
    show φ (algebraMap (HomQpgLaurent k) F (algebraMap k _ (c : k))) =
      algebraMap (HomQpgLaurent k') F' (algebraMap k' _ (σ c))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact h.1 c)
  have hb : homQpgDelta F' _ (fun i => homQpgC F' k' (Units.map (σ : k →* k') (c i))) ∈
      homQpgCoboundaries (homQpgX4 k' F') :=
    hom_qpg_coboundaries_mem.2 ⟨_, fun i => hom_qpg_C_unit i i _, rfl⟩
  refine ⟨⟨_, hom_qpg_coboundaries_le _ hb⟩ * homQpgTwistCocycle k' F' (.ofAdd n), fun i j => ?_, ?_⟩
  · rw [hg]
    show _ / _ * homQpgX F' k' _ = Units.map _ (_ / _ * homQpgX F k _)
    rw [map_mul, map_div, hC, hC, h.2]
  · have h1 : homQpgClass (homQpgX4 k' F') ⟨_, hom_qpg_coboundaries_le _ hb⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hb)
    have h2 : homQpgClass _ g = homQpgClass _ (homQpgTwistCocycle k F (.ofAdd n)) := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_subgroupOf, hom_qpg_coboundaries_mem]
      refine ⟨fun i => (homQpgC F k (c i))⁻¹, fun i => inv_mem (hom_qpg_C_unit i i _), ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hg, mul_inv, inv_mul_cancel_right, ← map_inv]
      rfl
    have h3 : homQpgClass (homQpgX4 k' F') (⟨_, hom_qpg_coboundaries_le _ hb⟩ *
        homQpgTwistCocycle k' F' (.ofAdd n)) =
          homQpgClass _ (homQpgTwistCocycle k' F' (.ofAdd n)) := by
      rw [map_mul, h1]
      exact one_mul (homQpgClass (homQpgX4 k' F') _)
    rw [h3, h2, hom_qpg_bidegree_twist, hom_qpg_bidegree_twist]

/-- **Automorphisms of the base field act trivially** on the Čech group of X. This applies to the
Galois group of k over a subfield. -/
theorem hom_qpg_galois_trivial {σ : k →+* k} {φ : F →+* F} (h : HomQpgExtends σ φ)
    (g g' : homQpgCocycles (homQpgX4 k F))
    (hg : ∀ i j, g'.1 i j = Units.map (φ : F →* F) (g.1 i j)) :
    homQpgClass _ g' = homQpgClass _ g := by
  obtain ⟨g'', h1, h2⟩ := hom_qpg_base_change h g
  have h3 : g' = g'' := Subtype.ext (funext fun i => funext fun j => (hg i j).trans (h1 i j).symm)
  rw [h3]
  exact (homQpgBidegree k F).injective h2

/-- **Descent.** Every class over k' comes from transition functions over k, and the class over k is
unique. -/
theorem hom_qpg_descent {σ : k →+* k'} {φ : F →+* F'} (h : HomQpgExtends σ φ)
    (x' : HomQpgCech (homQpgX4 k' F')) : ∃! x : HomQpgCech (homQpgX4 k F),
      ∃ (g : homQpgCocycles (homQpgX4 k F)) (g' : homQpgCocycles (homQpgX4 k' F')),
        homQpgClass _ g = x ∧ homQpgClass _ g' = x' ∧
          ∀ i j, g'.1 i j = Units.map (φ : F →* F') (g.1 i j) := by
  refine ⟨(homQpgBidegree k F).symm (homQpgBidegree k' F' x'), ?_, ?_⟩
  · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _
      ((homQpgBidegree k F).symm (homQpgBidegree k' F' x'))
    obtain ⟨g', h1, h2⟩ := hom_qpg_base_change h g
    refine ⟨g, g', hg, (homQpgBidegree k' F').injective ?_, h1⟩
    rw [h2]
    exact (congrArg _ hg).trans (MulEquiv.apply_symm_apply _ _)
  · rintro _ ⟨g, g', rfl, rfl, h1⟩
    obtain ⟨g'', h2, h3⟩ := hom_qpg_base_change h g
    have h4 : g' = g'' := Subtype.ext (funext fun i => funext fun j => (h1 i j).trans (h2 i j).symm)
    rw [h4, h3, MulEquiv.symm_apply_apply]

/-- The hypotheses on F hold for the fraction field of k[x^±, y^±]. So the Čech group of X over any
field k is ℤ². -/
noncomputable example (k : Type*) [Field k] :
    HomQpgCech (homQpgX4 k (FractionRing (HomQpgLaurent k))) ≃* Multiplicative (ℤ × ℤ) :=
  homQpgBidegree k (FractionRing (HomQpgLaurent k))

end Galois

end Manin
