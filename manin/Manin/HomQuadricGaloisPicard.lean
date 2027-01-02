import Manin.HomQuadricOpenPicard
import Mathlib.FieldTheory.AbsoluteGaloisGroup

/-!
# The split quadric Picard sequence as Galois modules

We change coefficients in the actual transition functions for the two
four-chart covers. The resulting maps on classes of locally free rank-one
sheaves are `homQgvBaseX` and `homQgvBaseU`. They are functorial under all
field embeddings. Theorems `hom_qgv_realize_x` and `hom_qgv_realize_u` compare
the operation with scalar extension on overlaps.

The Galois actions specialize this construction to field automorphisms.
See `hom_qgv_rulings`, `hom_qgv_equivariant` and `hom_qgv_absolute`.
The construction does not use a general pullback functor for module sheaves.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry Multiplicative
attribute [local instance] MvPolynomial.gradedAlgebra homQatGroup homQopGroup
universe u
local notation "I₄" => Fin 2 × Fin 2

abbrev HomQgvField (k : Type u) [Field k] := FractionRing (HomQpgLaurent k)
abbrev homQgvX (k : Type u) [Field k] := homQpgX4 k (HomQgvField k)
abbrev homQgvU (k : Type u) [Field k] := homQpgU4 k (HomQgvField k)

variable {k K L : Type u} [Field k] [Field K] [Field L] (σ : k →+* K)

/-! ## Field embeddings on the chart rings and their localizations -/

/-- Extend a field embedding coefficientwise, keeping both affine coordinates. -/
def homQgvLaurent : HomQpgLaurent k →+* HomQpgLaurent K :=
  AddMonoidAlgebra.liftNCRingHom ((algebraMap K (HomQpgLaurent K)).comp σ)
    (AddMonoidAlgebra.of K _) (fun _ _ => Commute.all _ _)

theorem hom_qgv_single (m : ℤ × ℤ) (a : k) :
    homQgvLaurent σ (AddMonoidAlgebra.single m a) = AddMonoidAlgebra.single m (σ a) := by
  change AddMonoidAlgebra.liftNC
    ((algebraMap K (HomQpgLaurent K)).comp σ).toAddMonoidHom
    (AddMonoidAlgebra.of K _) (AddMonoidAlgebra.single m a) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change AddMonoidAlgebra.single (0 : ℤ × ℤ) (σ a) * AddMonoidAlgebra.single m 1 = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

theorem hom_qgv_coeff (f : HomQpgLaurent k) (m : ℤ × ℤ) :
    homQgvLaurent σ f m = σ (f m) := by
  induction f using Finsupp.induction with
  | zero => rw [map_zero]; exact (map_zero σ).symm
  | @single_add d a f _ _ ih =>
    let g : HomQpgLaurent k := f
    change homQgvLaurent σ (AddMonoidAlgebra.single d a + g) m = _
    rw [map_add, hom_qgv_single]
    change AddMonoidAlgebra.single d (σ a) m + homQgvLaurent σ f m =
      σ (AddMonoidAlgebra.single d a m + f m)
    rw [ih, map_add, AddMonoidAlgebra.single_apply, AddMonoidAlgebra.single_apply]
    split <;> simp

theorem hom_qgv_injective : Function.Injective (homQgvLaurent σ) := by
  intro f g h
  apply Finsupp.ext
  intro m
  apply σ.injective
  rw [← hom_qgv_coeff, ← hom_qgv_coeff, h]

def homQgvFieldMap : HomQgvField k →+* HomQgvField K :=
  IsFractionRing.lift (g := (homQpgIncl K (HomQgvField K)).toRingHom.comp (homQgvLaurent σ))
    ((hom_qpg_incl_injective K _).comp (hom_qgv_injective σ))

theorem hom_qgv_incl (f : HomQpgLaurent k) :
    homQgvFieldMap σ (homQpgIncl k (HomQgvField k) f) =
      homQpgIncl K (HomQgvField K) (homQgvLaurent σ f) :=
  IsFractionRing.lift_algebraMap _ _

theorem hom_qgv_field_id :
    homQgvFieldMap (RingHom.id k) = RingHom.id (HomQgvField k) := by
  apply IsFractionRing.ringHom_ext (A := HomQpgLaurent k)
  intro f
  change homQgvFieldMap _ (homQpgIncl k (HomQgvField k) f) = homQpgIncl k (HomQgvField k) f
  rw [hom_qgv_incl]
  exact congrArg (homQpgIncl k (HomQgvField k)) (Finsupp.ext (hom_qgv_coeff _ f))

theorem hom_qgv_field_comp (τ : K →+* L) :
    homQgvFieldMap (τ.comp σ) = (homQgvFieldMap τ).comp (homQgvFieldMap σ) := by
  apply IsFractionRing.ringHom_ext (A := HomQpgLaurent k)
  intro f
  change homQgvFieldMap _ (homQpgIncl k (HomQgvField k) f) =
    homQgvFieldMap τ (homQgvFieldMap σ (homQpgIncl k (HomQgvField k) f))
  rw [hom_qgv_incl, hom_qgv_incl, hom_qgv_incl]
  apply congrArg (homQpgIncl L (HomQgvField L))
  apply Finsupp.ext
  intro m
  rw [hom_qgv_coeff, hom_qgv_coeff, hom_qgv_coeff]
  rfl

theorem hom_qgv_local (i : I₄) :
    homQgvFieldMap σ (homQpgLocalF k (HomQgvField k) i : HomQgvField k) =
      (homQpgLocalF K (HomQgvField K) i : HomQgvField K) := by
  rw [hom_qpg_localF_val, hom_qpg_localF_val, hom_qgv_incl, hom_qpg_local_eq,
    hom_qpg_local_eq, map_sub, hom_qgv_single, hom_qgv_single, map_one]

theorem hom_qgv_product (i j : I₄) {z : HomQgvField k}
    (h : z ∈ (homQgvX k).ring i j) : homQgvFieldMap σ z ∈ (homQgvX K).ring i j := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨homQgvLaurent σ f, ?_, (hom_qgv_incl σ f).symm⟩
  change f ∈ homQpgOverlap k i j at hf
  change homQgvLaurent σ f ∈ homQpgOverlap K i j
  rw [hom_qpg_overlap_eq] at hf ⊢
  intro m hm
  apply hf m
  rw [Finsupp.mem_support_iff] at hm ⊢
  rw [hom_qgv_coeff] at hm
  exact fun e => hm (by rw [e, map_zero])

theorem hom_qgv_open (i j : I₄) {z : HomQgvField k}
    (h : z ∈ (homQgvU k).ring i j) : homQgvFieldMap σ z ∈ (homQgvU K).ring i j := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n, ?_⟩
  have t := hom_qgv_product σ i j hn
  rw [map_mul, map_pow, hom_qgv_local] at t
  exact t

/-! ## Coefficient substitution on transitions before passing to classes -/

section Change
variable {S : HomQpgCover k (HomQgvField k) I₄}
  {T : HomQpgCover K (HomQgvField K) I₄}
  (h : ∀ i j, ∀ {z}, z ∈ S.ring i j → homQgvFieldMap σ z ∈ T.ring i j)

def homQgvUnits : (HomQgvField k)ˣ →* (HomQgvField K)ˣ :=
  Units.map (homQgvFieldMap σ).toMonoidHom

include h in
theorem hom_qgv_unit (i j : I₄) {v : (HomQgvField k)ˣ}
    (hv : v ∈ homQpgUnits (S.ring i j)) : homQgvUnits σ v ∈ homQpgUnits (T.ring i j) :=
  ⟨h i j hv.1, h i j hv.2⟩

def homQgvCycles : homQpgCocycles S →* homQpgCocycles T where
  toFun g := ⟨fun i j => homQgvUnits σ (g.1 i j),
    fun i j => hom_qgv_unit σ h i j (g.2.1 i j),
    fun i j l => by rw [← map_mul, g.2.2]⟩
  map_one' := Subtype.ext (funext fun _ => funext fun _ => map_one (homQgvUnits σ))
  map_mul' g f := Subtype.ext (funext fun i => funext fun j =>
    map_mul (homQgvUnits σ) (g.1 i j) (f.1 i j))

/-- Frame changes go to frame changes over the target field. -/
def homQgvCech : HomQpgCech S →* HomQpgCech T :=
  QuotientGroup.map _ _ (homQgvCycles σ h) fun g hg => by
    obtain ⟨a, ha, he⟩ := hom_qpg_coboundaries_mem.mp (Subgroup.mem_subgroupOf.mp hg)
    refine Subgroup.mem_subgroupOf.mpr (hom_qpg_coboundaries_mem.mpr
      ⟨fun i => homQgvUnits σ (a i), fun i => hom_qgv_unit σ h i i (ha i), ?_⟩)
    funext i j
    change homQgvUnits σ (a j) / homQgvUnits σ (a i) = homQgvUnits σ (g.1 i j)
    rw [← map_div]
    exact congrArg (homQgvUnits σ) (congrFun (congrFun he i) j)

theorem hom_qgv_class (g : homQpgCocycles S) :
    homQgvCech σ h (homQpgClass S g) = homQpgClass T (homQgvCycles σ h g) := rfl

end Change

abbrev homQgvCX : HomQpgCech (homQgvX k) →* HomQpgCech (homQgvX K) :=
  homQgvCech σ (hom_qgv_product σ)

abbrev homQgvCU : HomQpgCech (homQgvU k) →* HomQpgCech (homQgvU K) :=
  homQgvCech σ (hom_qgv_open σ)

theorem hom_qgv_res (x : HomQpgCech (homQgvX k)) :
    homQgvCU σ (homQpgRes k _ x) = homQpgRes K _ (homQgvCX σ x) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rfl

theorem hom_qgv_monomial (m : ℤ × ℤ) :
    homQgvUnits σ (homQpgX (HomQgvField k) k (ofAdd m)) =
      homQpgX (HomQgvField K) K (ofAdd m) := by
  apply Units.ext
  change homQgvFieldMap σ (homQpgIncl k (HomQgvField k) (AddMonoidAlgebra.single m 1)) =
    homQpgIncl K (HomQgvField K) (AddMonoidAlgebra.single m 1)
  rw [hom_qgv_incl, hom_qgv_single, map_one]

/-- The standard frames of *every* twist are defined over the base field. -/
theorem hom_qgv_twist (n : Multiplicative (ℤ × ℤ)) :
    homQgvCycles σ (hom_qgv_product σ) (homQpgTwistCocycle k (HomQgvField k) n) =
      homQpgTwistCocycle K (HomQgvField K) n :=
  Subtype.ext (funext fun i => funext fun j => hom_qgv_monomial σ (homQpgShift n.toAdd i j))

theorem hom_qgv_bidegree (x : HomQpgCech (homQgvX k)) :
    homQpgBidegree K _ (homQgvCX σ x) = homQpgBidegree k _ x := by
  obtain ⟨n,rfl⟩ : ∃ n : ℤ × ℤ,
      homQpgClass _ (homQpgTwistCocycle k (HomQgvField k) (ofAdd n)) = x :=
    ⟨(homQpgBidegree k _ x).toAdd, (homQpgBidegree k _).symm_apply_apply x⟩
  rw [homQgvCX, hom_qgv_class, hom_qgv_twist, hom_qpg_bidegree_twist, hom_qpg_bidegree_twist]

/-! ## Reading the transition class of an arbitrary rank-one sheaf -/

abbrev HomQgvPicU (k : Type u) [Field k] := HomQorPic (homQopU k)

def homQgvReadX (k : Type u) [Field k] : HomQgpIntrinsic k ≃* HomQpgCech (homQgvX k) :=
  ((homQatComparison k).trans (homQgpEquiv k)).trans (homQpiCompare k (HomQgvField k))

def homQgvCoordinate (k : Type u) [Field k] :
    HomQpgCech (homQgvU k) ≃* Multiplicative ℤ :=
  (hom_qpg_open_equiv k (HomQgvField k)).choose

def homQgvReadU (k : Type u) [Field k] : HomQgvPicU k ≃* HomQpgCech (homQgvU k) :=
  (homQopDegree k).trans (homQgvCoordinate k).symm

theorem hom_qgv_read_res (x : HomQgpIntrinsic k) :
    homQgvReadU k (homQopRestriction k x) = homQpgRes k _ (homQgvReadX k x) := by
  apply (homQgvCoordinate k).injective
  rw [homQgvReadU, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, hom_qop_restrict]
  exact ((hom_qpg_open_equiv k (HomQgvField k)).choose_spec (homQgvReadX k x)).symm

theorem hom_qgv_bundle (g : homQpiGlue k) :
    homQgvReadX k (homQatBundle k g) = homQpiMap k (HomQgvField k) g := by
  rw [homQgvReadX, MulEquiv.trans_apply, MulEquiv.trans_apply, hom_qat_bundle, hom_qgp_bundle]
  rfl

theorem hom_qgv_read_x {M : (homQpsX k).Modules} (hm : HomQgpRankOne M)
    (a : HomQgpFrame (homQgpOpen k) M) :
    homQgvReadX k (homQatClass k hm) = homQpiMap k (HomQgvField k) (homQgpData k a) := by
  rw [homQgvReadX, MulEquiv.trans_apply, MulEquiv.trans_apply, hom_qat_class k hm a,
    hom_qgp_bundle]
  rfl

/-- The comparison on the complement reads the actual transitions, for
every choice of frames. Lift the class and its change of frame by #88. -/
theorem hom_qgv_read_u {M : (homQopU k).toScheme.Modules} (hm : HomQgpRankOne M)
    (a : HomQgpFrame (fun i => (homQopU k).ι ⁻¹ᵁ homQgpOpen k i) M) :
    homQgvReadU k (homQoqClass k hm) =
      homQpgClass _ (homQopZ k (HomQgvField k) (homQorData k (homQopU k) a)) := by
  let c := homQorData k (homQopU k) a
  obtain ⟨x,hx⟩ := hom_qpg_res_surjective k (HomQgvField k)
    (homQpgClass _ (homQopZ k (HomQgvField k) c))
  obtain ⟨g,rfl⟩ := hom_qpi_onto k (HomQgvField k) x
  obtain ⟨r,hr⟩ := (hom_qop_gauge k (HomQgvField k) g c).mp hx
  have e : homQoqClass k hm = homQopRestriction k (homQatBundle k g) :=
    Quotient.sound (hom_qor_lift k (homQopU k) a g r hr)
  rw [e, hom_qgv_read_res, hom_qgv_bundle]
  exact hx

/-! ## Base change by transition classes -/

def homQgvBaseX : HomQgpIntrinsic k →* HomQgpIntrinsic K :=
  (homQgvReadX K).symm.toMonoidHom.comp ((homQgvCX σ).comp (homQgvReadX k).toMonoidHom)

def homQgvBaseU : HomQgvPicU k →* HomQgvPicU K :=
  (homQgvReadU K).symm.toMonoidHom.comp ((homQgvCU σ).comp (homQgvReadU k).toMonoidHom)

theorem hom_qgv_base_x (x : HomQgpIntrinsic k) :
    homQgvReadX K (homQgvBaseX σ x) = homQgvCX σ (homQgvReadX k x) :=
  (homQgvReadX K).apply_symm_apply _

theorem hom_qgv_base_u (x : HomQgvPicU k) :
    homQgvReadU K (homQgvBaseU σ x) = homQgvCU σ (homQgvReadU k x) :=
  (homQgvReadU K).apply_symm_apply _

theorem hom_qgv_restriction (x : HomQgpIntrinsic k) :
    homQgvBaseU σ (homQopRestriction k x) = homQopRestriction K (homQgvBaseX σ x) := by
  apply (homQgvReadU K).injective
  rw [hom_qgv_base_u, hom_qgv_read_res, hom_qgv_read_res, hom_qgv_base_x, hom_qgv_res]

theorem hom_qgv_degree_x (x : HomQgpIntrinsic k) :
    homQatDegree K (homQgvBaseX σ x) = homQatDegree k x := by
  change homQpgBidegree K _ (homQgvReadX K _) = homQpgBidegree k _ (homQgvReadX k x)
  rw [hom_qgv_base_x, hom_qgv_bidegree]

theorem hom_qgv_degree_u (y : HomQgvPicU k) :
    homQopDegree K (homQgvBaseU σ y) = homQopDegree k y := by
  obtain ⟨x,rfl⟩ : ∃ x, homQopRestriction k x = y := hom_qop_surjective k y
  rw [hom_qgv_restriction, hom_qop_restrict, hom_qop_restrict, hom_qgv_degree_x]

/-! ## Realization on the rings of sections of the two covers -/

section Lift
variable {R S : Type u} [CommRing R] [CommRing S]

/-- A homomorphism of section rings inducing coefficient substitution after evaluation. -/
structure HomQgvLift (σ : k →+* K) (v : R →+* HomQgvField k) (w : S →+* HomQgvField K) where
  map : R →+* S
  value : ∀ x, w (map x) = homQgvFieldMap σ (v x)

def homQgvFactor {D : Type u} [CommRing D] {w : S →+* D} (φ : R →+* D)
    (hw : Function.Injective w) (h : ∀ x, ∃ y, w y = φ x) :
    {f : R →+* S // ∀ x, w (f x) = φ x} := by
  choose f hf using h
  exact ⟨{
    toFun := f
    map_one' := hw (by rw [hf, map_one, map_one])
    map_mul' := fun x y => hw (by rw [hf, map_mul, map_mul, hf, hf])
    map_zero' := hw (by rw [hf, map_zero, map_zero])
    map_add' := fun x y => hw (by rw [hf, map_add, map_add, hf, hf]) }, hf⟩

def homQgvLift {v : R →+* HomQgvField k} {w : S →+* HomQgvField K}
    (hw : Function.Injective w) (h : ∀ x, ∃ y, w y = homQgvFieldMap σ (v x)) :
    HomQgvLift σ v w :=
  let f := homQgvFactor ((homQgvFieldMap σ).comp v) hw h
  ⟨f.val,f.property⟩


theorem hom_qgv_lift_id {v : R →+* HomQgvField k}
    (hv : Function.Injective v) (f : HomQgvLift (RingHom.id k) v v) (x : R) :
    f.map x = x := by
  apply hv
  rw [f.value, hom_qgv_field_id]
  rfl

theorem hom_qgv_lift_comp {D : Type u} [CommRing D] {τ : K →+* L}
    {v : R →+* HomQgvField k} {w : S →+* HomQgvField K} {z : D →+* HomQgvField L}
    (hz : Function.Injective z) (f : HomQgvLift σ v w) (g : HomQgvLift τ w z)
    (h : HomQgvLift (τ.comp σ) v z) (x : R) :
    h.map x = g.map (f.map x) := by
  apply hz
  rw [h.value, g.value, f.value, hom_qgv_field_comp, RingHom.comp_apply]

open scoped TensorProduct in
theorem hom_qgv_scalar {v : R →+* HomQgvField k} {w : S →+* HomQgvField K}
    (f : HomQgvLift σ v w) (a : Rˣ) :
    letI := f.map.toAlgebra
    ∀ t : S ⊗[R] R,
      TensorProduct.rid R S (LinearEquiv.baseChange R S R R (homQpiMul a) t) =
        homQpiMul (Units.map f.map.toMonoidHom a) (TensorProduct.rid R S t) := by
  letI := f.map.toAlgebra
  exact hom_qpi_base_change (S := S) a

end Lift

abbrev homQgvA (k : Type u) [Field k] (i : I₄) := homQopA k (HomQgvField k) i
abbrev homQgvB (k : Type u) [Field k] (i j : I₄) := homQopB k (HomQgvField k) i j

theorem hom_qgv_chart (i : I₄) (z : HomQgvField k) :
    (∃ x, (homQgvA k i).val x = z) ↔ z ∈ (homQgvX k).ring i i := by
  change _ ↔ z ∈ (homQpgOverlap k i i).map (homQpgIncl k (HomQgvField k))
  rw [hom_qpg_overlap_self]
  exact hom_qop_raw k (HomQgvField k) (homQgpA k i) z

theorem hom_qgv_pair (i j : I₄) (z : HomQgvField k) :
    (∃ x, (homQgvB k i j).val x = z) ↔ z ∈ (homQgvX k).ring i j :=
  hom_qop_raw k (HomQgvField k) (homQgpE k i j) z

def homQgvChartX (i : I₄) : HomQgvLift σ (homQgvA k i).val (homQgvA K i).val :=
  homQgvLift σ (homQgvA K i).inj fun x => (hom_qgv_chart i _).mpr
    (hom_qgv_product σ i i ((hom_qgv_chart i _).mp ⟨x,rfl⟩))

def homQgvPairX (i j : I₄) : HomQgvLift σ (homQgvB k i j).val (homQgvB K i j).val :=
  homQgvLift σ (homQgvB K i j).inj fun x => (hom_qgv_pair i j _).mpr
    (hom_qgv_product σ i j ((hom_qgv_pair i j _).mp ⟨x,rfl⟩))

def homQgvChartU (i : I₄) :
    HomQgvLift σ (homQopLift (homQgvA k i)) (homQopLift (homQgvA K i)) :=
  homQgvLift σ (hom_qop_inj _) fun x => (hom_qop_chart K _ i _).mpr
    (hom_qgv_open σ i i ((hom_qop_chart k _ i _).mp ⟨x,rfl⟩))

def homQgvPairU (i j : I₄) :
    HomQgvLift σ (homQopLift (homQgvB k i j)) (homQopLift (homQgvB K i j)) :=
  homQgvLift σ (hom_qop_inj _) fun x => (hom_qop_pair K _ i j _).mpr
    (hom_qgv_open σ i j ((hom_qop_pair k _ i j _).mp ⟨x,rfl⟩))

theorem hom_qgv_equation (i : I₄) :
    (homQgvChartX σ i).map (homQgvA k i).f = (homQgvA K i).f := by
  apply (homQgvA K i).inj
  rw [HomQgvLift.value, homQgvA, homQgvA, hom_qop_f, hom_qop_f, hom_qgv_local]

/-- Naturality for restriction from a chart to an overlap, on X and on U. -/
theorem hom_qgv_natural (i j l : I₄)
    (h : homQgpOpen k i ⊓ homQgpOpen k j ≤ homQgpOpen k l)
    (e : homQgpOpen K i ⊓ homQgpOpen K j ≤ homQgpOpen K l)
    (a : ∀ x, (homQgvB k i j).val (homQgpRes h x) = (homQgvA k l).val x)
    (b : ∀ x, (homQgvB K i j).val (homQgpRes e x) = (homQgvA K l).val x) :
    (∀ x, (homQgvPairX σ i j).map (homQgpRes h x) = homQgpRes e ((homQgvChartX σ l).map x)) ∧
    (∀ x, (homQgvPairU σ i j).map (homQgpRes (inf_le_inf le_rfl h) x) =
      homQgpRes (inf_le_inf le_rfl e) ((homQgvChartU σ l).map x)) := by
  constructor
  · intro x
    apply (homQgvB K i j).inj
    rw [HomQgvLift.value, b, HomQgvLift.value, a]
  · intro x
    apply hom_qop_inj (homQgvB K i j)
    rw [HomQgvLift.value, hom_qop_nat _ _ h a, hom_qop_nat _ _ e b, HomQgvLift.value]

theorem hom_qgv_left (i j : I₄) :
    (∀ x, (homQgvPairX σ i j).map (homQgpRes inf_le_left x) =
      homQgpRes inf_le_left ((homQgvChartX σ i).map x)) ∧
    (∀ x, (homQgvPairU σ i j).map (homQgpRes (hom_qop_i k i j) x) =
      homQgpRes (hom_qop_i K i j) ((homQgvChartU σ i).map x)) :=
  hom_qgv_natural σ i j i inf_le_left inf_le_left
    (hom_qop_left k _ i j) (hom_qop_left K _ i j)

theorem hom_qgv_right (i j : I₄) :
    (∀ x, (homQgvPairX σ i j).map (homQgpRes inf_le_right x) =
      homQgpRes inf_le_right ((homQgvChartX σ j).map x)) ∧
    (∀ x, (homQgvPairU σ i j).map (homQgpRes (hom_qop_j k i j) x) =
      homQgpRes (hom_qop_j K i j) ((homQgvChartU σ j).map x)) :=
  hom_qgv_natural σ i j j inf_le_right inf_le_right
    (hom_qop_right k _ i j) (hom_qop_right K _ i j)

theorem hom_qgv_localize (i j : I₄) (x : HomQgpR (homQgpOpen k i ⊓ homQgpOpen k j)) :
    (homQgvPairU σ i j).map (homQgpRes inf_le_right x) =
      homQgpRes inf_le_right ((homQgvPairX σ i j).map x) := by
  apply hom_qop_inj (homQgvB K i j)
  rw [HomQgvLift.value, hom_qop_lift, hom_qop_lift, HomQgvLift.value]

/-- Actual transition on a pair of product charts. -/
def homQgvEntry (g : homQpiGlue k) (i j : I₄) : HomQgpR (homQgpOpen k i ⊓ homQgpOpen k j) :=
  (homQgpCycle k g).g i j _ inf_le_left inf_le_right

theorem hom_qgv_value (g : homQpiGlue k) (i j : I₄) :
    (homQgvB k i j).val (homQgvEntry g i j) =
      ((homQpiToCocycle k (HomQgvField k) g).1 i j : HomQgvField k) := by
  change homQpiValue k (HomQgvField k) _ (homQgpE k i j ((homQgpCycle k g).g i j _
    inf_le_left inf_le_right)) = _
  rw [hom_qgp_coeff]
  rfl

theorem hom_qgv_transform (g : homQpiGlue k) (t : homQpiGlue K)
    (ht : homQpiToCocycle K (HomQgvField K) t =
      homQgvCycles σ (hom_qgv_product σ) (homQpiToCocycle k (HomQgvField k) g)) (i j : I₄) :
    (homQgvPairX σ i j).map (homQgvEntry g i j) = homQgvEntry t i j := by
  apply (homQgvB K i j).inj
  rw [HomQgvLift.value, hom_qgv_value g i j, hom_qgv_value t i j, ht]
  rfl

/-- Change coefficients on actual overlaps and glue. This works with the
transitions coming from *any* frame of *any* locally free line. -/
theorem hom_qgv_realize_x (g : homQpiGlue k) :
    ∃ t : homQpiGlue K, homQgvBaseX σ (homQatBundle k g) = homQatBundle K t ∧
      ∀ i j, (homQgvPairX σ i j).map (homQgvEntry g i j) = homQgvEntry t i j := by
  obtain ⟨t,ht⟩ := (hom_qpi_bijective K (HomQgvField K)).2
    (homQgvCycles σ (hom_qgv_product σ) (homQpiToCocycle k (HomQgvField k) g))
  refine ⟨t, ?_, hom_qgv_transform σ g t ht⟩
  · apply (homQgvReadX K).injective
    rw [hom_qgv_base_x, hom_qgv_bundle, hom_qgv_bundle, homQpiMap, homQpiMap,
      MonoidHom.comp_apply, MonoidHom.comp_apply, ht]
    rfl

section Frames
open Opposite
variable {M : (homQopU k).toScheme.Modules}
    (a : HomQgpFrame (fun i => (homQopU k).ι ⁻¹ᵁ homQgpOpen k i) M)

theorem hom_qgv_adjust (r : ∀ i, (HomQgpR (homQopCover k i))ˣ) (i j : I₄)
    (W : (homQpsX k).Opens) (hi : W ≤ homQopCover k i) (hj : W ≤ homQopCover k j) :
    (homQorData k (homQopU k) (homQorAdjust k (homQopU k) a r)).g i j W hi hj *
      homQgpRes hj (r j) =
    homQgpRes hi (r i) * (homQorData k (homQopU k) a).g i j W hi hj := by
  let V := homQopU k
  obtain ⟨Z,rfl⟩ := hom_qor_open k V (hi.trans inf_le_left)
  let p := hom_qor_pre k V hi
  let q := hom_qor_pre k V hj
  let s := (a.coord j Z q).symm 1
  have hs : a.coord j Z q s = 1 := LinearEquiv.apply_symm_apply _ _
  have ha := hom_qor_read k V a i j Z hi hj s
  rw [hs,mul_one] at ha
  let b := homQorAdjust k V a r
  have hb := hom_qor_read k V b i j Z hi hj s
  change homQgpRes hi (r i) * (show HomQgpR (V.ι ''ᵁ Z) from a.coord i Z p s) =
    homQorRead k V b i j _ hi hj *
      (homQgpRes hj (r j) * (show HomQgpR (V.ι ''ᵁ Z) from a.coord j Z q s)) at hb
  rw [ha, hs] at hb
  change _ = _ * (_ * (1 : HomQgpR (V.ι ''ᵁ Z))) at hb
  rw [mul_one] at hb
  exact hb.symm

abbrev homQgvZ := homQopZ k (HomQgvField k) (homQorData k (homQopU k) a)

theorem hom_qgv_adjust_z (r : ∀ i, (HomQgpR (homQopCover k i))ˣ) (i j : I₄) :
    (homQgvZ (homQorAdjust k (homQopU k) a r)).1 i j * homQopUnit k (HomQgvField k) j (r j) =
      homQopUnit k (HomQgvField k) i (r i) * (homQgvZ a).1 i j := by
  apply Units.ext
  have e := congrArg (homQopLift (homQgvB k i j))
    (hom_qgv_adjust a r i j _ (hom_qop_i k i j) (hom_qop_j k i j))
  rw [map_mul, map_mul, hom_qop_nat _ _ inf_le_right (hom_qop_right k _ i j),
    hom_qop_nat _ _ inf_le_left (hom_qop_left k _ i j)] at e
  exact e

/-- Any chosen cocycle in the class is attained by changing the frame. -/
theorem hom_qgv_frame (z : homQpgCocycles (homQgvU k))
    (h : homQpgClass _ z = homQpgClass _ (homQgvZ a)) :
    ∃ b : HomQgpFrame (fun i => (homQopU k).ι ⁻¹ᵁ homQgpOpen k i) M, homQgvZ b = z := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, hom_qpg_coboundaries_mem] at h
  obtain ⟨u,hu,he⟩ := h
  choose r hr using fun i => (hom_qop_unit k (HomQgvField k) i (u i)).mp (hu i)
  refine ⟨homQorAdjust k (homQopU k) a r, Subtype.ext ?_⟩
  funext i j
  apply mul_right_cancel (b := homQopUnit k (HomQgvField k) j (r j))
  rw [hom_qgv_adjust_z,hr,hr]
  have e : u j / u i = (z.1 i j)⁻¹ * (homQgvZ a).1 i j := congrFun (congrFun he i) j
  rw [inv_mul_eq_iff_eq_mul.mp e.symm, mul_comm (u i), mul_assoc, div_mul_cancel]

end Frames

/-- The image of a framed sheaf on the complement admits a representative
whose transitions on every punctured overlap are the scalar extensions. -/
theorem hom_qgv_realize_u {M : (homQopU k).toScheme.Modules} (hm : HomQgpRankOne M)
    (a : HomQgpFrame (fun i => (homQopU k).ι ⁻¹ᵁ homQgpOpen k i) M) :
    ∃ (N : (homQopU K).toScheme.Modules) (hn : HomQgpRankOne N)
      (b : HomQgpFrame (fun i => (homQopU K).ι ⁻¹ᵁ homQgpOpen K i) N),
      homQgvBaseU σ (homQoqClass k hm) = homQoqClass K hn ∧
      ∀ i j, (homQgvPairU σ i j).map (homQopEntry k (homQorData k (homQopU k) a) i j) =
        (homQopEntry K (homQorData K (homQopU K) b) i j : HomQgpR (homQopW K i j)) := by
  obtain ⟨⟨N,hn⟩,he⟩ := Quotient.exists_rep (homQgvBaseU σ (homQoqClass k hm))
  change homQoqClass K hn = _ at he
  obtain ⟨b⟩ := hom_qof_frames (hom_qop_affine K) (homQopEquiv K (HomQgvField K)) N hn
  have e : homQpgClass _ (homQgvCycles σ (hom_qgv_open σ) (homQgvZ a)) =
      homQpgClass _ (homQgvZ b) := by
    rw [homQgvZ, homQgvZ, ← hom_qgv_class, ← hom_qgv_read_u hm a,
      ← hom_qgv_read_u hn b, he, hom_qgv_base_u]
  obtain ⟨c,hc⟩ := hom_qgv_frame b _ e
  refine ⟨N,hn,c,he.symm,fun i j => ?_⟩
  apply hom_qop_inj (homQgvB K i j)
  rw [HomQgvLift.value]
  exact (congrArg Units.val (congrFun (congrFun (congrArg Subtype.val hc) i) j)).symm

/-! ## Descent from the split model and the diagonal lattice -/

def homQgvTwist (k : Type u) [Field k] (n : ℤ × ℤ) : HomQgpIntrinsic k :=
  (homQgvReadX k).symm
    (homQpgClass _ (homQpgTwistCocycle k (HomQgvField k) (ofAdd n)))

theorem hom_qgv_degree_twist (n : ℤ × ℤ) : homQatDegree k (homQgvTwist k n) = ofAdd n := by
  change homQpgBidegree k _ (homQgvReadX k (homQgvTwist k n)) = _
  rw [homQgvTwist, MulEquiv.apply_symm_apply, hom_qpg_bidegree_twist]

theorem hom_qgv_descend (n : ℤ × ℤ) :
    homQgvBaseX σ (homQgvTwist k n) = homQgvTwist K n := by
  apply (homQgvReadX K).injective
  rw [hom_qgv_base_x, homQgvTwist, homQgvTwist, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply, homQgvCX, hom_qgv_class, hom_qgv_twist]

theorem hom_qgv_diagonal :
    homQgvBaseX σ (homQodDiagonal k) = homQodDiagonal K := by
  apply (homQatDegree K).injective
  rw [hom_qgv_degree_x, hom_qod_degree, hom_qod_degree]

theorem hom_qgv_bijective_x : Function.Bijective (homQgvBaseX σ) := by
  have e : homQgvBaseX σ = ((homQatDegree k).trans (homQatDegree K).symm).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    exact (homQatDegree K).eq_symm_apply.mpr (hom_qgv_degree_x σ x)
  rw [e]
  exact MulEquiv.bijective _

theorem hom_qgv_bijective_u : Function.Bijective (homQgvBaseU σ) := by
  have e : homQgvBaseU σ = ((homQopDegree k).trans (homQopDegree K).symm).toMonoidHom := by
    apply MonoidHom.ext
    intro y
    exact (homQopDegree K).eq_symm_apply.mpr (hom_qgv_degree_u σ y)
  rw [e]
  exact MulEquiv.bijective _

theorem hom_qgv_comp_x (τ : K →+* L) (x : HomQgpIntrinsic k) :
    homQgvBaseX (τ.comp σ) x = homQgvBaseX τ (homQgvBaseX σ x) := by
  apply (homQatDegree L).injective
  rw [hom_qgv_degree_x, hom_qgv_degree_x, hom_qgv_degree_x]

theorem hom_qgv_comp_u (τ : K →+* L) (y : HomQgvPicU k) :
    homQgvBaseU (τ.comp σ) y = homQgvBaseU τ (homQgvBaseU σ y) := by
  apply (homQopDegree L).injective
  rw [hom_qgv_degree_u, hom_qgv_degree_u, hom_qgv_degree_u]

theorem hom_qgv_end_x (τ : k →+* k) (x : HomQgpIntrinsic k) : homQgvBaseX τ x = x :=
  (homQatDegree k).injective (hom_qgv_degree_x τ x)

theorem hom_qgv_end_u (τ : k →+* k) (y : HomQgvPicU k) : homQgvBaseU τ y = y :=
  (homQopDegree k).injective (hom_qgv_degree_u τ y)

def homQgvBoundary (k : Type u) [Field k] : Multiplicative ℤ →* HomQgpIntrinsic k where
  toFun m := homQodDiagonal k ^ m.toAdd
  map_one' := zpow_zero _
  map_mul' m n := zpow_add _ m.toAdd n.toAdd

theorem hom_qgv_boundary (m : ℤ) :
    homQatDegree k (homQgvBoundary k (ofAdd m)) = ofAdd (m,m) := by
  change homQatDegree k (homQodDiagonal k ^ m) = _
  rw [map_zpow, hom_qod_degree, ← ofAdd_zsmul, Prod.smul_mk, zsmul_eq_mul, Int.cast_id,
    mul_one]

theorem hom_qgv_exact (k : Type u) [Field k] :
    Function.Injective (homQgvBoundary k) ∧
    (homQgvBoundary k).range = (homQopRestriction k).ker ∧
    Function.Surjective (homQopRestriction k) := by
  refine ⟨fun m n e => toAdd.injective (hom_qop_boundary k (show
    homQodDiagonal k ^ m.toAdd = homQodDiagonal k ^ n.toAdd from e)), ?_, hom_qop_surjective k⟩
  rw [hom_qop_kernel]
  ext x
  rw [MonoidHom.mem_range, Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨n,e⟩ => ⟨n.toAdd,e⟩,fun ⟨m,e⟩ => ⟨ofAdd m,e⟩⟩

/-! ## Galois actions

The convention is a left action. On coefficients, γδ applies δ first.
The actions are defined via transition pullback before proving triviality.
-/

section Galois

variable (F E : Type u) [Field F] [Field E] [Algebra F E]

def homQgvActionX : MulDistribMulAction (E ≃ₐ[F] E) (HomQgpIntrinsic E) where
  smul γ x := homQgvBaseX γ.toRingEquiv.toRingHom x
  one_smul x := hom_qgv_end_x _ x
  mul_smul γ δ x := hom_qgv_comp_x δ.toRingEquiv.toRingHom γ.toRingEquiv.toRingHom x
  smul_mul γ x y := map_mul (homQgvBaseX γ.toRingEquiv.toRingHom) x y
  smul_one γ := map_one (homQgvBaseX γ.toRingEquiv.toRingHom)

def homQgvActionU : MulDistribMulAction (E ≃ₐ[F] E) (HomQgvPicU E) where
  smul γ y := homQgvBaseU γ.toRingEquiv.toRingHom y
  one_smul y := hom_qgv_end_u _ y
  mul_smul γ δ y := hom_qgv_comp_u δ.toRingEquiv.toRingHom γ.toRingEquiv.toRingHom y
  smul_mul γ x y := map_mul (homQgvBaseU γ.toRingEquiv.toRingHom) x y
  smul_one γ := map_one (homQgvBaseU γ.toRingEquiv.toRingHom)

attribute [local instance] homQgvActionX homQgvActionU

theorem hom_qgv_fixed (γ : E ≃ₐ[F] E) :
    (∀ x : HomQgpIntrinsic E, γ • x = x) ∧ (∀ y : HomQgvPicU E, γ • y = y) :=
  ⟨hom_qgv_end_x γ.toRingEquiv.toRingHom, hom_qgv_end_u γ.toRingEquiv.toRingHom⟩

theorem hom_qgv_rulings (γ : E ≃ₐ[F] E) :
    homQgvBaseX (algebraMap F E) (homQgvTwist F (1,0)) = homQgvTwist E (1,0) ∧
    homQgvBaseX (algebraMap F E) (homQgvTwist F (0,1)) = homQgvTwist E (0,1) ∧
    homQgvBaseX (algebraMap F E) (homQodDiagonal F) = homQodDiagonal E ∧
    γ • homQgvTwist E (1,0) = homQgvTwist E (1,0) ∧
    γ • homQgvTwist E (0,1) = homQgvTwist E (0,1) ∧
    γ • homQodDiagonal E = homQodDiagonal E :=
  ⟨hom_qgv_descend _ _, hom_qgv_descend _ _, hom_qgv_diagonal _,
    (hom_qgv_fixed F E γ).1 _, (hom_qgv_fixed F E γ).1 _, (hom_qgv_fixed F E γ).1 _⟩

/-- Equivariance for the trivial actions on the boundary lattice and
the degree lattices. The second square is natural under *all* embeddings. -/
theorem hom_qgv_equivariant (γ : E ≃ₐ[F] E) :
    (∀ m, γ • homQgvBoundary E m = homQgvBoundary E m) ∧
    (∀ x, γ • homQopRestriction E x = homQopRestriction E (γ • x)) ∧
    (∀ x, homQatDegree E (γ • x) = homQatDegree E x) ∧
    (∀ y, homQopDegree E (γ • y) = homQopDegree E y) :=
  ⟨fun m => (hom_qgv_fixed F E γ).1 (homQgvBoundary E m), hom_qgv_restriction γ.toRingEquiv.toRingHom,
    hom_qgv_degree_x γ.toRingEquiv.toRingHom, hom_qgv_degree_u γ.toRingEquiv.toRingHom⟩

end Galois

section Absolute
variable (F : Type u) [Field F]

def homQgvAbsoluteX :
    MulDistribMulAction (Field.absoluteGaloisGroup F) (HomQgpIntrinsic (AlgebraicClosure F)) :=
  homQgvActionX F (AlgebraicClosure F)

def homQgvAbsoluteU :
    MulDistribMulAction (Field.absoluteGaloisGroup F) (HomQgvPicU (AlgebraicClosure F)) :=
  homQgvActionU F (AlgebraicClosure F)

attribute [local instance] homQgvAbsoluteX homQgvAbsoluteU

/-- The split boundary-to-open sequence over the algebraic closure.
This applies in particular to every number field. -/
theorem hom_qgv_absolute :
    let E := AlgebraicClosure F
    Function.Injective (homQgvBoundary E) ∧
    (homQgvBoundary E).range = (homQopRestriction E).ker ∧
    Function.Surjective (homQopRestriction E) ∧
    (∀ m : ℤ, homQatDegree E (homQgvBoundary E (ofAdd m)) = ofAdd (m,m)) ∧
    (∀ x, homQopDegree E (homQopRestriction E x) = homQpgChar (homQatDegree E x)) ∧
    ∀ γ : Field.absoluteGaloisGroup F,
      (∀ m, γ • homQgvBoundary E m = homQgvBoundary E m) ∧
      (∀ x, γ • homQopRestriction E x = homQopRestriction E (γ • x)) ∧
      (∀ x : HomQgpIntrinsic E, γ • x = x) ∧ (∀ y : HomQgvPicU E, γ • y = y) := by
  let E := AlgebraicClosure F
  obtain ⟨hi,he,hs⟩ := hom_qgv_exact E
  refine ⟨hi,he,hs,hom_qgv_boundary,hom_qop_restrict E,fun γ => ?_⟩
  exact ⟨(hom_qgv_equivariant F E γ).1, (hom_qgv_equivariant F E γ).2.1, hom_qgv_fixed F E γ⟩

/-- Continuity includes the usual discrete topologies on the Picard groups. -/
theorem hom_qgv_continuous [TopologicalSpace (HomQgpIntrinsic (AlgebraicClosure F))]
    [TopologicalSpace (HomQgvPicU (AlgebraicClosure F))] :
    Continuous (fun p : Field.absoluteGaloisGroup F × HomQgpIntrinsic (AlgebraicClosure F) =>
      p.1 • p.2) ∧
    Continuous (fun p : Field.absoluteGaloisGroup F × HomQgvPicU (AlgebraicClosure F) =>
      p.1 • p.2) := by
  constructor
  · exact continuous_snd.congr (fun p => ((hom_qgv_fixed F (AlgebraicClosure F) p.1).1 p.2).symm)
  · exact continuous_snd.congr (fun p => ((hom_qgv_fixed F (AlgebraicClosure F) p.1).2 p.2).symm)

end Absolute

end
end Manin
