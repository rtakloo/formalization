import Manin.UnitaryActualTorusQuotient
import Mathlib.Algebra.Exact
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.RepresentationTheory.Invariants

/-! §7, v1 lines 2376–2431. The geometric character lattice carries a supplied
Galois action. Its fixed characters give `M_F`. The logarithmic lattice is
the integral dual of `M_F`, whereas rational cocharacters are the fixed
vectors of the contragredient representation. We restrict geometric
boundary valuations to `M_F` before forming the boundary map.

The divisor sequence, the inclusion into the Picard group and the comparison
with first cohomology are separate geometric inputs. The general split-lattice
calculation comes from bootstrap e16dc1f, `TorusCoordinates`, `TorusIndex`
and `TorusJacobian`. The arithmetic branch uses its explicit interface below. -/

namespace Manin

open MeasureTheory

variable {Γ M : Type*} [Group Γ] [AddCommGroup M] (ρ : Representation ℤ Γ M)

/-- Rational characters of the torus. -/
noncomputable abbrev UnitaryTorusCharacters := ρ.invariants

/-- Rational cocharacters, fixed under the contragredient action. -/
noncomputable abbrev UnitaryTorusCocharacters := ρ.dual.invariants

/-- The lattice of the logarithmic quotient. -/
noncomputable abbrev UnitaryTorusLattice := Module.Dual ℤ (UnitaryTorusCharacters ρ)

/-- Restriction to rational characters, also defined for geometric cocharacters. -/
noncomputable def unitaryTorusRestrict : Module.Dual ℤ M →ₗ[ℤ] UnitaryTorusLattice ρ :=
  ρ.invariants.subtype.dualMap

theorem unitary_torus_restrict_invariant (x : Module.Dual ℤ M) (γ : Γ) :
    unitaryTorusRestrict ρ (ρ.dual γ x) = unitaryTorusRestrict ρ x := by
  ext m
  change x (ρ γ⁻¹ m.val) = x m.val
  rw [m.property γ⁻¹]

variable {Ω K : Type*} [MulAction Γ Ω] (v : Ω → Module.Dual ℤ M)
    (hv : ∀ γ x, v (γ • x) = ρ.dual γ (v x))

include hv in
/-- The valuation is fixed by the stabilizer of its geometric component. -/
theorem unitary_torus_valuation_fixed (x : Ω) (γ : Γ) (h : γ • x = x) :
    ρ.dual γ (v x) = v x := by
  rw [← hv, h]

include hv in
/-- Every representative of a rational boundary component gives the same
functional on rational characters. -/
theorem unitary_torus_valuation_orbit (x y : Ω) (h : ∃ γ : Γ, γ • x = y) :
    unitaryTorusRestrict ρ (v x) = unitaryTorusRestrict ρ (v y) := by
  obtain ⟨γ, rfl⟩ := h
  rw [hv, unitary_torus_restrict_invariant]

variable [Fintype K] (w : K → Module.Dual ℤ M)

/-- The transpose of the boundary map on character lattices. -/
noncomputable def unitaryTorusDivisor : UnitaryTorusCharacters ρ →ₗ[ℤ] (K → ℤ) :=
  LinearMap.pi fun j ↦ unitaryTorusRestrict ρ (w j)

/-- The sum of the boundary cocharacters with integral coefficients. -/
noncomputable def unitaryTorusBoundary :
    (K → ℤ) →ₗ[ℤ] UnitaryTorusLattice ρ :=
  (Pi.basisFun ℤ K).constr ℤ fun j ↦ unitaryTorusRestrict ρ (w j)

theorem unitary_torus_boundary_eval (u : K → ℤ) (m : UnitaryTorusCharacters ρ) :
    unitaryTorusBoundary ρ w u m = ∑ j, u j * w j m.val := by
  rw [unitaryTorusBoundary, Basis.constr_apply_fintype, Pi.basisFun_equivFun]
  simp only [LinearEquiv.refl_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem unitary_torus_boundary_transpose (u : K → ℤ) :
    unitaryTorusBoundary ρ w u =
      (unitaryTorusDivisor ρ w).dualMap ((Pi.basisFun ℤ K).constr ℤ u) := by
  ext m
  rw [unitary_torus_boundary_eval, LinearMap.dualMap_apply, Basis.constr_apply_fintype,
    Pi.basisFun_equivFun]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The real boundary functional in the logarithmic coordinates of A67. -/
noncomputable def unitaryTorusRealBoundary (u : K → ℝ) :
    UnitaryTorusCharacters ρ →ₗ[ℤ] ℝ :=
  ((Pi.basisFun ℤ K).constr ℝ u).comp (unitaryTorusDivisor ρ w)

theorem unitary_torus_real_boundary_eval (u : K → ℝ) (m : UnitaryTorusCharacters ρ) :
    unitaryTorusRealBoundary ρ w u m = ∑ j, u j * (w j m.val : ℝ) := by
  rw [unitaryTorusRealBoundary, LinearMap.comp_apply, Basis.constr_apply_fintype,
    Pi.basisFun_equivFun]
  exact Finset.sum_congr rfl fun j _ ↦ (zsmul_eq_mul _ _).trans (mul_comm _ _)

variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    {J : Type}
    (a : Basis J ℤ P) (g : (K → ℤ) →ₗ[ℤ] P)
    (hex : Function.Exact (unitaryTorusDivisor ρ w) g)
    (hf : Function.Injective (unitaryTorusDivisor ρ w)) (hg : Function.Surjective g)

include a hex hf hg in
omit [Fintype K] in
/-- An integral section of the divisor class map and a retraction of its kernel. -/
theorem unitary_torus_integral_section :
    ∃ (s : P →ₗ[ℤ] (K → ℤ)) (r : (K → ℤ) →ₗ[ℤ] UnitaryTorusCharacters ρ),
      (∀ p, g (s p) = p) ∧ ∀ m, r (unitaryTorusDivisor ρ w m) = m := by
  letI := Module.Projective.of_basis a
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  let e := hex.splitSurjectiveEquiv hf ⟨s, hs⟩
  refine ⟨s, (LinearMap.fst ℤ _ _).comp e.val.toLinearMap, LinearMap.congr_fun hs, ?_⟩
  intro m
  have hm : e.val (unitaryTorusDivisor ρ w m) = (m, 0) :=
    (congrArg e.val (LinearMap.congr_fun e.property.1 m)).trans (e.val.apply_symm_apply _)
  exact congrArg Prod.fst hm

include a hex hf hg in
theorem unitary_torus_boundary_surjective :
    Function.Surjective (unitaryTorusBoundary ρ w) := by
  obtain ⟨_, r, _, hr⟩ := unitary_torus_integral_section ρ w a g hex hf hg
  intro x
  let b := Pi.basisFun ℤ K
  refine ⟨(b.constr ℤ).symm (x.comp r), ?_⟩
  rw [unitary_torus_boundary_transpose, LinearEquiv.apply_symm_apply]
  exact LinearMap.ext fun m ↦ congrArg x (hr m)

include hex in
/-- The real kernel consists precisely of the duals pulled back by the
divisor class map. The transpose of the chosen section recovers each dual. -/
theorem unitary_torus_boundary_kernel (s : P →ₗ[ℤ] (K → ℤ)) (hs : ∀ p, g (s p) = p)
    (u : K → ℝ) :
    unitaryTorusRealBoundary ρ w u = 0 ↔
      (((Pi.basisFun ℤ K).constr ℝ u).comp s).comp g = (Pi.basisFun ℤ K).constr ℝ u := by
  let φ := (Pi.basisFun ℤ K).constr ℝ u
  constructor
  · intro hu
    ext z
    obtain ⟨m, hm⟩ := (hex (z - s (g z))).mp (by rw [map_sub, hs, sub_self])
    have hz : φ (unitaryTorusDivisor ρ w m) = 0 := DFunLike.congr_fun hu m
    rw [hm, map_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro hu
    ext m
    change (Pi.basisFun ℤ K).constr ℝ u (unitaryTorusDivisor ρ w m) = 0
    rw [← hu, LinearMap.comp_apply, hex.apply_apply_eq_zero, map_zero]

variable {I : Type} [Fintype J] [Fintype I]
    {L : Type*} [AddCommGroup L] (d : Basis I ℤ L)
    (c : Basis J ℤ Q) (ι : P →ₗ[ℤ] Q)

/-- Picard lattice measure in the coordinates of the boundary lattice.
This is the restriction of the Picard dual in the chosen integral bases. -/
noncomputable def unitaryTorusPicardMeasure : Measure (J → ℝ) :=
  volume.map (fun u : J → ℝ ↦ fun j ↦ c.constr ℝ u (ι (a j)))

/-- The general split-lattice calculation from bootstrap e16dc1f.
The first two clauses are `torus_index_dual` and `torus_picard_volume`.
The last is `torus_coordinate_jacobian`, using `torus_coordinate_split`
and `torus_dual_matrix_apply` to express the transposes by evaluation.
Here the two maps in the exact sequence are arbitrary. -/
def UnitaryTorusCoordinateInput : Prop :=
  Function.Injective ι →
  Nat.card (Module.Dual ℤ P ⧸ LinearMap.range ι.dualMap) =
      Nat.card (Q ⧸ LinearMap.range ι) ∧
  ENNReal.ofReal (Nat.card (Q ⧸ LinearMap.range ι) : ℝ) •
      unitaryTorusPicardMeasure a c ι = volume ∧
  ∀ (f : L →ₗ[ℤ] (J ⊕ I → ℤ)) (p : (J ⊕ I → ℤ) →ₗ[ℤ] P)
    (s : P →ₗ[ℤ] (J ⊕ I → ℤ)), Function.Exact f p → Function.Injective f →
    (∀ x, p (s x) = x) →
    volume.map (fun u : J ⊕ I → ℝ ↦
        let φ := (Pi.basisFun ℤ (J ⊕ I)).constr ℝ u
        ((fun j ↦ φ (s (a j))), fun i ↦ φ (f (d i)))) =
      ENNReal.ofReal (Nat.card (Q ⧸ LinearMap.range ι) : ℝ) •
        (unitaryTorusPicardMeasure a c ι).prod (volume : Measure (I → ℝ))

variable (w' : J ⊕ I → Module.Dual ℤ M) (b : Basis I ℤ (UnitaryTorusCharacters ρ))
    (p : (J ⊕ I → ℤ) →ₗ[ℤ] P)
    (h : Function.Exact (unitaryTorusDivisor ρ w') p)
    (hinj : Function.Injective (unitaryTorusDivisor ρ w')) (hsurj : Function.Surjective p)

include h hinj hsurj in
/-- Equation (torjac) in the boundary and rational character bases.
The finite first cohomology group is identified with the Picard quotient
by the supplied comparison. The section is chosen over the integers. -/
theorem unitary_torus_covolume {H : Type*} [Finite H]
    (h₁ : (Q ⧸ LinearMap.range ι) ≃ H)
    (hi : Function.Injective ι) (hcoord : UnitaryTorusCoordinateInput a b c ι) :
    ∃ s : P →ₗ[ℤ] (J ⊕ I → ℤ), (∀ x, p (s x) = x) ∧
      Nat.card (Module.Dual ℤ P ⧸ LinearMap.range ι.dualMap) = Nat.card H ∧
      ENNReal.ofReal (Nat.card H : ℝ) • unitaryTorusPicardMeasure a c ι = volume ∧
      volume.map (fun u : J ⊕ I → ℝ ↦
          ((fun j ↦ (Pi.basisFun ℤ (J ⊕ I)).constr ℝ u (s (a j))),
            unitaryTorusLogCoordinates b (unitaryTorusRealBoundary ρ w' u))) =
        ENNReal.ofReal (Nat.card H : ℝ) •
          (unitaryTorusPicardMeasure a c ι).prod (volume : Measure (I → ℝ)) := by
  obtain ⟨s, _, hs, _⟩ := unitary_torus_integral_section ρ w' a p h hinj hsurj
  rw [← Nat.card_congr h₁]
  obtain ⟨hindex, hvol, hsplit⟩ := hcoord hi
  exact ⟨s, hs, hindex, hvol, hsplit _ _ s h hinj hs⟩

end Manin
