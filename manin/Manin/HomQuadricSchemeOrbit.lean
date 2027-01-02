import Manin.HomQuadricBrauerOrbit
import Manin.HomQuadricProductSchemeIso
import Manin.HomRestrictedMetricJacobian
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The open orbit of ℙ¹ × ℙ¹ as the scheme T\SL₂ (issue #81).

Source: arXiv:2612.37749v1, §13, U = H\G with the right action z·g, for G = SL₂ and H = T the split
diagonal torus t ↦ diag(t, t⁻¹). The scheme ℙ¹ × ℙ¹ with its four charts is that of
`HomQuadricProductSchemeIso` (#69). The matrix model of the points is that of
`HomOrbitHeightCompatibility` and `HomQuadricBrauerOrbit` (#60).

* `homQsoU k` is the open complement of the range of the relative diagonal, for a field k.
* `homQsoIso k`: U is isomorphic over k to Spec A, A = k[x, y, z, w]/(x + w − 1, xw − yz).
* `hom_qso_u_torsor`, `hom_qso_u_quotient`, `hom_qso_u_triv`: the map SL₂ → U is a T-torsor,
  trivial on each of the four opens P_c Q_d ≠ 0, and it is the quotient of SL₂ by T in the category
  of schemes.
* `homQsoUPts`: U(R) for every k-algebra R in the universe of k, natural in R, with the right action M·h = h⁻¹Mh.
* `homQsoAdelicPts`, `hom_qso_adelic_borel`: U(𝔸_F) and its Borel σ-algebra are those used in #60
  and #51, for a number field F.

Orientation: z₀ = diag(1, 0), and g with rows a, b maps to z₀·g = g⁻¹z₀g and to the pair of points
([a₀ : a₁], [b₀ : b₁]). T acts on the left of SL₂.

Haar measures, masses, Brauer groups and heights are not treated. -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix MulOpposite
open scoped RightActions
universe u

/-! ### Matrices of trace one and determinant zero over a commutative ring -/

section Points

/-- The 2 × 2 matrices of trace one and determinant zero over a commutative ring R. Over a field
this is `HomOhcQuadric`, by definition. -/
def HomQsoPt (R : Type*) [CommRing R] := {M : Matrix (Fin 2) (Fin 2) R // M.trace = 1 ∧ M.det = 0}

variable {R S : Type*} [CommRing R] [CommRing S]

theorem hom_qso_pt_ext {M N : HomQsoPt R} (h : ∀ i j, M.1 i j = N.1 i j) : M = N :=
  Subtype.ext (Matrix.ext h)

/-- The two equations in coordinates. -/
theorem hom_qso_pt_eqs (M : HomQsoPt R) :
    M.1 0 0 + M.1 1 1 = 1 ∧ M.1 0 0 * M.1 1 1 = M.1 0 1 * M.1 1 0 :=
  ⟨(trace_fin_two M.1).symm.trans M.2.1, sub_eq_zero.mp ((det_fin_two M.1).symm.trans M.2.2)⟩

theorem hom_qso_map_trace (f : R →+* S) (N : Matrix (Fin 2) (Fin 2) R) :
    (N.map f).trace = f N.trace := by
  rw [trace_fin_two, trace_fin_two, map_add, map_apply, map_apply]

/-- Base change along a ring map. -/
def homQsoPtMap (f : R →+* S) (M : HomQsoPt R) : HomQsoPt S :=
  ⟨M.1.map f, by
    rw [trace_fin_two, map_apply, map_apply, ← map_add, (hom_qso_pt_eqs M).1, map_one], by
    rw [det_fin_two, map_apply, map_apply, map_apply, map_apply, ← map_mul, ← map_mul,
      (hom_qso_pt_eqs M).2, sub_self]⟩

theorem hom_qso_pt_map_apply (f : R →+* S) (M : HomQsoPt R) (i j : Fin 2) :
    (homQsoPtMap f M).1 i j = f (M.1 i j) := rfl

/-- The right action M·g = g⁻¹Mg, over every commutative ring. -/
instance homQsoAction : MulAction (SpecialLinearGroup (Fin 2) R)ᵐᵒᵖ (HomQsoPt R) where
  smul g M := ⟨(g.unop⁻¹).1 * M.1 * g.unop.1, by
    rw [trace_mul_comm, ← mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, one_mul, M.2.1], by rw [det_mul, det_mul, M.2.2]; simp⟩
  one_smul M := Subtype.ext (by
    show ((1 : SpecialLinearGroup (Fin 2) R)⁻¹).1 * M.1 * (1 : SpecialLinearGroup (Fin 2) R).1 = M.1
    rw [inv_one, SpecialLinearGroup.coe_one, one_mul, mul_one])
  mul_smul g h M := Subtype.ext (by
    show ((h.unop * g.unop)⁻¹).1 * M.1 * (h.unop * g.unop).1 =
      (g.unop⁻¹).1 * ((h.unop⁻¹).1 * M.1 * h.unop.1) * g.unop.1
    simp only [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul, mul_assoc])

theorem hom_qso_act (M : HomQsoPt R) (g : SpecialLinearGroup (Fin 2) R) :
    (M <• g).1 = (g⁻¹).1 * M.1 * g.1 := rfl

/-- The action is compatible with base change. -/
theorem hom_qso_map_act (f : R →+* S) (M : HomQsoPt R) (g : SpecialLinearGroup (Fin 2) R) :
    homQsoPtMap f (M <• g) = homQsoPtMap f M <• SpecialLinearGroup.map f g :=
  Subtype.ext (by
    rw [hom_qso_act, ← map_inv]
    show ((g⁻¹).1 * M.1 * g.1).map f = (g⁻¹).1.map f * M.1.map f * g.1.map f
    rw [Matrix.map_mul, Matrix.map_mul])

/-- The base point z₀ = diag(1, 0). -/
def homQsoBase (R : Type*) [CommRing R] : HomQsoPt R :=
  ⟨!![1, 0; 0, 0], by simp [trace_fin_two], by simp [det_fin_two]⟩

/-- The orbit map g ↦ z₀·g = g⁻¹z₀g. -/
def homQsoOrb (g : SpecialLinearGroup (Fin 2) R) : HomQsoPt R := homQsoBase R <• g

/-- **Orientation.** If g has rows (a, b) and (c, d), then z₀·g = (da, db; −ca, −cb). -/
theorem hom_qso_orb_val (g : SpecialLinearGroup (Fin 2) R) :
    (homQsoOrb g).1 = !![g.1 1 1 * g.1 0 0, g.1 1 1 * g.1 0 1;
      -(g.1 1 0 * g.1 0 0), -(g.1 1 0 * g.1 0 1)] := by
  show (g⁻¹).1 * (homQsoBase R).1 * g.1 = _
  rw [SpecialLinearGroup.SL2_inv_expl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [homQsoBase, mul_apply, Fin.sum_univ_two]

theorem hom_qso_orb_map (f : R →+* S) (g : SpecialLinearGroup (Fin 2) R) :
    homQsoOrb (SpecialLinearGroup.map f g) = homQsoPtMap f (homQsoOrb g) := by
  rw [homQsoOrb, homQsoOrb, hom_qso_map_act]
  congr 1
  refine hom_qso_pt_ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [homQsoBase, homQsoPtMap]

/-- π(gh) = π(g)·h. -/
theorem hom_qso_orb_mul (g h : SpecialLinearGroup (Fin 2) R) :
    homQsoOrb (g * h) = homQsoOrb g <• h := by
  rw [homQsoOrb, homQsoOrb, op_mul, MulAction.mul_smul]

theorem hom_qso_det (g : SpecialLinearGroup (Fin 2) R) :
    g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := (det_fin_two _).symm.trans g.2

/-- The split diagonal torus t ↦ diag(t, t⁻¹) over a commutative ring. -/
def homQsoTorus (R : Type*) [CommRing R] : Rˣ →* SpecialLinearGroup (Fin 2) R where
  toFun t := ⟨!![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)], by simp [det_fin_two_of]⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' s t := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, mul_comm])

theorem hom_qso_torus_mul (t : Rˣ) (g : SpecialLinearGroup (Fin 2) R) (j : Fin 2) :
    (homQsoTorus R t * g).1 0 j = t * g.1 0 j ∧
      (homQsoTorus R t * g).1 1 j = ((t⁻¹ : Rˣ) : R) * g.1 1 j := by
  constructor <;> simp [homQsoTorus, mul_apply, Fin.sum_univ_two]

theorem hom_qso_torus_map (f : R →+* S) (t : Rˣ) :
    SpecialLinearGroup.map f (homQsoTorus R t) = homQsoTorus S (Units.map f.toMonoidHom t) :=
  Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homQsoTorus])

theorem hom_qso_torus_injective : Function.Injective (homQsoTorus R) := fun s t h =>
  Units.ext (by simpa [homQsoTorus] using congrFun (congrFun (congrArg Subtype.val h) 0) 0)

/-- **The stabilizer of z₀ is T**, over every commutative ring. -/
theorem hom_qso_stabilizer (g : SpecialLinearGroup (Fin 2) R) :
    homQsoOrb g = homQsoBase R ↔ g ∈ (homQsoTorus R).range := by
  have hd := hom_qso_det g
  constructor
  · intro h
    have h1 := (hom_qso_orb_val g).symm.trans (congrArg Subtype.val h)
    have e0 : g.1 1 1 * g.1 0 0 = 1 := by simpa [homQsoBase] using congrFun (congrFun h1 0) 0
    have e1 : g.1 1 1 * g.1 0 1 = 0 := by simpa [homQsoBase] using congrFun (congrFun h1 0) 1
    have e2 : g.1 1 0 * g.1 0 0 = 0 := by simpa [homQsoBase] using congrFun (congrFun h1 1) 0
    have h2 : g.1 0 1 = 0 := by linear_combination g.1 0 0 * e1 - g.1 0 1 * e0
    have h3 : g.1 1 0 = 0 := by linear_combination g.1 1 1 * e2 - g.1 1 0 * e0
    refine ⟨⟨g.1 0 0, g.1 1 1, by rw [mul_comm, e0], e0⟩, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homQsoTorus, h2, h3]
  · rintro ⟨t, rfl⟩
    refine Subtype.ext ((hom_qso_orb_val _).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [homQsoTorus, homQsoBase]

/-- **The fibers of π are the T-orbits for g ↦ tg, and T acts freely.** -/
theorem hom_qso_fiber (g h : SpecialLinearGroup (Fin 2) R) :
    homQsoOrb g = homQsoOrb h ↔ ∃! t : Rˣ, homQsoTorus R t * h = g := by
  constructor
  · intro e
    have h1 : homQsoOrb (g * h⁻¹) = homQsoBase R := by
      rw [hom_qso_orb_mul, e, ← hom_qso_orb_mul, mul_inv_cancel, homQsoOrb, op_one, one_smul]
    obtain ⟨t, ht⟩ := (hom_qso_stabilizer _).mp h1
    refine ⟨t, by show homQsoTorus R t * h = g; rw [ht, inv_mul_cancel_right], fun s hs =>
      hom_qso_torus_injective ?_⟩
    rw [ht, ← hs, mul_inv_cancel_right]
  · rintro ⟨t, rfl, -⟩
    have h1 : homQsoOrb (homQsoTorus R t) = homQsoBase R := (hom_qso_stabilizer _).mpr ⟨t, rfl⟩
    rw [hom_qso_orb_mul, h1]
    rfl

/-- π(tg) = π(g). -/
theorem hom_qso_orb_torus (t : Rˣ) (g : SpecialLinearGroup (Fin 2) R) :
    homQsoOrb (homQsoTorus R t * g) = homQsoOrb g :=
  (hom_qso_fiber _ _).mpr ⟨t, rfl, fun _ hs => hom_qso_torus_injective (mul_right_cancel hs)⟩

/-- The products of homogeneous coordinates divided by the determinant: entry (c, d) is P_c Q_d/Δ,
where Δ = P₀Q₁ − P₁Q₀ and P, Q are the two points of M. -/
def homQsoN (M : HomQsoPt R) : Matrix (Fin 2) (Fin 2) R :=
  !![-M.1 1 0, M.1 0 0; -M.1 1 1, M.1 0 1]

theorem hom_qso_n_one (M : HomQsoPt R) : homQsoN M 0 1 - homQsoN M 1 0 = 1 := by
  simpa [homQsoN] using (hom_qso_pt_eqs M).1

/-- The matrix P_c Q_d/Δ has rank at most one. -/
theorem hom_qso_n_rank (M : HomQsoPt R) (a b c d : Fin 2) :
    homQsoN M a b * homQsoN M c d = homQsoN M a d * homQsoN M c b := by
  have h2 := (hom_qso_pt_eqs M).2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [homQsoN] <;>
    first | ring1 | linear_combination h2 | linear_combination -h2

/-- M in terms of P_c Q_d/Δ. -/
theorem hom_qso_n_entry (M : HomQsoPt R) (j : Fin 2) :
    M.1 0 j = homQsoN M j 1 ∧ M.1 1 j = -homQsoN M j 0 := by
  fin_cases j <;> simp [homQsoN]

theorem hom_qso_n_map (f : R →+* S) (M : HomQsoPt R) (c d : Fin 2) :
    homQsoN (homQsoPtMap f M) c d = f (homQsoN M c d) := by
  fin_cases c <;> fin_cases d <;> simp [homQsoN, homQsoPtMap]

/-- For M = z₀·g the entry (c, d) is g_{0c} g_{1d}. So P is the first row of g and Q the second. -/
theorem hom_qso_n_orb (g : SpecialLinearGroup (Fin 2) R) (c d : Fin 2) :
    homQsoN (homQsoOrb g) c d = g.1 0 c * g.1 1 d := by
  rw [homQsoN, hom_qso_orb_val]
  fin_cases c <;> fin_cases d <;> simp [mul_comm]

/-- A lift of M to SL₂ where P_c Q_d/Δ is the unit n: first row (P₀, P₁)Q_d/Δ, second row
(Q₀, Q₁)/Q_d. -/
def homQsoLift (M : HomQsoPt R) (i : Fin 2 × Fin 2) (n : Rˣ) (hn : (n : R) = homQsoN M i.1 i.2) :
    SpecialLinearGroup (Fin 2) R :=
  ⟨!![homQsoN M 0 i.2, homQsoN M 1 i.2; ↑n⁻¹ * homQsoN M i.1 0, ↑n⁻¹ * homQsoN M i.1 1], by
    have h3 : ((n⁻¹ : Rˣ) : R) * homQsoN M i.1 i.2 = 1 := hn ▸ n.inv_mul
    have h4 := hom_qso_n_rank M 0 i.2 i.1 1
    have h5 := hom_qso_n_rank M 1 i.2 i.1 0
    rw [det_fin_two_of]
    linear_combination ((n⁻¹ : Rˣ) : R) * h4 - ((n⁻¹ : Rˣ) : R) * h5 + hom_qso_n_one M +
      (homQsoN M 0 1 - homQsoN M 1 0) * h3⟩

/-- The lift is a section of π. -/
theorem hom_qso_lift_orb (M : HomQsoPt R) (i : Fin 2 × Fin 2) (n : Rˣ)
    (hn : (n : R) = homQsoN M i.1 i.2) : homQsoOrb (homQsoLift M i n hn) = M := by
  have h3 : ((n⁻¹ : Rˣ) : R) * homQsoN M i.1 i.2 = 1 := hn ▸ n.inv_mul
  have h0 (j : Fin 2) : (homQsoLift M i n hn).1 0 j = homQsoN M j i.2 := by
    fin_cases j <;> rfl
  have h1 (j : Fin 2) : (homQsoLift M i n hn).1 1 j = ↑n⁻¹ * homQsoN M i.1 j := by
    fin_cases j <;> rfl
  have e0 (j : Fin 2) : (homQsoOrb (homQsoLift M i n hn)).1 0 j =
      (homQsoLift M i n hn).1 1 1 * (homQsoLift M i n hn).1 0 j := by
    rw [hom_qso_orb_val]; fin_cases j <;> rfl
  have e1 (j : Fin 2) : (homQsoOrb (homQsoLift M i n hn)).1 1 j =
      -((homQsoLift M i n hn).1 1 0 * (homQsoLift M i n hn).1 0 j) := by
    rw [hom_qso_orb_val]; fin_cases j <;> rfl
  refine hom_qso_pt_ext fun a j => ?_
  fin_cases a
  · refine (e0 j).trans ?_
    rw [h1, h0]
    refine Eq.trans ?_ (hom_qso_n_entry M j).1.symm
    linear_combination homQsoN M j 1 * h3 + ((n⁻¹ : Rˣ) : R) * hom_qso_n_rank M j i.2 i.1 1
  · refine (e1 j).trans ?_
    rw [h1, h0]
    refine Eq.trans ?_ (hom_qso_n_entry M j).2.symm
    linear_combination -homQsoN M j 0 * h3 - ((n⁻¹ : Rˣ) : R) * hom_qso_n_rank M j i.2 i.1 0

end Points

/-! ### The universal matrices -/

section Rings

variable (k : Type u) [CommRing k]

/-- The matrix of four independent variables. -/
def homQsoGen : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) k) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- A = k[x, y, z, w]/(x + w − 1, xw − yz). -/
abbrev HomQsoA := MvPolynomial (Fin 2 × Fin 2) k ⧸
  (Ideal.span {(homQsoGen k).trace - 1, (homQsoGen k).det} : Ideal (MvPolynomial (Fin 2 × Fin 2) k))

/-- B = k[a, b, c, d]/(ad − bc − 1), the coordinate ring of SL₂. -/
abbrev HomQsoB := MvPolynomial (Fin 2 × Fin 2) k ⧸
  (Ideal.span {(homQsoGen k).det - 1} : Ideal (MvPolynomial (Fin 2 × Fin 2) k))

/-- The universal matrix of trace one and determinant zero. -/
def homQsoM : HomQsoPt (HomQsoA k) :=
  ⟨(homQsoGen k).map (Ideal.Quotient.mk _), by
    have h1 : Ideal.Quotient.mk (Ideal.span {(homQsoGen k).trace - 1, (homQsoGen k).det})
        ((homQsoGen k).trace - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    rw [map_sub, map_one, sub_eq_zero] at h1
    exact (hom_qso_map_trace _ _).trans h1, by
    refine (RingHom.map_det (Ideal.Quotient.mk _) (homQsoGen k)).symm.trans ?_
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩

/-- The universal matrix of determinant one. -/
def homQsoG : SpecialLinearGroup (Fin 2) (HomQsoB k) :=
  ⟨(homQsoGen k).map (Ideal.Quotient.mk _), by
    refine (RingHom.map_det (Ideal.Quotient.mk _) (homQsoGen k)).symm.trans ?_
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl⟩

variable {k} {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluation at four elements of R, over φ : k → R. -/
def homQsoEval (φ : k →+* R) (N : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2 × Fin 2) k →+* R := MvPolynomial.eval₂Hom φ fun p => N p.1 p.2

theorem hom_qso_eval_gen (φ : k →+* R) (N : Matrix (Fin 2) (Fin 2) R) :
    (homQsoGen k).map (homQsoEval φ N) = N := by
  ext i j
  simp [homQsoGen, homQsoEval]

theorem hom_qso_eval_det (φ : k →+* R) (N : Matrix (Fin 2) (Fin 2) R) :
    homQsoEval φ N (homQsoGen k).det = N.det :=
  (RingHom.map_det _ _).trans (congrArg det (hom_qso_eval_gen φ N))

theorem hom_qso_eval_trace (φ : k →+* R) (N : Matrix (Fin 2) (Fin 2) R) :
    homQsoEval φ N (homQsoGen k).trace = N.trace := by
  simp [trace_fin_two, homQsoGen, homQsoEval]

/-- The ring map A → R of a matrix M over R. -/
def homQsoOfPt (φ : k →+* R) (M : HomQsoPt R) : HomQsoA k →+* R :=
  Ideal.Quotient.lift _ (homQsoEval φ M.1) fun x hx => by
    refine (Ideal.span_le (I := RingHom.ker (homQsoEval φ M.1))).mpr ?_ hx
    rintro _ (rfl | rfl)
    · exact RingHom.mem_ker.mpr (by rw [map_sub, hom_qso_eval_trace, M.2.1, map_one, sub_self])
    · exact RingHom.mem_ker.mpr (by rw [hom_qso_eval_det, M.2.2])

/-- The ring map B → R of an element of SL₂(R). -/
def homQsoOfSL (φ : k →+* R) (g : SpecialLinearGroup (Fin 2) R) : HomQsoB k →+* R :=
  Ideal.Quotient.lift _ (homQsoEval φ g.1) fun x hx => by
    refine (Ideal.span_le (I := RingHom.ker (homQsoEval φ g.1))).mpr ?_ hx
    rintro _ rfl
    exact RingHom.mem_ker.mpr (by rw [map_sub, hom_qso_eval_det, g.2, map_one, sub_self])

theorem hom_qso_of_pt_base (φ : k →+* R) (M : HomQsoPt R) :
    (homQsoOfPt φ M).comp (algebraMap k (HomQsoA k)) = φ :=
  RingHom.ext fun _ => MvPolynomial.eval₂Hom_C _ _ _

theorem hom_qso_of_sl_base (φ : k →+* R) (g : SpecialLinearGroup (Fin 2) R) :
    (homQsoOfSL φ g).comp (algebraMap k (HomQsoB k)) = φ :=
  RingHom.ext fun _ => MvPolynomial.eval₂Hom_C _ _ _

theorem hom_qso_of_pt_map (φ : k →+* R) (M : HomQsoPt R) :
    homQsoPtMap (homQsoOfPt φ M) (homQsoM k) = M :=
  hom_qso_pt_ext fun _ _ => MvPolynomial.eval₂Hom_X' _ _ _

theorem hom_qso_of_sl_map (φ : k →+* R) (g : SpecialLinearGroup (Fin 2) R) :
    SpecialLinearGroup.map (homQsoOfSL φ g) (homQsoG k) = g :=
  Subtype.ext (Matrix.ext fun _ _ => MvPolynomial.eval₂Hom_X' _ _ _)

/-- A ring map from A is determined by the constants and the matrix. -/
theorem hom_qso_a_ext {f g : HomQsoA k →+* R}
    (h : f.comp (algebraMap k (HomQsoA k)) = g.comp (algebraMap k (HomQsoA k)))
    (hM : homQsoPtMap f (homQsoM k) = homQsoPtMap g (homQsoM k)) : f = g := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun h a) ?_)
  rintro ⟨i, j⟩
  exact congrFun (congrFun (congrArg Subtype.val hM) i) j

theorem hom_qso_b_ext {f g : HomQsoB k →+* R}
    (h : f.comp (algebraMap k (HomQsoB k)) = g.comp (algebraMap k (HomQsoB k)))
    (hM : SpecialLinearGroup.map f (homQsoG k) = SpecialLinearGroup.map g (homQsoG k)) : f = g := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun h a) ?_)
  rintro ⟨i, j⟩
  exact congrFun (congrFun (congrArg Subtype.val hM) i) j

theorem hom_qso_pt_map_map (f : R →+* S) {P : Type*} [CommRing P] (g : S →+* P) (M : HomQsoPt R) :
    homQsoPtMap (g.comp f) M = homQsoPtMap g (homQsoPtMap f M) := rfl

theorem hom_qso_sl_map_map (f : R →+* S) {P : Type*} [CommRing P] (g : S →+* P)
    (M : SpecialLinearGroup (Fin 2) R) : SpecialLinearGroup.map (g.comp f) M =
      SpecialLinearGroup.map g (SpecialLinearGroup.map f M) := rfl

/-- Naturality of A → R in R. -/
theorem hom_qso_of_pt_comp (f : R →+* S) (φ : k →+* R) (M : HomQsoPt R) :
    f.comp (homQsoOfPt φ M) = homQsoOfPt (f.comp φ) (homQsoPtMap f M) :=
  hom_qso_a_ext (by rw [RingHom.comp_assoc, hom_qso_of_pt_base, hom_qso_of_pt_base])
    (by rw [hom_qso_pt_map_map, hom_qso_of_pt_map, hom_qso_of_pt_map])

theorem hom_qso_of_sl_comp (f : R →+* S) (φ : k →+* R) (g : SpecialLinearGroup (Fin 2) R) :
    f.comp (homQsoOfSL φ g) = homQsoOfSL (f.comp φ) (SpecialLinearGroup.map f g) :=
  hom_qso_b_ext (by rw [RingHom.comp_assoc, hom_qso_of_sl_base, hom_qso_of_sl_base])
    (by rw [hom_qso_sl_map_map, hom_qso_of_sl_map, hom_qso_of_sl_map])

theorem hom_qso_of_pt_eta (f : HomQsoA k →+* R) :
    homQsoOfPt (f.comp (algebraMap k _)) (homQsoPtMap f (homQsoM k)) = f :=
  hom_qso_a_ext (hom_qso_of_pt_base _ _) (hom_qso_of_pt_map _ _)

theorem hom_qso_of_sl_eta (f : HomQsoB k →+* R) :
    homQsoOfSL (f.comp (algebraMap k _)) (SpecialLinearGroup.map f (homQsoG k)) = f :=
  hom_qso_b_ext (hom_qso_of_sl_base _ _) (hom_qso_of_sl_map _ _)

variable (k)

/-- The ring map of π : SL₂ → Spec A, given by the matrix z₀·g for the universal g. -/
def homQsoPiRing : HomQsoA k →+* HomQsoB k :=
  homQsoOfPt (algebraMap k (HomQsoB k)) (homQsoOrb (homQsoG k))

/-- The coordinate ring of T × SL₂, as B[t, t⁻¹]. -/
abbrev HomQsoC := LaurentPolynomial (HomQsoB k)

/-- The unit t. -/
def homQsoT (R : Type*) [CommRing R] : (LaurentPolynomial R)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero], by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

/-- The ring map of the left action (t, g) ↦ diag(t, t⁻¹)g. -/
def homQsoActRing : HomQsoB k →+* HomQsoC k :=
  homQsoOfSL (LaurentPolynomial.C.comp (algebraMap k (HomQsoB k)))
    (homQsoTorus _ (homQsoT (HomQsoB k)) *
      SpecialLinearGroup.map LaurentPolynomial.C (homQsoG k))

/-- The inclusion k[t, t⁻¹] → B[t, t⁻¹], the ring map of the projection to T. -/
def homQsoProjRing : LaurentPolynomial k →+* HomQsoC k :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (algebraMap k (HomQsoB k))) (homQsoT _)

variable {k}

theorem hom_qso_laurent_ext {f g : LaurentPolynomial R →+* S}
    (h : f.comp LaurentPolynomial.C = g.comp LaurentPolynomial.C)
    (ht : Units.map f.toMonoidHom (homQsoT R) = Units.map g.toMonoidHom (homQsoT R)) : f = g := by
  have h1 : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1) := congrArg Units.val ht
  refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
    (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · simpa using RingHom.congr_fun h a
  · simpa using h1

theorem hom_qso_laurent_eval (f : R →+* S) (t : Sˣ) :
    (LaurentPolynomial.eval₂ f t).comp LaurentPolynomial.C = f ∧
      Units.map (LaurentPolynomial.eval₂ f t).toMonoidHom (homQsoT R) = t :=
  ⟨RingHom.ext fun a => LaurentPolynomial.eval₂_C _ _ _, Units.ext (by
    show LaurentPolynomial.eval₂ f t (LaurentPolynomial.T 1) = t
    rw [LaurentPolynomial.eval₂_T, zpow_one])⟩

/-- π∘action = π∘projection on rings. -/
theorem hom_qso_act_pi :
    (homQsoActRing k).comp (homQsoPiRing k) = LaurentPolynomial.C.comp (homQsoPiRing k) := by
  have h1 : homQsoPtMap (homQsoActRing k) (homQsoOrb (homQsoG k)) =
      homQsoPtMap LaurentPolynomial.C (homQsoOrb (homQsoG k)) := by
    rw [← hom_qso_orb_map, ← hom_qso_orb_map, homQsoActRing, hom_qso_of_sl_map, hom_qso_orb_torus]
  rw [homQsoPiRing, hom_qso_of_pt_comp, hom_qso_of_pt_comp, h1, homQsoActRing, hom_qso_of_sl_base]

end Rings

/-! ### The torus torsor over Spec A -/

section Torsor

/-- A square of affine schemes is a pullback if its ring square has the universal property of a
pushout. -/
theorem hom_qso_spec_square {A B C P : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing P]
    (f : A →+* B) (g : A →+* C) (a : B →+* P) (b : C →+* P) (w : a.comp f = b.comp g)
    (h : ∀ (R : Type u) [CommRing R] (x : B →+* R) (y : C →+* R), x.comp f = y.comp g →
      ∃! l : P →+* R, l.comp a = x ∧ l.comp b = y) :
    IsPullback (Spec.map (CommRingCat.ofHom a)) (Spec.map (CommRingCat.ofHom b))
      (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom g)) := by
  apply isPullback_Spec_map_isPushout
  refine { w := CommRingCat.hom_ext w, isColimit' := ?_ }
  refine ⟨PushoutCocone.isColimitAux' _ fun s => ?_⟩
  apply Classical.choice
  obtain ⟨l, hl, huniq⟩ := h s.pt s.inl.hom s.inr.hom (congrArg CommRingCat.Hom.hom s.condition)
  refine ⟨⟨CommRingCat.ofHom l, CommRingCat.hom_ext hl.1, CommRingCat.hom_ext hl.2,
    fun {m} hm hn => CommRingCat.hom_ext (huniq m.hom ?_)⟩⟩
  exact ⟨congrArg CommRingCat.Hom.hom hm, congrArg CommRingCat.Hom.hom hn⟩

/-- **Descent along a map with local sections.** Let a, b : P ⇉ X be the kernel pair of π : X → Y,
and let π have a section over each member of an open cover of Y. Then every h with h∘a = h∘b factors
uniquely through π. So π is the coequalizer of a and b in schemes. -/
theorem hom_qso_descend {X Y P : Scheme.{u}} {p : X ⟶ Y} {a b : P ⟶ X} (hp : IsPullback a b p p)
    (C : Scheme.OpenCover.{u} Y) (s : ∀ i, C.obj i ⟶ X) (hs : ∀ i, s i ≫ p = C.map i)
    {Z : Scheme.{u}} (h : X ⟶ Z) (e : a ≫ h = b ≫ h) : ∃! q : Y ⟶ Z, p ≫ q = h := by
  have key {W : Scheme.{u}} (x y : W ⟶ X) (hxy : x ≫ p = y ≫ p) : x ≫ h = y ≫ h := by
    rw [← hp.lift_fst x y hxy, Category.assoc, e, ← Category.assoc, hp.lift_snd]
  have hc (i j : C.J) : pullback.fst (C.map i) (C.map j) ≫ s i ≫ h =
      pullback.snd (C.map i) (C.map j) ≫ s j ≫ h := by
    rw [← Category.assoc, ← Category.assoc]
    exact key _ _ (by rw [Category.assoc, Category.assoc, hs, hs, pullback.condition])
  let q : Y ⟶ Z := C.glueMorphisms (fun i => s i ≫ h) hc
  have hq (i) : C.map i ≫ q = s i ≫ h := C.ι_glueMorphisms _ _ i
  refine ⟨q, (C.pullbackCover p).hom_ext _ _ fun i => ?_, fun r hr => ?_⟩
  · show pullback.fst p (C.map i) ≫ p ≫ q = pullback.fst p (C.map i) ≫ h
    rw [← Category.assoc, pullback.condition, Category.assoc, hq, ← Category.assoc]
    exact key _ _ (by rw [Category.assoc, hs, pullback.condition])
  · refine C.hom_ext _ _ fun i => ?_
    rw [hq, ← hr, ← Category.assoc, hs]

variable (k : Type u) [CommRing k]

/-- The structure map Spec R → Spec k. -/
abbrev homQsoStr (R : Type u) [CommRing R] [Algebra k R] : Spec (.of R) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k R))

/-- The scheme Spec A of matrices of trace one and determinant zero. -/
abbrev homQsoV : Scheme.{u} := Spec (.of (HomQsoA k))

/-- The scheme SL₂ over k. -/
abbrev homQsoSL : Scheme.{u} := Spec (.of (HomQsoB k))

/-- The torus T = Spec k[t, t⁻¹]. -/
abbrev homQsoTor : Scheme.{u} := Spec (.of (LaurentPolynomial k))

/-- The product T × SL₂ over k. -/
abbrev homQsoProd : Scheme.{u} :=
  pullback (homQsoStr k (LaurentPolynomial k)) (homQsoStr k (HomQsoB k))

/-- π : SL₂ → Spec A, g ↦ g⁻¹z₀g. -/
def homQsoPi : homQsoSL k ⟶ homQsoV k := Spec.map (CommRingCat.ofHom (homQsoPiRing k))

/-- π is a map over k. -/
theorem hom_qso_pi_over : homQsoPi k ≫ homQsoStr k (HomQsoA k) = homQsoStr k (HomQsoB k) := by
  rw [homQsoPi, homQsoStr, ← Spec.map_comp, ← CommRingCat.ofHom_comp, homQsoPiRing,
    hom_qso_of_pt_base]

/-- Spec B[t, t⁻¹] is the product T × SL₂. -/
theorem hom_qso_prod_square :
    IsPullback (Spec.map (CommRingCat.ofHom (homQsoProjRing k)))
      (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : HomQsoB k →+* HomQsoC k)))
      (homQsoStr k (LaurentPolynomial k)) (homQsoStr k (HomQsoB k)) := by
  have hC (x : k) : algebraMap k (LaurentPolynomial k) x = LaurentPolynomial.C x := rfl
  have h0 := hom_qso_laurent_eval ((LaurentPolynomial.C : HomQsoB k →+* HomQsoC k).comp
    (algebraMap k (HomQsoB k))) (homQsoT (HomQsoB k))
  refine hom_qso_spec_square _ _ _ _ h0.1 fun R _ x y h => ?_
  have h1 := hom_qso_laurent_eval y (Units.map x.toMonoidHom (homQsoT k))
  refine ⟨_, ⟨hom_qso_laurent_ext ?_ ?_, h1.1⟩, fun l hl => hom_qso_laurent_ext ?_ ?_⟩
  · rw [RingHom.comp_assoc]
    show RingHom.comp _ ((homQsoProjRing k).comp LaurentPolynomial.C) = _
    rw [homQsoProjRing, h0.1, ← RingHom.comp_assoc, h1.1]
    exact h.symm
  · refine Eq.trans ?_ h1.2
    exact congrArg (Units.map (LaurentPolynomial.eval₂ y
      (Units.map x.toMonoidHom (homQsoT k))).toMonoidHom) h0.2
  · rw [hl.2, h1.1]
  · rw [h1.2, ← hl.1]
    exact (congrArg (Units.map l.toMonoidHom) h0.2).symm

/-- **T × SL₂ is the kernel pair of π**, in the coordinate ring B[t, t⁻¹]. -/
theorem hom_qso_kernel_square :
    IsPullback (Spec.map (CommRingCat.ofHom (homQsoActRing k)))
      (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : HomQsoB k →+* HomQsoC k)))
      (homQsoPi k) (homQsoPi k) := by
  refine hom_qso_spec_square _ _ _ _ hom_qso_act_pi fun R _ x y h => ?_
  have hb (z : HomQsoB k →+* R) : z.comp (algebraMap k (HomQsoB k)) =
      (z.comp (homQsoPiRing k)).comp (algebraMap k (HomQsoA k)) := by
    rw [RingHom.comp_assoc, homQsoPiRing, hom_qso_of_pt_base]
  have hbase : x.comp (algebraMap k (HomQsoB k)) = y.comp (algebraMap k (HomQsoB k)) := by
    rw [hb, hb, h]
  have hm (z : HomQsoB k →+* R) : homQsoPtMap (z.comp (homQsoPiRing k)) (homQsoM k) =
      homQsoOrb (SpecialLinearGroup.map z (homQsoG k)) := by
    rw [hom_qso_pt_map_map, homQsoPiRing, hom_qso_of_pt_map, hom_qso_orb_map]
  obtain ⟨t, ht, hu⟩ := (hom_qso_fiber (SpecialLinearGroup.map x (homQsoG k))
    (SpecialLinearGroup.map y (homQsoG k))).mp (by rw [← hm, ← hm, h])
  have hact (l : HomQsoC k →+* R) (hl : l.comp LaurentPolynomial.C = y) :
      SpecialLinearGroup.map (l.comp (homQsoActRing k)) (homQsoG k) =
        homQsoTorus R (Units.map l.toMonoidHom (homQsoT _)) *
          SpecialLinearGroup.map y (homQsoG k) := by
    rw [hom_qso_sl_map_map, homQsoActRing, hom_qso_of_sl_map, map_mul, hom_qso_torus_map,
      ← hom_qso_sl_map_map, hl]
  have h1 := hom_qso_laurent_eval y t
  refine ⟨_, ⟨hom_qso_b_ext ?_ ?_, h1.1⟩, fun l hl => hom_qso_laurent_ext ?_ ?_⟩
  · rw [homQsoActRing, RingHom.comp_assoc, hom_qso_of_sl_base, ← RingHom.comp_assoc, h1.1, hbase]
  · rw [hact _ h1.1, h1.2, ht]
  · rw [hl.2, h1.1]
  · rw [h1.2]
    exact hu _ ((hact l hl.2).symm.trans (by rw [hl.1]))

/-- The left action T × SL₂ → SL₂, (t, g) ↦ diag(t, t⁻¹)g. -/
def homQsoAct : homQsoProd k ⟶ homQsoSL k :=
  (hom_qso_prod_square k).isoPullback.inv ≫ Spec.map (CommRingCat.ofHom (homQsoActRing k))

/-- **π is invariant under T, and (t, g) ↦ (tg, g) is an isomorphism T × SL₂ ≅ SL₂ ×_{Spec A} SL₂.**
-/
theorem hom_qso_torsor :
    IsPullback (homQsoAct k) (pullback.snd _ _) (homQsoPi k) (homQsoPi k) :=
  (hom_qso_kernel_square k).of_iso (hom_qso_prod_square k).isoPullback (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by rw [homQsoAct, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id])
    (by rw [IsPullback.isoPullback_hom_snd, Iso.refl_hom, Category.comp_id])
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])

variable {k}

/-- The R-point of SL₂ given by a matrix. -/
abbrev homQsoSLPt {R : Type u} [CommRing R] (φ : k →+* R) (g : SpecialLinearGroup (Fin 2) R) :
    Spec (.of R) ⟶ homQsoSL k := Spec.map (CommRingCat.ofHom (homQsoOfSL φ g))

/-- The R-point of T given by a unit. -/
abbrev homQsoTorPt {R : Type u} [CommRing R] (φ : k →+* R) (t : Rˣ) :
    Spec (.of R) ⟶ homQsoTor k := Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ φ t))

/-- The R-point of Spec A given by a matrix. -/
abbrev homQsoVPt {R : Type u} [CommRing R] (φ : k →+* R) (M : HomQsoPt R) :
    Spec (.of R) ⟶ homQsoV k := Spec.map (CommRingCat.ofHom (homQsoOfPt φ M))

/-- π on R-points is g ↦ z₀·g. -/
theorem hom_qso_pi_point {R : Type u} [CommRing R] (φ : k →+* R)
    (g : SpecialLinearGroup (Fin 2) R) :
    homQsoSLPt φ g ≫ homQsoPi k = homQsoVPt φ (homQsoOrb g) := by
  rw [homQsoPi, ← Spec.map_comp, ← CommRingCat.ofHom_comp, homQsoPiRing, hom_qso_of_pt_comp,
    hom_qso_of_sl_base, ← hom_qso_orb_map, hom_qso_of_sl_map]

theorem hom_qso_point_over {R : Type u} [CommRing R] (φ : k →+* R) (t : Rˣ)
    (g : SpecialLinearGroup (Fin 2) R) :
    homQsoTorPt φ t ≫ homQsoStr k (LaurentPolynomial k) =
      homQsoSLPt φ g ≫ homQsoStr k (HomQsoB k) := by
  rw [homQsoStr, homQsoStr, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, hom_qso_of_sl_base]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (hom_qso_laurent_eval φ t).1

/-- The action on R-points is (t, g) ↦ diag(t, t⁻¹)g. -/
theorem hom_qso_act_point {R : Type u} [CommRing R] (φ : k →+* R) (t : Rˣ)
    (g : SpecialLinearGroup (Fin 2) R) :
    pullback.lift (homQsoTorPt φ t) (homQsoSLPt φ g) (hom_qso_point_over φ t g) ≫ homQsoAct k =
      homQsoSLPt φ (homQsoTorus R t * g) := by
  have h1 := hom_qso_laurent_eval (homQsoOfSL φ g) t
  have h0 := hom_qso_laurent_eval ((LaurentPolynomial.C : HomQsoB k →+* HomQsoC k).comp
    (algebraMap k (HomQsoB k))) (homQsoT (HomQsoB k))
  have h2 : pullback.lift (homQsoTorPt φ t) (homQsoSLPt φ g) (hom_qso_point_over φ t g) =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (homQsoOfSL φ g) t)) ≫
        (hom_qso_prod_square k).isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (hom_qso_laurent_ext ?_ ?_)
      · rw [(hom_qso_laurent_eval φ t).1, RingHom.comp_assoc, homQsoProjRing, h0.1,
          ← RingHom.comp_assoc, h1.1, hom_qso_of_sl_base]
      · rw [(hom_qso_laurent_eval φ t).2]
        refine h1.2.symm.trans ?_
        exact (congrArg (Units.map (LaurentPolynomial.eval₂ (homQsoOfSL φ g) t).toMonoidHom)
          h0.2).symm
    · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, h1.1]
  rw [h2, homQsoAct, Category.assoc, Iso.hom_inv_id_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, homQsoActRing, hom_qso_of_sl_comp, ← RingHom.comp_assoc, h1.1,
    hom_qso_of_sl_base, map_mul, hom_qso_torus_map, h1.2, ← hom_qso_sl_map_map, h1.1,
    hom_qso_of_sl_map]

variable (k)

/-- **The stabilizer of z₀ is T, scheme-theoretically**: T is the fiber of π over the k-point z₀. -/
theorem hom_qso_stabilizer_scheme :
    IsPullback (homQsoSLPt (algebraMap k (LaurentPolynomial k))
        (homQsoTorus _ (homQsoT k))) (homQsoStr k (LaurentPolynomial k))
      (homQsoPi k) (homQsoVPt (RingHom.id k) (homQsoBase k)) := by
  have hb (S : Type u) [CommRing S] (f : k →+* S) :
      homQsoPtMap f (homQsoBase k) = homQsoBase S := by
    refine hom_qso_pt_ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [homQsoBase, homQsoPtMap]
  refine hom_qso_spec_square _ _ _ _ ?_ fun R _ x y h => ?_
  · rw [homQsoPiRing, hom_qso_of_pt_comp, hom_qso_of_sl_base, ← hom_qso_orb_map, hom_qso_of_sl_map,
      hom_qso_of_pt_comp, RingHom.comp_id, hb]
    congr 1
    exact (hom_qso_stabilizer _).mpr ⟨_, rfl⟩
  rw [hom_qso_of_pt_comp, homQsoPiRing, hom_qso_of_pt_comp, RingHom.comp_id, hb,
    ← hom_qso_orb_map] at h
  have hc : x.comp (algebraMap k (HomQsoB k)) = y := by
    have h1 := congrArg (fun f => f.comp (algebraMap k (HomQsoA k))) h
    dsimp only at h1
    rwa [hom_qso_of_pt_base, hom_qso_of_pt_base] at h1
  have hM : homQsoOrb (SpecialLinearGroup.map x (homQsoG k)) = homQsoBase R := by
    have h1 := congrArg (fun f => homQsoPtMap f (homQsoM k)) h
    dsimp only at h1
    rwa [hom_qso_of_pt_map, hom_qso_of_pt_map] at h1
  obtain ⟨t, ht⟩ := (hom_qso_stabilizer _).mp hM
  have h1 := hom_qso_laurent_eval y t
  refine ⟨_, ⟨hom_qso_b_ext ?_ ?_, h1.1⟩, fun l hl => hom_qso_laurent_ext ?_ ?_⟩
  · rw [RingHom.comp_assoc, hom_qso_of_sl_base, hc]
    exact h1.1
  · rw [hom_qso_sl_map_map, hom_qso_of_sl_map, hom_qso_torus_map, h1.2, ht]
  · rw [h1.1]
    exact hl.2
  · rw [h1.2]
    apply hom_qso_torus_injective
    rw [ht, ← hom_qso_torus_map, ← hl.1, hom_qso_sl_map_map, hom_qso_of_sl_map]

/-! ### Local sections, local triviality and the quotient -/

/-- The function P_c Q_d/Δ on Spec A. -/
def homQsoFun (i : Fin 2 × Fin 2) : HomQsoA k := homQsoN (homQsoM k) i.1 i.2

theorem hom_qso_fun_span :
    Ideal.span (Set.range fun i : ULift.{u} (Fin 2 × Fin 2) => homQsoFun k i.down) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← hom_qso_n_one (homQsoM k)]
  exact Ideal.sub_mem _ (Ideal.subset_span ⟨⟨(0, 1)⟩, rfl⟩) (Ideal.subset_span ⟨⟨(1, 0)⟩, rfl⟩)

/-- The coordinate ring of the open set where P_c Q_d/Δ is invertible. -/
abbrev HomQsoAi (i : Fin 2 × Fin 2) := Localization.Away (homQsoFun k i)

/-- The cover of Spec A by the four opens P_c Q_d ≠ 0. -/
def homQsoCover : Scheme.OpenCover.{u} (homQsoV k) :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of (HomQsoA k))
    (fun i : ULift.{u} (Fin 2 × Fin 2) => homQsoFun k i.down) (hom_qso_fun_span k)).openCover

/-- The inclusion of the open set P_c Q_d ≠ 0. -/
def homQsoInc (i : Fin 2 × Fin 2) : Spec (.of (HomQsoAi k i)) ⟶ homQsoV k :=
  Spec.map (CommRingCat.ofHom (algebraMap (HomQsoA k) (HomQsoAi k i)))

instance homQsoIncOpen (i : Fin 2 × Fin 2) : IsOpenImmersion (homQsoInc k i) :=
  IsOpenImmersion.of_isLocalization (homQsoFun k i)

theorem hom_qso_cover_map (i : ULift.{u} (Fin 2 × Fin 2)) :
    (homQsoCover k).map i = homQsoInc k i.down := rfl

/-- The unit P_c Q_d/Δ on its open set. -/
def homQsoUnit (i : Fin 2 × Fin 2) : (HomQsoAi k i)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := HomQsoAi k i) (homQsoFun k i)).unit

/-- The universal matrix restricted to the open set. -/
abbrev homQsoMi (i : Fin 2 × Fin 2) : HomQsoPt (HomQsoAi k i) :=
  homQsoPtMap (algebraMap (HomQsoA k) (HomQsoAi k i)) (homQsoM k)

theorem hom_qso_unit_val (i : Fin 2 × Fin 2) :
    (homQsoUnit k i : HomQsoAi k i) = homQsoN (homQsoMi k i) i.1 i.2 := by
  rw [hom_qso_n_map]
  exact IsUnit.unit_spec _

/-- The section of π over the open set P_c Q_d ≠ 0. -/
def homQsoSec (i : Fin 2 × Fin 2) : Spec (.of (HomQsoAi k i)) ⟶ homQsoSL k :=
  homQsoSLPt (algebraMap k (HomQsoAi k i))
    (homQsoLift (homQsoMi k i) i (homQsoUnit k i) (hom_qso_unit_val k i))

theorem hom_qso_inc_point (i : Fin 2 × Fin 2) :
    homQsoInc k i = homQsoVPt (algebraMap k (HomQsoAi k i)) (homQsoMi k i) := by
  refine congrArg (fun f => Spec.map (CommRingCat.ofHom f)) ?_
  exact (hom_qso_of_pt_eta (algebraMap (HomQsoA k) (HomQsoAi k i))).symm

theorem hom_qso_sec_pi (i : Fin 2 × Fin 2) : homQsoSec k i ≫ homQsoPi k = homQsoInc k i := by
  rw [homQsoSec, hom_qso_pi_point, hom_qso_lift_orb, hom_qso_inc_point]

/-- **The quotient.** Every morphism from SL₂ to a scheme that is invariant under T factors uniquely
through π. -/
theorem hom_qso_quotient {Z : Scheme.{u}} (h : homQsoSL k ⟶ Z)
    (e : homQsoAct k ≫ h = pullback.snd _ _ ≫ h) : ∃! q : homQsoV k ⟶ Z, homQsoPi k ≫ q = h :=
  hom_qso_descend (hom_qso_torsor k) (homQsoCover k) (fun i => homQsoSec k i.down)
    (fun i => hom_qso_sec_pi k i.down) h e

theorem hom_qso_inc_over (i : Fin 2 × Fin 2) :
    homQsoSec k i ≫ homQsoStr k (HomQsoB k) = homQsoStr k (HomQsoAi k i) := by
  rw [homQsoSec, homQsoStr, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hom_qso_of_sl_base]

/-- The map T × V_i → SL₂, (t, M) ↦ diag(t, t⁻¹)s_i(M). -/
def homQsoTriv (i : Fin 2 × Fin 2) :
    pullback (homQsoStr k (LaurentPolynomial k)) (homQsoStr k (HomQsoAi k i)) ⟶ homQsoSL k :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ homQsoSec k i)
    (by rw [Category.assoc, hom_qso_inc_over, pullback.condition]) ≫ homQsoAct k

/-- **Local triviality.** Over the open set V_i = {P_c Q_d ≠ 0} the map π is the projection
T × V_i → V_i. -/
theorem hom_qso_triv (i : Fin 2 × Fin 2) :
    IsPullback (homQsoTriv k i) (pullback.snd _ _) (homQsoPi k) (homQsoInc k i) := by
  rw [← hom_qso_sec_pi]
  refine IsPullback.paste_horiz ?_ (hom_qso_torsor k)
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_fst, hom_qso_inc_over]
  exact IsPullback.of_hasPullback _ _

/-- The same statement as a colimit: π is the coequalizer of the action and the projection in the
category of schemes. -/
def homQsoCoequalizer : IsColimit (Cofork.ofπ (homQsoPi k) (hom_qso_torsor k).w) :=
  Cofork.IsColimit.mk' _ fun s =>
    ⟨(hom_qso_quotient k s.π s.condition).choose,
      (hom_qso_quotient k s.π s.condition).choose_spec.1,
      fun {m} hm => (hom_qso_quotient k s.π s.condition).choose_spec.2 m hm⟩

end Torsor

/-! ### Chart coordinates of a matrix -/

section Coordinates

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The determinant P₀Q₁ − P₁Q₀ in the coordinates u, v of the chart i, with P_c = Q_d = 1. This is
the formula of `hom_qsc_equation`. -/
def homQsoDelta (i : Fin 2 × Fin 2) (u v : R) : R :=
  (if i.1 = 0 then 1 else u) * (if i.2 = 0 then v else 1) -
    (if i.1 = 0 then u else 1) * (if i.2 = 0 then 1 else v)

theorem hom_qso_delta_eq (i : Fin 2 × Fin 2) (u v : R) : homQsoDelta i u v =
    (if 0 = i.1 then 1 else u) * (if 1 = i.2 then 1 else v) -
      (if 1 = i.1 then 1 else u) * (if 0 = i.2 then 1 else v) := by
  obtain ⟨c, d⟩ := i
  fin_cases c <;> fin_cases d <;> simp [homQsoDelta]

/-- The products P_a Q_b/Δ for the point (u, v) of the chart i. -/
def homQsoUVEntry (i : Fin 2 × Fin 2) (u v e : R) (a b : Fin 2) : R :=
  e * (if a = i.1 then 1 else u) * (if b = i.2 then 1 else v)

/-- The matrix of the point (u, v) of the chart i, where e is the inverse of the determinant. -/
def homQsoOfUV (i : Fin 2 × Fin 2) (u v e : R) (h : e * homQsoDelta i u v = 1) : HomQsoPt R :=
  ⟨!![homQsoUVEntry i u v e 0 1, homQsoUVEntry i u v e 1 1;
      -homQsoUVEntry i u v e 0 0, -homQsoUVEntry i u v e 1 0], by
    obtain ⟨c, d⟩ := i
    rw [trace_fin_two_of]
    refine Eq.trans ?_ h
    fin_cases c <;> fin_cases d <;> simp [homQsoUVEntry, homQsoDelta] <;> ring, by
    rw [det_fin_two_of]
    unfold homQsoUVEntry
    ring⟩

theorem hom_qso_uv_n (i : Fin 2 × Fin 2) (u v e : R) (h : e * homQsoDelta i u v = 1)
    (a b : Fin 2) : homQsoN (homQsoOfUV i u v e h) a b = homQsoUVEntry i u v e a b := by
  fin_cases a <;> fin_cases b <;> simp [homQsoN, homQsoOfUV]

theorem hom_qso_n_ext {M N : HomQsoPt R} (h : ∀ a b, homQsoN M a b = homQsoN N a b) : M = N := by
  refine hom_qso_pt_ext fun i j => ?_
  fin_cases i
  · exact (hom_qso_n_entry M j).1.trans ((h j 1).trans (hom_qso_n_entry N j).1.symm)
  · exact (hom_qso_n_entry M j).2.trans ((congrArg Neg.neg (h j 0)).trans
      (hom_qso_n_entry N j).2.symm)

/-- The coordinate u = P_{1−c}/P_c of a matrix where n = P_c Q_d/Δ is a unit. -/
def homQsoU1 (M : HomQsoPt R) (i : Fin 2 × Fin 2) (n : Rˣ) : R := ↑n⁻¹ * homQsoN M (1 - i.1) i.2

/-- The coordinate v = Q_{1−d}/Q_d. -/
def homQsoV1 (M : HomQsoPt R) (i : Fin 2 × Fin 2) (n : Rˣ) : R := ↑n⁻¹ * homQsoN M i.1 (1 - i.2)

theorem hom_qso_uv_entry (M : HomQsoPt R) (i : Fin 2 × Fin 2) (n : Rˣ)
    (hn : (n : R) = homQsoN M i.1 i.2) (a b : Fin 2) :
    homQsoUVEntry i (homQsoU1 M i n) (homQsoV1 M i n) n a b = homQsoN M a b := by
  have h3 : ((n⁻¹ : Rˣ) : R) * homQsoN M i.1 i.2 = 1 := hn ▸ n.inv_mul
  have hf : ∀ x y : Fin 2, x ≠ y → 1 - y = x := by decide
  have hr := hom_qso_n_rank M a i.2 i.1 b
  rw [homQsoUVEntry, homQsoU1, homQsoV1, hn]
  by_cases h1 : a = i.1 <;> by_cases h2 : b = i.2
  · simp [h1, h2]
  · rw [if_pos h1, if_neg h2, hf _ _ h2, h1]
    linear_combination homQsoN M i.1 b * h3
  · rw [if_neg h1, if_pos h2, hf _ _ h1, h2]
    linear_combination homQsoN M a i.2 * h3
  · rw [if_neg h1, if_neg h2, hf _ _ h1, hf _ _ h2]
    linear_combination (((n⁻¹ : Rˣ) : R) * hr + homQsoN M a b * h3) *
      (((n⁻¹ : Rˣ) : R) * homQsoN M i.1 i.2) + homQsoN M a b * h3

/-- The determinant at M is the inverse of P_c Q_d/Δ. -/
theorem hom_qso_uv_delta (M : HomQsoPt R) (i : Fin 2 × Fin 2) (n : Rˣ)
    (hn : (n : R) = homQsoN M i.1 i.2) :
    (n : R) * homQsoDelta i (homQsoU1 M i n) (homQsoV1 M i n) = 1 := by
  have h1 := hom_qso_uv_entry M i n hn
  refine Eq.trans ?_ (hom_qso_n_one M)
  rw [← h1, ← h1]
  obtain ⟨c, d⟩ := i
  fin_cases c <;> fin_cases d <;> simp [homQsoUVEntry, homQsoDelta] <;> ring

/-- Equal matrices have chart coordinates that are equal or inverse to each other. -/
theorem hom_qso_uv_trans (M : HomQsoPt R) (i j : Fin 2 × Fin 2) (n m : Rˣ)
    (hn : (n : R) = homQsoN M i.1 i.2) (hm : (m : R) = homQsoN M j.1 j.2) :
    (if i.1 = j.1 then homQsoU1 M i n = homQsoU1 M j m
      else homQsoU1 M i n * homQsoU1 M j m = 1) ∧
    (if i.2 = j.2 then homQsoV1 M i n = homQsoV1 M j m
      else homQsoV1 M i n * homQsoV1 M j m = 1) := by
  have h3 : ((n⁻¹ : Rˣ) : R) * homQsoN M i.1 i.2 = 1 := hn ▸ n.inv_mul
  have h4 : ((m⁻¹ : Rˣ) : R) * homQsoN M j.1 j.2 = 1 := hm ▸ m.inv_mul
  have hf : ∀ x y : Fin 2, x ≠ y → 1 - x = y ∧ 1 - y = x := by decide
  constructor
  · split
    · next h =>
      have hr := hom_qso_n_rank M (1 - i.1) i.2 i.1 j.2
      rw [← h] at h4
      rw [homQsoU1, homQsoU1, ← h]
      linear_combination -(((n⁻¹ : Rˣ) : R) * homQsoN M (1 - i.1) i.2) * h4 +
        ((m⁻¹ : Rˣ) : R) * ((n⁻¹ : Rˣ) : R) * hr + (((m⁻¹ : Rˣ) : R) * homQsoN M (1 - i.1) j.2) * h3
    · next h =>
      have hr := hom_qso_n_rank M j.1 i.2 i.1 j.2
      rw [homQsoU1, homQsoU1, (hf _ _ h).1, (hf _ _ h).2]
      linear_combination ((m⁻¹ : Rˣ) : R) * ((n⁻¹ : Rˣ) : R) * hr +
        ((m⁻¹ : Rˣ) : R) * homQsoN M j.1 j.2 * h3 + h4
  · split
    · next h =>
      have hr := hom_qso_n_rank M i.1 (1 - i.2) j.1 i.2
      rw [← h] at h4
      rw [homQsoV1, homQsoV1, ← h]
      linear_combination -(((n⁻¹ : Rˣ) : R) * homQsoN M i.1 (1 - i.2)) * h4 +
        ((m⁻¹ : Rˣ) : R) * ((n⁻¹ : Rˣ) : R) * hr + (((m⁻¹ : Rˣ) : R) * homQsoN M j.1 (1 - i.2)) * h3
    · next h =>
      have hr := hom_qso_n_rank M i.1 j.2 j.1 i.2
      rw [homQsoV1, homQsoV1, (hf _ _ h).1, (hf _ _ h).2]
      linear_combination ((m⁻¹ : Rˣ) : R) * ((n⁻¹ : Rˣ) : R) * hr +
        ((m⁻¹ : Rˣ) : R) * homQsoN M j.1 j.2 * h3 + h4

/-- Conversely, points of two charts with equal or inverse coordinates have the same matrix. -/
theorem hom_qso_uv_glue (i j : Fin 2 × Fin 2) {u v e u' v' e' : R}
    (h : e * homQsoDelta i u v = 1) (h' : e' * homQsoDelta j u' v' = 1)
    (hu : if i.1 = j.1 then u = u' else u * u' = 1)
    (hv : if i.2 = j.2 then v = v' else v * v' = 1) :
    homQsoOfUV i u v e h = homQsoOfUV j u' v' e' h' := by
  have hx (c c' : Fin 2) (x x' : R) (hx : if c = c' then x = x' else x * x' = 1) (a : Fin 2) :
      (if c = c' then 1 else x) * (if a = c' then 1 else x') = if a = c then 1 else x := by
    have hf : ∀ c c' a : Fin 2, c ≠ c' → (a = c' ↔ a ≠ c) := by decide
    by_cases h1 : c = c'
    · rw [if_pos h1] at hx ⊢
      rw [hx, h1, one_mul]
    · rw [if_neg h1] at hx ⊢
      by_cases h2 : a = c
      · rw [if_neg (fun h3 => (hf c c' a h1).mp h3 h2), if_pos h2, hx]
      · rw [if_pos ((hf c c' a h1).mpr h2), if_neg h2, mul_one]
  have hd : homQsoDelta i u v =
      (if i.1 = j.1 then 1 else u) * (if i.2 = j.2 then 1 else v) * homQsoDelta j u' v' := by
    rw [hom_qso_delta_eq, hom_qso_delta_eq, ← hx i.1 j.1 u u' hu 0, ← hx i.1 j.1 u u' hu 1,
      ← hx i.2 j.2 v v' hv 0, ← hx i.2 j.2 v v' hv 1]
    ring
  have he : e' = e * ((if i.1 = j.1 then 1 else u) * (if i.2 = j.2 then 1 else v)) := by
    rw [hd] at h
    linear_combination -e' * h +
      e * ((if i.1 = j.1 then 1 else u) * (if i.2 = j.2 then 1 else v)) * h'
  refine hom_qso_n_ext fun a b => ?_
  rw [hom_qso_uv_n, hom_qso_uv_n, homQsoUVEntry, homQsoUVEntry, he, ← hx i.1 j.1 u u' hu a,
    ← hx i.2 j.2 v v' hv b]
  ring

theorem hom_qso_uv_map (f : R →+* S) (i : Fin 2 × Fin 2) (u v e : R)
    (h : e * homQsoDelta i u v = 1) (h' : f e * homQsoDelta i (f u) (f v) = 1) :
    homQsoPtMap f (homQsoOfUV i u v e h) = homQsoOfUV i (f u) (f v) (f e) h' := by
  refine hom_qso_n_ext fun a b => ?_
  rw [hom_qso_n_map, hom_qso_uv_n, hom_qso_uv_n, homQsoUVEntry, homQsoUVEntry]
  simp only [map_mul, apply_ite f, map_one]

theorem hom_qso_delta_map (f : R →+* S) (i : Fin 2 × Fin 2) (u v : R) :
    f (homQsoDelta i u v) = homQsoDelta i (f u) (f v) := by
  simp only [homQsoDelta, map_sub, map_mul, apply_ite f, map_one]

end Coordinates

/-! ### The open complement of the relative diagonal -/

section Complement

variable (k : Type u) [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

instance homQsoStructSeparated : IsSeparated (homQpcStruct k) := by
  haveI : IsIso (Spec.map (CommRingCat.ofHom (homQpcZero k).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (homQpcZero k).toCommRingCatIso.hom.op))
  unfold homQpcStruct
  infer_instance

/-- U is the open complement of the range of the relative diagonal of ℙ¹ over k. -/
def homQsoU : (homQpsX k).Opens :=
  ⟨(Set.range (pullback.diagonal (homQpcStruct k)).base)ᶜ,
    (pullback.diagonal (homQpcStruct k)).isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- In the chart i the diagonal is the zero set of the local determinant. -/
theorem hom_qso_diag_chart (i : Fin 2 × Fin 2) (y : PrimeSpectrum (homQpgChart k i)) :
    (homQpsChart k i).base y ∈ homQsoU k ↔ homQscEq k i ∉ y.asIdeal := by
  have h1 : (homQpsChart k i).base ⁻¹' Set.range (pullback.diagonal (homQpcStruct k)).base =
      PrimeSpectrum.zeroLocus {homQscEq k i} := by
    rw [← Scheme.Pullback.range_snd, ← hom_qps_iso_range (hom_qps_diagonal k i).isoPullback,
      IsPullback.isoPullback_hom_snd]
    refine (PrimeSpectrum.range_comap_of_surjective _ (homQpsDiag k i)
      (hom_qps_diag_surjective k i)).trans ?_
    rw [hom_qps_diag_kernel, PrimeSpectrum.zeroLocus_span]
  have h2 := Set.ext_iff.mp h1 y
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at h2
  exact not_congr h2

variable {k} {R S : Type u} [CommRing R] [CommRing S]

/-- A ring map from a chart is determined by the constants and the two coordinates. -/
theorem hom_qso_chart_ext {i : Fin 2 × Fin 2} {f g : homQpgChart k i →+* R}
    (h : f.comp (algebraMap k _) = g.comp (algebraMap k _)) (hu : f (homQscU k i) = g (homQscU k i))
    (hv : f (homQscV k i) = g (homQscV k i)) : f = g := by
  have hc (a : k) : f.comp (algebraMap k _) a = g.comp (algebraMap k _) a := by rw [h]
  have hx (z : homQpgChart k i) (hz : f z = g z) :
      f.comp (Polynomial.aeval (R := k) z).toRingHom =
        g.comp (Polynomial.aeval (R := k) z).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · show f (Polynomial.aeval z (Polynomial.C a)) = g (Polynomial.aeval z (Polynomial.C a))
      rw [Polynomial.aeval_C]
      exact hc a
    · show f (Polynomial.aeval z Polynomial.X) = g (Polynomial.aeval z Polynomial.X)
      rw [Polynomial.aeval_X, hz]
  refine (hom_qps_chart_lift k i (g.comp (Polynomial.aeval (R := k) (homQscU k i)).toRingHom)
    (g.comp (Polynomial.aeval (R := k) (homQscV k i)).toRingHom) fun a => ?_).unique
      ⟨hx _ hu, hx _ hv⟩ ⟨rfl, rfl⟩
  show g (Polynomial.aeval _ (Polynomial.C a)) = g (Polynomial.aeval _ (Polynomial.C a))
  rw [Polynomial.aeval_C, Polynomial.aeval_C]

theorem hom_qso_chart_exists (φ : k →+* R) (i : Fin 2 × Fin 2) (u v : R) :
    ∃ l : homQpgChart k i →+* R, l.comp (algebraMap k _) = φ ∧ l (homQscU k i) = u ∧
      l (homQscV k i) = v := by
  obtain ⟨l, ⟨h1, h2⟩, -⟩ := hom_qps_chart_lift k i (Polynomial.eval₂RingHom φ u)
    (Polynomial.eval₂RingHom φ v) fun a => by simp
  refine ⟨l, RingHom.ext fun a => ?_, ?_, ?_⟩
  · have h := RingHom.congr_fun h1 (Polynomial.C a)
    simpa using h
  · have h := RingHom.congr_fun h1 Polynomial.X
    simpa using h
  · have h := RingHom.congr_fun h2 Polynomial.X
    simpa using h

/-- The point (u, v) of the chart i with values in R. -/
def homQsoChartRing (φ : k →+* R) (i : Fin 2 × Fin 2) (u v : R) : homQpgChart k i →+* R :=
  (hom_qso_chart_exists φ i u v).choose

theorem hom_qso_chart_ring (φ : k →+* R) (i : Fin 2 × Fin 2) (u v : R) :
    (homQsoChartRing φ i u v).comp (algebraMap k _) = φ ∧
      homQsoChartRing φ i u v (homQscU k i) = u ∧ homQsoChartRing φ i u v (homQscV k i) = v :=
  (hom_qso_chart_exists φ i u v).choose_spec

theorem hom_qso_chart_eta {i : Fin 2 × Fin 2} (f : homQpgChart k i →+* R) :
    homQsoChartRing (f.comp (algebraMap k _)) i (f (homQscU k i)) (f (homQscV k i)) = f :=
  hom_qso_chart_ext (hom_qso_chart_ring _ _ _ _).1 (hom_qso_chart_ring _ _ _ _).2.1
    (hom_qso_chart_ring _ _ _ _).2.2

theorem hom_qso_chart_comp (f : R →+* S) (φ : k →+* R) (i : Fin 2 × Fin 2) (u v : R) :
    f.comp (homQsoChartRing φ i u v) = homQsoChartRing (f.comp φ) i (f u) (f v) := by
  obtain ⟨h1, h2, h3⟩ := hom_qso_chart_ring φ i u v
  obtain ⟨g1, g2, g3⟩ := hom_qso_chart_ring (f.comp φ) i (f u) (f v)
  exact hom_qso_chart_ext (by rw [RingHom.comp_assoc, h1, g1]) (by rw [RingHom.comp_apply, h2, g2])
    (by rw [RingHom.comp_apply, h3, g3])

theorem hom_qso_chart_delta {i : Fin 2 × Fin 2} (f : homQpgChart k i →+* R) :
    f (homQscEq k i) = homQsoDelta i (f (homQscU k i)) (f (homQscV k i)) := by
  rw [hom_qsc_equation]
  exact hom_qso_delta_map f i _ _

/-- The R-point of ℙ¹ × ℙ¹ with coordinates u = P_{1−c}/P_c and v = Q_{1−d}/Q_d in the chart
i = (c, d). -/
def homQsoXPt (φ : k →+* R) (i : Fin 2 × Fin 2) (u v : R) : Spec (.of R) ⟶ homQpsX k :=
  Spec.map (CommRingCat.ofHom (homQsoChartRing φ i u v)) ≫ homQpsChart k i

theorem hom_qso_xpt_comp (f : R →+* S) (φ : k →+* R) (i : Fin 2 × Fin 2) (u v : R) :
    Spec.map (CommRingCat.ofHom f) ≫ homQsoXPt φ i u v = homQsoXPt (f.comp φ) i (f u) (f v) := by
  rw [homQsoXPt, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hom_qso_chart_comp]
  rfl

/-- Points of two charts agree in ℙ¹ × ℙ¹ if and only if each coordinate is the same, or inverse
when the chart of the factor changes. -/
theorem hom_qso_xpt_eq (φ : k →+* R) (i j : Fin 2 × Fin 2) (u v u' v' : R) :
    homQsoXPt φ i u v = homQsoXPt φ j u' v' ↔
      (if i.1 = j.1 then u = u' else u * u' = 1) ∧ (if i.2 = j.2 then v = v' else v * v' = 1) := by
  obtain ⟨a1, a2, a3⟩ := hom_qso_chart_ring φ i u v
  obtain ⟨b1, b2, b3⟩ := hom_qso_chart_ring φ j u' v'
  constructor
  · intro h
    have hp := hom_qps_pair_pullback k i j
    obtain ⟨l, hl⟩ := Spec.map_surjective (hp.lift _ _ h)
    have e1 : l.hom.comp (Subalgebra.inclusion (show homQpgChart k i ≤ homQpgOverlap k i j from
        le_sup_left)).toRingHom = homQsoChartRing φ i u v := by
      have h1 := hp.lift_fst _ _ h
      rw [← hl, homQscRes, ← Spec.map_comp] at h1
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    have e2 : l.hom.comp (Subalgebra.inclusion (show homQpgChart k j ≤ homQpgOverlap k i j from
        le_sup_right)).toRingHom = homQsoChartRing φ j u' v' := by
      have h1 := hp.lift_snd _ _ h
      rw [← hl, homQscRes, ← Spec.map_comp] at h1
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    have f1 := RingHom.congr_fun e1 (homQscU k i)
    have f2 := RingHom.congr_fun e1 (homQscV k i)
    have f3 := RingHom.congr_fun e2 (homQscU k j)
    have f4 := RingHom.congr_fun e2 (homQscV k j)
    rw [a2] at f1
    rw [a3] at f2
    rw [b2] at f3
    rw [b3] at f4
    obtain ⟨t1, t2⟩ := hom_qsc_transition k i j
    constructor
    · split
      · next hc =>
        rw [if_pos hc] at t1
        exact f1.symm.trans ((congrArg l.hom t1).trans f3)
      · next hc =>
        rw [if_neg hc] at t1
        rw [← f1, ← f3]
        exact (map_mul l.hom _ _).symm.trans ((congrArg l.hom t1).trans (map_one _))
    · split
      · next hc =>
        rw [if_pos hc] at t2
        exact f2.symm.trans ((congrArg l.hom t2).trans f4)
      · next hc =>
        rw [if_neg hc] at t2
        rw [← f2, ← f4]
        exact (map_mul l.hom _ _).symm.trans ((congrArg l.hom t2).trans (map_one _))
  · rintro ⟨hu, hv⟩
    letI := φ.toAlgebra
    let F : homQpgChart k i →ₐ[k] R :=
      { homQsoChartRing φ i u v with commutes' := RingHom.congr_fun a1 }
    let G : homQpgChart k j →ₐ[k] R :=
      { homQsoChartRing φ j u' v' with commutes' := RingHom.congr_fun b1 }
    apply pullback.hom_ext
    · rw [homQsoXPt, homQsoXPt, Category.assoc, Category.assoc, hom_qps_fst, hom_qps_fst]
      refine hom_qps_compat k i.1 j.1 F G (homQscU k i) (homQscU k j) ?_
      show if i.1 = j.1 then homQsoChartRing φ i u v (homQscU k i) =
        homQsoChartRing φ j u' v' (homQscU k j) else homQsoChartRing φ i u v (homQscU k i) *
          homQsoChartRing φ j u' v' (homQscU k j) = 1
      rwa [a2, b2]
    · rw [homQsoXPt, homQsoXPt, Category.assoc, Category.assoc, hom_qps_snd, hom_qps_snd]
      refine hom_qps_compat k i.2 j.2 F G (homQscV k i) (homQscV k j) ?_
      show if i.2 = j.2 then homQsoChartRing φ i u v (homQscV k i) =
        homQsoChartRing φ j u' v' (homQscV k j) else homQsoChartRing φ i u v (homQscV k i) *
          homQsoChartRing φ j u' v' (homQscV k j) = 1
      rwa [a3, b3]

end Complement

/-! ### The isomorphism of Spec A with the complement of the diagonal -/

section Iso

/-- Two schemes with open covers by the same schemes V_i are isomorphic if the covers have the same
intersections. -/
theorem hom_qso_two_covers {Y W : Scheme.{u}} {J : Type u} {V : J → Scheme.{u}}
    (a : ∀ i, V i ⟶ Y) (b : ∀ i, V i ⟶ W) [∀ i, IsOpenImmersion (a i)] [∀ i, IsOpenImmersion (b i)]
    (ha : ∀ y : Y, ∃ i, y ∈ Set.range (a i).base) (hb : ∀ y : W, ∃ i, y ∈ Set.range (b i).base)
    (h : ∀ (R : CommRingCat.{u}) i j (x : Spec R ⟶ V i) (y : Spec R ⟶ V j),
      x ≫ a i = y ≫ a j ↔ x ≫ b i = y ≫ b j) :
    ∃ e : Y ≅ W, ∀ i, a i ≫ e.hom = b i := by
  let A : Scheme.OpenCover.{u} Y := {
    J := J
    obj := V
    map := a
    f x := (ha x).choose
    covers x := (ha x).choose_spec }
  let B : Scheme.OpenCover.{u} W := {
    J := J
    obj := V
    map := b
    f x := (hb x).choose
    covers x := (hb x).choose_spec }
  have hA (i j : J) : pullback.fst (a i) (a j) ≫ b i = pullback.snd (a i) (a j) ≫ b j := by
    refine (Scheme.affineCover (pullback (a i) (a j))).hom_ext _ _ fun z => ?_
    rw [← Category.assoc, ← Category.assoc]
    refine (h _ i j _ _).mp ?_
    rw [Category.assoc, Category.assoc, pullback.condition]
  let f : Y ⟶ W := A.glueMorphisms b hA
  have hB (i j : J) : pullback.fst (b i) (b j) ≫ a i = pullback.snd (b i) (b j) ≫ a j := by
    refine (Scheme.affineCover (pullback (b i) (b j))).hom_ext _ _ fun z => ?_
    rw [← Category.assoc, ← Category.assoc]
    refine (h _ i j _ _).mpr ?_
    rw [Category.assoc, Category.assoc, pullback.condition]
  let g : W ⟶ Y := B.glueMorphisms a hB
  have hf (i) : a i ≫ f = b i := A.ι_glueMorphisms _ _ i
  have hg (i) : b i ≫ g = a i := B.ι_glueMorphisms _ _ i
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · refine A.hom_ext _ _ fun i => ?_
    show a i ≫ f ≫ g = a i ≫ 𝟙 _
    rw [← Category.assoc, hf, hg, Category.comp_id]
  · refine B.hom_ext _ _ fun i => ?_
    show b i ≫ g ≫ f = b i ≫ 𝟙 _
    rw [← Category.assoc, hg, hf, Category.comp_id]

variable (k : Type u) [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ring map of the open set P_c Q_d ≠ 0 of Spec A into the chart i = (c, d). -/
def homQsoKappa (i : Fin 2 × Fin 2) : homQpgChart k i →+* HomQsoAi k i :=
  homQsoChartRing (algebraMap k (HomQsoAi k i)) i (homQsoU1 (homQsoMi k i) i (homQsoUnit k i))
    (homQsoV1 (homQsoMi k i) i (homQsoUnit k i))

theorem hom_qso_kappa_eq (i : Fin 2 × Fin 2) :
    (homQsoUnit k i : HomQsoAi k i) * homQsoKappa k i (homQscEq k i) = 1 := by
  obtain ⟨-, h2, h3⟩ := hom_qso_chart_ring (algebraMap k (HomQsoAi k i)) i
    (homQsoU1 (homQsoMi k i) i (homQsoUnit k i)) (homQsoV1 (homQsoMi k i) i (homQsoUnit k i))
  rw [hom_qso_chart_delta, homQsoKappa, h2, h3]
  exact hom_qso_uv_delta _ _ _ (hom_qso_unit_val k i)

/-- A ring map P → Q is the localization at f if f becomes a unit and there is an inverse map to
P[1/f]. -/
theorem hom_qso_loc_inverse {P Q : Type*} [CommRing P] [CommRing Q] (f : P) (c : P →+* Q)
    (hf : IsUnit (c f)) (s : Q →+* Localization.Away f) (h1 : s.comp c = algebraMap P _)
    (h2 : ∀ r : Localization.Away f →+* Q, r.comp (algebraMap P _) = c → r.comp s = RingHom.id Q) :
    letI := c.toAlgebra
    IsLocalization.Away f Q := by
  letI := c.toAlgebra
  let r : Localization.Away f →+* Q := IsLocalization.Away.lift f hf
  have hr : r.comp (algebraMap P _) = c := IsLocalization.Away.lift_comp f hf
  have h3 : s.comp r = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers f) (by
      rw [RingHom.comp_assoc, hr, h1, RingHom.id_comp])
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers f)
    (AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom r s (h2 r hr) h3) fun x =>
      RingHom.congr_fun hr x)

theorem hom_qso_kappa_coord (i : Fin 2 × Fin 2) :
    (homQsoKappa k i).comp (algebraMap k _) = algebraMap k (HomQsoAi k i) ∧
      homQsoKappa k i (homQscU k i) = homQsoU1 (homQsoMi k i) i (homQsoUnit k i) ∧
      homQsoKappa k i (homQscV k i) = homQsoV1 (homQsoMi k i) i (homQsoUnit k i) :=
  hom_qso_chart_ring _ _ _ _

section Inverse

variable {k} {L : Type u} [CommRing L] {i : Fin 2 × Fin 2} (q : homQpgChart k i →+* L) (e : Lˣ)
  (he : ((e⁻¹ : Lˣ) : L) * homQsoDelta i (q (homQscU k i)) (q (homQscV k i)) = 1)

/-- The matrix over L of a point of the chart where the determinant is the unit e. -/
def homQsoInvPt : HomQsoPt L := homQsoOfUV i (q (homQscU k i)) (q (homQscV k i)) _ he

theorem hom_qso_inv_fun :
    homQsoOfPt (q.comp (algebraMap k _)) (homQsoInvPt q e he) (homQsoFun k i) =
    ((e⁻¹ : Lˣ) : L) := by
  rw [homQsoFun, ← hom_qso_n_map, hom_qso_of_pt_map, homQsoInvPt, hom_qso_uv_n, homQsoUVEntry,
    if_pos rfl, if_pos rfl, mul_one, mul_one]

/-- The ring map of the inverse of the chart comparison. -/
def homQsoInv : HomQsoAi k i →+* L :=
  IsLocalization.Away.lift (S := HomQsoAi k i) (homQsoFun k i)
    (g := homQsoOfPt (q.comp (algebraMap k _)) (homQsoInvPt q e he))
    (by rw [hom_qso_inv_fun]; exact Units.isUnit _)

theorem hom_qso_inv_comp : (homQsoInv q e he).comp (algebraMap (HomQsoA k) (HomQsoAi k i)) =
    homQsoOfPt (q.comp (algebraMap k _)) (homQsoInvPt q e he) :=
  IsLocalization.Away.lift_comp (homQsoFun k i) _

theorem hom_qso_inv_pt : homQsoPtMap (homQsoInv q e he) (homQsoMi k i) = homQsoInvPt q e he := by
  rw [homQsoMi, ← hom_qso_pt_map_map, hom_qso_inv_comp, hom_qso_of_pt_map]

theorem hom_qso_inv_base : (homQsoInv q e he).comp (algebraMap k (HomQsoAi k i)) =
    q.comp (algebraMap k _) :=
  (congrArg (fun f => f.comp (algebraMap k (HomQsoA k))) (hom_qso_inv_comp q e he)).trans
    (hom_qso_of_pt_base _ _)

theorem hom_qso_inv_unit :
    homQsoInv q e he ((homQsoUnit k i)⁻¹ : (HomQsoAi k i)ˣ) = (e : L) := by
  have h1 : homQsoInv q e he (homQsoUnit k i) = ((e⁻¹ : Lˣ) : L) :=
    (RingHom.congr_fun (hom_qso_inv_comp q e he) (homQsoFun k i)).trans (hom_qso_inv_fun q e he)
  have h2 : homQsoInv q e he ((homQsoUnit k i)⁻¹ : (HomQsoAi k i)ˣ) *
      homQsoInv q e he (homQsoUnit k i) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [h1] at h2
  exact (Units.mul_inv_eq_one (u := e)).mp h2

theorem hom_qso_inv_kappa : (homQsoInv q e he).comp (homQsoKappa k i) = q := by
  have hne : ∀ x : Fin 2, 1 - x ≠ x := by decide
  obtain ⟨c1, c2, c3⟩ := hom_qso_kappa_coord k i
  have h1 (a b : Fin 2) : homQsoInv q e he (homQsoN (homQsoMi k i) a b) =
      homQsoUVEntry i (q (homQscU k i)) (q (homQscV k i)) ((e⁻¹ : Lˣ) : L) a b := by
    rw [← hom_qso_n_map (homQsoInv q e he) (homQsoMi k i) a b, hom_qso_inv_pt, homQsoInvPt,
      hom_qso_uv_n]
  refine hom_qso_chart_ext ?_ ?_ ?_
  · rw [RingHom.comp_assoc, c1, hom_qso_inv_base]
  · rw [RingHom.comp_apply, c2, homQsoU1, map_mul, hom_qso_inv_unit, h1, homQsoUVEntry,
      if_neg (hne _), if_pos rfl, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  · rw [RingHom.comp_apply, c3, homQsoV1, map_mul, hom_qso_inv_unit, h1, homQsoUVEntry,
      if_neg (hne _), if_pos rfl, mul_one, ← mul_assoc, Units.mul_inv, one_mul]

theorem hom_qso_kappa_inv (r : L →+* HomQsoAi k i) (hr : r.comp q = homQsoKappa k i) :
    r.comp (homQsoInv q e he) = RingHom.id _ := by
  obtain ⟨c1, c2, c3⟩ := hom_qso_kappa_coord k i
  have hU : r (q (homQscU k i)) = homQsoU1 (homQsoMi k i) i (homQsoUnit k i) :=
    (RingHom.congr_fun hr _).trans c2
  have hV : r (q (homQscV k i)) = homQsoV1 (homQsoMi k i) i (homQsoUnit k i) :=
    (RingHom.congr_fun hr _).trans c3
  have h1 : r ((e⁻¹ : Lˣ) : L) * homQsoDelta i (homQsoU1 (homQsoMi k i) i (homQsoUnit k i))
      (homQsoV1 (homQsoMi k i) i (homQsoUnit k i)) = 1 := by
    rw [← hU, ← hV, ← hom_qso_delta_map, ← map_mul, he, map_one]
  have h2 := hom_qso_uv_delta _ i _ (hom_qso_unit_val k i)
  have h3 : r ((e⁻¹ : Lˣ) : L) = homQsoUnit k i := by
    linear_combination (homQsoUnit k i : HomQsoAi k i) * h1 - r ((e⁻¹ : Lˣ) : L) * h2
  have h4 : homQsoPtMap r (homQsoInvPt q e he) = homQsoMi k i := by
    refine hom_qso_n_ext fun a b => ?_
    rw [hom_qso_n_map r (homQsoInvPt q e he) a b, homQsoInvPt, hom_qso_uv_n,
      ← hom_qso_uv_entry _ i _ (hom_qso_unit_val k i) a b, homQsoUVEntry, homQsoUVEntry, map_mul,
      map_mul, apply_ite r, apply_ite r, map_one, hU, hV, h3]
  refine IsLocalization.ringHom_ext (Submonoid.powers (homQsoFun k i)) ?_
  rw [RingHom.comp_assoc, hom_qso_inv_comp, hom_qso_of_pt_comp, h4, ← RingHom.comp_assoc, hr, c1,
    RingHom.id_comp]
  exact hom_qso_of_pt_eta (algebraMap (HomQsoA k) (HomQsoAi k i))

end Inverse

/-- **Chart comparison.** The open set P_c Q_d ≠ 0 of Spec A is the open set of the chart i where
the determinant is invertible. -/
theorem hom_qso_kappa_loc (i : Fin 2 × Fin 2) :
    letI := (homQsoKappa k i).toAlgebra
    IsLocalization.Away (homQscEq k i) (HomQsoAi k i) := by
  obtain ⟨e, he⟩ := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (homQscEq k i)) (homQscEq k i)
  have h1 : ((e⁻¹ : (Localization.Away (homQscEq k i))ˣ) : Localization.Away (homQscEq k i)) *
      homQsoDelta i (algebraMap _ (Localization.Away (homQscEq k i)) (homQscU k i))
        (algebraMap _ (Localization.Away (homQscEq k i)) (homQscV k i)) = 1 := by
    rw [← hom_qso_chart_delta, ← he, Units.inv_mul]
  exact hom_qso_loc_inverse _ _ (isUnit_iff_exists_inv'.mpr ⟨_, hom_qso_kappa_eq k i⟩)
    (homQsoInv _ e h1) (hom_qso_inv_kappa _ e h1) fun r hr => hom_qso_kappa_inv _ e h1 r hr

/-- The open set P_c Q_d ≠ 0 of Spec A, mapped to ℙ¹ × ℙ¹ by the chart coordinates. -/
def homQsoJ (i : Fin 2 × Fin 2) : Spec (.of (HomQsoAi k i)) ⟶ homQpsX k :=
  Spec.map (CommRingCat.ofHom (homQsoKappa k i)) ≫ homQpsChart k i

instance homQsoJOpen (i : Fin 2 × Fin 2) : IsOpenImmersion (homQsoJ k i) := by
  letI := (homQsoKappa k i).toAlgebra
  haveI : IsLocalization.Away (homQscEq k i) (HomQsoAi k i) := hom_qso_kappa_loc k i
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (homQsoKappa k i))) :=
    IsOpenImmersion.of_isLocalization (S := HomQsoAi k i) (homQscEq k i)
  unfold homQsoJ
  infer_instance

theorem hom_qso_kappa_range (i : Fin 2 × Fin 2) (y : PrimeSpectrum (homQpgChart k i)) :
    y ∈ Set.range (Spec.map (CommRingCat.ofHom (homQsoKappa k i))).base ↔
      homQscEq k i ∉ y.asIdeal := by
  letI := (homQsoKappa k i).toAlgebra
  haveI : IsLocalization.Away (homQscEq k i) (HomQsoAi k i) := hom_qso_kappa_loc k i
  exact Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (HomQsoAi k i) (homQscEq k i)) y

theorem hom_qso_j_range (i : Fin 2 × Fin 2) :
    Set.range (homQsoJ k i).base ⊆ Set.range (homQsoU k).ι.base := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨y, rfl⟩
  rw [homQsoJ, Scheme.comp_base_apply]
  exact (hom_qso_diag_chart k i _).mpr ((hom_qso_kappa_range k i _).mp ⟨y, rfl⟩)

/-- The map of the open set P_c Q_d ≠ 0 to U. -/
def homQsoK (i : Fin 2 × Fin 2) : Spec (.of (HomQsoAi k i)) ⟶ (homQsoU k).toScheme :=
  IsOpenImmersion.lift (homQsoU k).ι (homQsoJ k i) (hom_qso_j_range k i)

theorem hom_qso_k_inc (i : Fin 2 × Fin 2) : homQsoK k i ≫ (homQsoU k).ι = homQsoJ k i :=
  IsOpenImmersion.lift_fac _ _ _

instance homQsoKOpen (i : Fin 2 × Fin 2) : IsOpenImmersion (homQsoK k i) := by
  haveI : IsOpenImmersion (homQsoK k i ≫ (homQsoU k).ι) := by
    rw [hom_qso_k_inc]
    infer_instance
  exact IsOpenImmersion.of_comp _ (homQsoU k).ι

theorem hom_qso_k_cover (x : (homQsoU k).toScheme) :
    ∃ i : ULift.{u} (Fin 2 × Fin 2), x ∈ Set.range (homQsoK k i.down).base := by
  obtain ⟨i, y, hy⟩ := hom_qps_cover k ((homQsoU k).ι.base x)
  have hx : (homQpsChart k i).base y ∈ homQsoU k := by
    rw [hy]
    exact x.2
  obtain ⟨z, hz⟩ := (hom_qso_kappa_range k i y).mpr ((hom_qso_diag_chart k i y).mp hx)
  refine ⟨⟨i⟩, z, (homQsoU k).ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.comp_base_apply, hom_qso_k_inc, homQsoJ, Scheme.comp_base_apply, hz, hy]

theorem hom_qso_j_point {R : Type u} [CommRing R] (i : Fin 2 × Fin 2) (f : HomQsoAi k i →+* R) :
    Spec.map (CommRingCat.ofHom f) ≫ homQsoJ k i =
      homQsoXPt (f.comp (algebraMap k _)) i
        (homQsoU1 (homQsoPtMap f (homQsoMi k i)) i (Units.map f.toMonoidHom (homQsoUnit k i)))
        (homQsoV1 (homQsoPtMap f (homQsoMi k i)) i (Units.map f.toMonoidHom (homQsoUnit k i))) := by
  have h1 (a b : Fin 2) : f (↑(homQsoUnit k i)⁻¹ * homQsoN (homQsoMi k i) a b) =
      ↑(Units.map f.toMonoidHom (homQsoUnit k i))⁻¹ *
        homQsoN (homQsoPtMap f (homQsoMi k i)) a b := by
    rw [map_mul, hom_qso_n_map f (homQsoMi k i) a b, ← map_inv]
    rfl
  refine (hom_qso_xpt_comp f _ i _ _).trans ?_
  rw [homQsoU1, homQsoV1, h1, h1]
  rfl

theorem hom_qso_unit_map {R : Type u} [CommRing R] (i : Fin 2 × Fin 2) (f : HomQsoAi k i →+* R) :
    ((Units.map f.toMonoidHom (homQsoUnit k i) : Rˣ) : R) =
      homQsoN (homQsoPtMap f (homQsoMi k i)) i.1 i.2 := by
  rw [hom_qso_n_map, ← hom_qso_unit_val]
  rfl

/-- The opens V_i meet in the same way in Spec A and in ℙ¹ × ℙ¹. -/
theorem hom_qso_meet {R : Type u} [CommRing R] (i j : Fin 2 × Fin 2) (f : HomQsoAi k i →+* R)
    (g : HomQsoAi k j →+* R) :
    Spec.map (CommRingCat.ofHom f) ≫ homQsoInc k i =
        Spec.map (CommRingCat.ofHom g) ≫ homQsoInc k j ↔
      Spec.map (CommRingCat.ofHom f) ≫ homQsoJ k i =
        Spec.map (CommRingCat.ofHom g) ≫ homQsoJ k j := by
  have hl : Spec.map (CommRingCat.ofHom f) ≫ homQsoInc k i =
      Spec.map (CommRingCat.ofHom g) ≫ homQsoInc k j ↔
      f.comp (algebraMap (HomQsoA k) _) = g.comp (algebraMap (HomQsoA k) _) := by
    rw [homQsoInc, homQsoInc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    exact ⟨fun h => congrArg CommRingCat.Hom.hom (Spec.map_injective h), fun h => by rw [h]⟩
  have hn := hom_qso_unit_map k i f
  have hm := hom_qso_unit_map k j g
  rw [hl]
  constructor
  · intro h
    have hc : f.comp (algebraMap k _) = g.comp (algebraMap k _) :=
      congrArg (fun l => l.comp (algebraMap k (HomQsoA k))) h
    have hM : homQsoPtMap f (homQsoMi k i) = homQsoPtMap g (homQsoMi k j) :=
      congrArg (fun l => homQsoPtMap l (homQsoM k)) h
    rw [hom_qso_j_point, hom_qso_j_point, hc]
    rw [hM] at hn ⊢
    exact (hom_qso_xpt_eq _ i j _ _ _ _).mpr (hom_qso_uv_trans _ i j _ _ hn hm)
  · intro h
    have hc : f.comp (algebraMap k _) = g.comp (algebraMap k _) := by
      have h1 := congrArg (· ≫ homQpsStructure k) h
      dsimp only at h1
      rw [homQsoJ, homQsoJ, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        hom_qps_chart_base, hom_qps_chart_base, homQpsLocalBase, homQpsLocalBase, ← Spec.map_comp,
        ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, homQsoKappa,
        homQsoKappa, (hom_qso_chart_ring _ _ _ _).1, (hom_qso_chart_ring _ _ _ _).1] at h1
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    refine hom_qso_a_ext hc ?_
    rw [hom_qso_j_point, hom_qso_j_point, hc] at h
    obtain ⟨hu, hv⟩ := (hom_qso_xpt_eq _ i j _ _ _ _).mp h
    have e1 := hom_qso_uv_delta _ i _ hn
    have e2 := hom_qso_uv_delta _ j _ hm
    have h3 := hom_qso_uv_glue i j e1 e2 hu hv
    have h4 : homQsoPtMap f (homQsoMi k i) = homQsoOfUV i _ _ _ e1 :=
      hom_qso_n_ext fun a b => by rw [hom_qso_uv_n, hom_qso_uv_entry _ i _ hn]
    have h5 : homQsoPtMap g (homQsoMi k j) = homQsoOfUV j _ _ _ e2 :=
      hom_qso_n_ext fun a b => by rw [hom_qso_uv_n, hom_qso_uv_entry _ j _ hm]
    exact h4.trans (h3.trans h5.symm)

theorem hom_qso_iso_exists :
    ∃ e : homQsoV k ≅ (homQsoU k).toScheme,
      ∀ i : ULift.{u} (Fin 2 × Fin 2), homQsoInc k i.down ≫ e.hom = homQsoK k i.down := by
  refine hom_qso_two_covers (fun i : ULift.{u} (Fin 2 × Fin 2) => homQsoInc k i.down)
    (fun i => homQsoK k i.down) (fun y => ⟨_, (homQsoCover k).covers y⟩) (hom_qso_k_cover k)
    fun R i j x y => ?_
  obtain ⟨f, rfl⟩ := Spec.map_surjective x
  obtain ⟨g, rfl⟩ := Spec.map_surjective y
  refine (hom_qso_meet k i.down j.down f.hom g.hom).trans ?_
  rw [← cancel_mono (homQsoU k).ι, Category.assoc, Category.assoc, hom_qso_k_inc, hom_qso_k_inc]
  rfl

/-- **The open orbit.** The scheme of matrices of trace one and determinant zero is isomorphic to
the open complement U of the relative diagonal of ℙ¹ × ℙ¹. -/
def homQsoIso : homQsoV k ≅ (homQsoU k).toScheme := (hom_qso_iso_exists k).choose

theorem hom_qso_iso_inc (i : Fin 2 × Fin 2) :
    homQsoInc k i ≫ (homQsoIso k).hom ≫ (homQsoU k).ι = homQsoJ k i :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (homQsoU k).ι)
    ((hom_qso_iso_exists k).choose_spec ⟨i⟩)).trans (hom_qso_k_inc k i))

/-- The structure map of U. -/
def homQsoUStr : (homQsoU k).toScheme ⟶ Spec (.of k) := (homQsoU k).ι ≫ homQpsStructure k

/-- The isomorphism is over k. -/
theorem hom_qso_iso_over : (homQsoIso k).hom ≫ homQsoUStr k = homQsoStr k (HomQsoA k) := by
  refine (homQsoCover k).hom_ext _ _ fun i => ?_
  rw [hom_qso_cover_map, homQsoUStr, ← Category.assoc (homQsoIso k).hom, ← Category.assoc,
    hom_qso_iso_inc, homQsoJ, Category.assoc, hom_qps_chart_base, homQpsLocalBase, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, homQsoKappa, (hom_qso_chart_ring _ _ _ _).1, homQsoInc, homQsoStr,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- **Coordinates of the isomorphism.** Let M be a matrix over R such that n = P_c Q_d/Δ is a unit.
Then M maps to the point with P_{1−c}/P_c = N(1−c, d)/n and Q_{1−d}/Q_d = N(c, 1−d)/n in the chart
(c, d), where N(a, b) = P_a Q_b/Δ is `homQsoN`. -/
theorem hom_qso_iso_point {R : Type u} [CommRing R] (φ : k →+* R) (M : HomQsoPt R)
    (i : Fin 2 × Fin 2) (n : Rˣ) (hn : (n : R) = homQsoN M i.1 i.2) :
    homQsoVPt φ M ≫ (homQsoIso k).hom ≫ (homQsoU k).ι =
      homQsoXPt φ i (homQsoU1 M i n) (homQsoV1 M i n) := by
  have h1 : homQsoOfPt φ M (homQsoFun k i) = n := by
    rw [homQsoFun, ← hom_qso_n_map, hom_qso_of_pt_map, hn]
  have h2 : IsUnit (homQsoOfPt φ M (homQsoFun k i)) := by rw [h1]; exact n.isUnit
  have h3 := IsLocalization.Away.lift_comp (S := HomQsoAi k i) (homQsoFun k i) h2
  set f : HomQsoAi k i →+* R := IsLocalization.Away.lift (homQsoFun k i) h2
  have h4 : homQsoVPt φ M = Spec.map (CommRingCat.ofHom f) ≫ homQsoInc k i := by
    rw [homQsoInc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h3]
  have h5 : homQsoPtMap f (homQsoMi k i) = M := by
    rw [homQsoMi, ← hom_qso_pt_map_map, h3, hom_qso_of_pt_map]
  have h6 : Units.map f.toMonoidHom (homQsoUnit k i) = n :=
    Units.ext (by rw [hom_qso_unit_map, h5, hn])
  have h7 : f.comp (algebraMap k _) = φ := by
    show f.comp ((algebraMap (HomQsoA k) _).comp (algebraMap k (HomQsoA k))) = φ
    rw [← RingHom.comp_assoc, h3, hom_qso_of_pt_base]
  rw [h4, Category.assoc, hom_qso_iso_inc, hom_qso_j_point, h5, h6, h7]

end Iso

/-! ### U as the quotient of SL₂ by T -/

section Quotient

variable (k : Type u) [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The quotient map SL₂ → U. -/
def homQsoProj : homQsoSL k ⟶ (homQsoU k).toScheme := homQsoPi k ≫ (homQsoIso k).hom

theorem hom_qso_proj_over : homQsoProj k ≫ homQsoUStr k = homQsoStr k (HomQsoB k) := by
  rw [homQsoProj, Category.assoc, hom_qso_iso_over, hom_qso_pi_over]

/-- **Orientation.** The matrix g with rows (a₀, a₁) and (b₀, b₁) maps to the pair of points
([a₀ : a₁], [b₀ : b₁]). Where a_c and b_d are units the chart coordinates are a_{1−c}/a_c and
b_{1−d}/b_d. -/
theorem hom_qso_proj_point {R : Type u} [CommRing R] (φ : k →+* R)
    (g : SpecialLinearGroup (Fin 2) R) (i : Fin 2 × Fin 2) (a b : Rˣ) (ha : (a : R) = g.1 0 i.1)
    (hb : (b : R) = g.1 1 i.2) :
    homQsoSLPt φ g ≫ homQsoProj k ≫ (homQsoU k).ι =
      homQsoXPt φ i (↑a⁻¹ * g.1 0 (1 - i.1)) (↑b⁻¹ * g.1 1 (1 - i.2)) := by
  have hn : ((a * b : Rˣ) : R) = homQsoN (homQsoOrb g) i.1 i.2 := by
    rw [hom_qso_n_orb, ← ha, ← hb, Units.val_mul]
  have h1 := hom_qso_iso_point k φ (homQsoOrb g) i _ hn
  rw [homQsoProj, Category.assoc, ← Category.assoc, hom_qso_pi_point, h1, homQsoU1, homQsoV1,
    hom_qso_n_orb, hom_qso_n_orb, ← hb, ← ha, _root_.mul_inv, Units.val_mul]
  congr 1
  · linear_combination (↑a⁻¹ * g.1 0 (1 - i.1)) * b.inv_mul
  · linear_combination (↑b⁻¹ * g.1 1 (1 - i.2)) * a.inv_mul

/-- **U = T\SL₂: the torsor.** The map SL₂ → U is T-invariant, and (t, g) ↦ (tg, g) is an
isomorphism of T × SL₂ with SL₂ ×_U SL₂. -/
theorem hom_qso_u_torsor :
    IsPullback (homQsoAct k) (pullback.snd _ _) (homQsoProj k) (homQsoProj k) :=
  (hom_qso_torsor k).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (homQsoIso k)
    (by simp) (by simp) (by simp [homQsoProj]) (by simp [homQsoProj])

/-- **U = T\SL₂: the universal property.** Every morphism of schemes SL₂ → Z that is invariant under
the left action of T factors uniquely through SL₂ → U. -/
theorem hom_qso_u_quotient {Z : Scheme.{u}} (h : homQsoSL k ⟶ Z)
    (e : homQsoAct k ≫ h = pullback.snd _ _ ≫ h) :
    ∃! q : (homQsoU k).toScheme ⟶ Z, homQsoProj k ≫ q = h := by
  obtain ⟨q, hq, hu⟩ := hom_qso_quotient k h e
  refine ⟨(homQsoIso k).inv ≫ q, ?_, fun r hr => ?_⟩
  · show (homQsoPi k ≫ (homQsoIso k).hom) ≫ (homQsoIso k).inv ≫ q = h
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hq
  · rw [Iso.eq_inv_comp]
    exact hu _ ((Category.assoc _ _ _).symm.trans hr)

/-- The same statement as a colimit in the category of schemes. -/
def homQsoUCoequalizer : IsColimit (Cofork.ofπ (homQsoProj k) (hom_qso_u_torsor k).w) :=
  Cofork.IsColimit.mk' _ fun s =>
    ⟨(hom_qso_u_quotient k s.π s.condition).choose,
      (hom_qso_u_quotient k s.π s.condition).choose_spec.1,
      fun {m} hm => (hom_qso_u_quotient k s.π s.condition).choose_spec.2 m hm⟩

/-- **Zariski-local triviality.** Over the open set V_i = {P_c Q_d ≠ 0} of U the map SL₂ → U is the
projection T × V_i → V_i, and (t, x) corresponds to diag(t, t⁻¹)s_i(x). -/
theorem hom_qso_u_triv (i : Fin 2 × Fin 2) :
    IsPullback (homQsoTriv k i) (pullback.snd _ _) (homQsoProj k) (homQsoK k i) := by
  refine (hom_qso_triv k i).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (homQsoIso k)
    (by simp) (by simp) (by simp [homQsoProj]) ?_
  rw [Iso.refl_hom, Category.id_comp]
  exact (hom_qso_iso_exists k).choose_spec ⟨i⟩

end Quotient

/-! ### The right action of SL₂ -/

section Action

open TensorProduct

variable {R : Type*} [CommRing R]

/-- P_a Q_b/Δ transforms as a product of two row vectors: (P, Q)·h = (Ph, Qh). -/
theorem hom_qso_n_act (M : HomQsoPt R) (h : SpecialLinearGroup (Fin 2) R) :
    homQsoN (M <• h) = h.1ᵀ * homQsoN M * h.1 := by
  have h1 : (M <• h).1 = (h⁻¹).1 * M.1 * h.1 := rfl
  have hv : ∀ i j, (M <• h).1 i j = ((h⁻¹).1 * M.1 * h.1) i j := fun i j => by rw [h1]
  simp only [SpecialLinearGroup.SL2_inv_expl, mul_apply, Fin.sum_univ_two] at hv
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [homQsoN, hv, mul_apply, Fin.sum_univ_two] <;> ring

variable (k : Type u) [CommRing k]

/-- The universal matrix M in A ⊗ B. -/
def homQsoTM : HomQsoPt (HomQsoA k ⊗[k] HomQsoB k) :=
  homQsoPtMap Algebra.TensorProduct.includeLeftRingHom (homQsoM k)

/-- The universal group element h in A ⊗ B. -/
def homQsoTG : SpecialLinearGroup (Fin 2) (HomQsoA k ⊗[k] HomQsoB k) :=
  SpecialLinearGroup.map
    (Algebra.TensorProduct.includeRight : HomQsoB k →ₐ[k] _).toRingHom (homQsoG k)

/-- The ring map of the right action: it classifies h⁻¹Mh for the universal M and h. -/
def homQsoRhoRing : HomQsoA k →+* HomQsoA k ⊗[k] HomQsoB k :=
  homQsoOfPt (algebraMap k _) (homQsoTM k <• homQsoTG k)

/-- The right action Spec A × SL₂ → Spec A, as a morphism of schemes. -/
def homQsoRho : pullback (homQsoStr k (HomQsoA k)) (homQsoStr k (HomQsoB k)) ⟶ homQsoV k :=
  (pullbackSpecIso k (HomQsoA k) (HomQsoB k)).hom ≫ Spec.map (CommRingCat.ofHom (homQsoRhoRing k))

variable {k}

theorem hom_qso_vpt_over {R : Type u} [CommRing R] (φ : k →+* R) (M : HomQsoPt R) :
    homQsoVPt φ M ≫ homQsoStr k (HomQsoA k) = Spec.map (CommRingCat.ofHom φ) := by
  rw [homQsoStr, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hom_qso_of_pt_base]

theorem hom_qso_slpt_over {R : Type u} [CommRing R] (φ : k →+* R)
    (g : SpecialLinearGroup (Fin 2) R) :
    homQsoSLPt φ g ≫ homQsoStr k (HomQsoB k) = Spec.map (CommRingCat.ofHom φ) := by
  rw [homQsoStr, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hom_qso_of_sl_base]

/-- On R-points the action is (M, h) ↦ h⁻¹Mh. -/
theorem hom_qso_rho_point {R : Type u} [CommRing R] (φ : k →+* R) (M : HomQsoPt R)
    (h : SpecialLinearGroup (Fin 2) R) :
    pullback.lift (homQsoVPt φ M) (homQsoSLPt φ h)
      ((hom_qso_vpt_over φ M).trans (hom_qso_slpt_over φ h).symm) ≫ homQsoRho k =
        homQsoVPt φ (M <• h) := by
  letI := φ.toAlgebra
  let f : HomQsoA k →ₐ[k] R :=
    { homQsoOfPt φ M with commutes' := RingHom.congr_fun (hom_qso_of_pt_base φ M) }
  let g : HomQsoB k →ₐ[k] R :=
    { homQsoOfSL φ h with commutes' := RingHom.congr_fun (hom_qso_of_sl_base φ h) }
  let l : HomQsoA k ⊗[k] HomQsoB k →+* R := (Algebra.TensorProduct.productMap f g).toRingHom
  have hl1 : l.comp Algebra.TensorProduct.includeLeftRingHom = homQsoOfPt φ M :=
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.productMap_left f g)
  have hl2 : l.comp (Algebra.TensorProduct.includeRight : HomQsoB k →ₐ[k] _).toRingHom =
      homQsoOfSL φ h := congrArg AlgHom.toRingHom (Algebra.TensorProduct.productMap_right f g)
  have h1 : pullback.lift (homQsoVPt φ M) (homQsoSLPt φ h)
      ((hom_qso_vpt_over φ M).trans (hom_qso_slpt_over φ h).symm) =
      Spec.map (CommRingCat.ofHom l) ≫ (pullbackSpecIso k (HomQsoA k) (HomQsoB k)).inv := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, hl1]
    · rw [pullback.lift_snd, Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congrArg (fun z => Spec.map (CommRingCat.ofHom z)) hl2.symm
  have h2 : l.comp (algebraMap k _) = φ := by
    rw [← hom_qso_of_pt_base φ M, ← hl1]
    rfl
  have h3 : homQsoPtMap l (homQsoTM k) = M := by
    rw [homQsoTM, ← hom_qso_pt_map_map, hl1, hom_qso_of_pt_map]
  have h4 : SpecialLinearGroup.map l (homQsoTG k) = h := by
    rw [homQsoTG, ← hom_qso_sl_map_map, hl2, hom_qso_of_sl_map]
  rw [h1, homQsoRho, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, homQsoRhoRing, hom_qso_of_pt_comp, h2, hom_qso_map_act, h3, h4]

end Action

/-! ### Points of Spec A and of U -/

section UPoints

/-- The morphisms Spec R → Spec A over φ : k → R, for any commutative ring k. -/
def homQsoVPts {k : Type u} [CommRing k] {R : Type u} [CommRing R] (φ : k →+* R) :
    HomQsoPt R ≃ {p : Spec (.of R) ⟶ homQsoV k //
      p ≫ homQsoStr k (HomQsoA k) = Spec.map (CommRingCat.ofHom φ)} where
  toFun M := ⟨homQsoVPt φ M, hom_qso_vpt_over φ M⟩
  invFun p := homQsoPtMap (Spec.preimage p.1).hom (homQsoM k)
  left_inv M := by
    show homQsoPtMap (Spec.preimage (homQsoVPt φ M)).hom (homQsoM k) = M
    rw [homQsoVPt, Spec.preimage_map]
    exact hom_qso_of_pt_map φ M
  right_inv p := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨f, rfl⟩ := Spec.map_surjective p
    refine Subtype.ext ?_
    show homQsoVPt φ (homQsoPtMap (Spec.preimage (Spec.map f)).hom (homQsoM k)) = Spec.map f
    rw [Spec.preimage_map]
    have h1 : f.hom.comp (algebraMap k (HomQsoA k)) = φ := by
      rw [homQsoStr, ← Spec.map_comp] at hp
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hp)
    rw [homQsoVPt, ← h1, hom_qso_of_pt_eta]
    rfl

variable {k : Type u} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Points of U.** For every ring map φ : k → R the morphisms Spec R → U over φ are the matrices
of trace one and determinant zero over R. -/
def homQsoUPts {R : Type u} [CommRing R] (φ : k →+* R) :
    HomQsoPt R ≃ {p : Spec (.of R) ⟶ (homQsoU k).toScheme //
      p ≫ homQsoUStr k = Spec.map (CommRingCat.ofHom φ)} :=
  (homQsoVPts φ).trans
    { toFun := fun p => ⟨p.1 ≫ (homQsoIso k).hom, by rw [Category.assoc, hom_qso_iso_over, p.2]⟩
      invFun := fun p => ⟨p.1 ≫ (homQsoIso k).inv, by
        rw [← hom_qso_iso_over, Category.assoc, Iso.inv_hom_id_assoc, p.2]⟩
      left_inv := fun p => Subtype.ext (by simp)
      right_inv := fun p => Subtype.ext (by simp) }

theorem hom_qso_upts_val {R : Type u} [CommRing R] (φ : k →+* R) (M : HomQsoPt R) :
    (homQsoUPts φ M).1 = homQsoVPt φ M ≫ (homQsoIso k).hom := rfl

/-- Naturality in R. -/
theorem hom_qso_upts_map {R S : Type u} [CommRing R] [CommRing S] (φ : k →+* R) (f : R →+* S)
    (M : HomQsoPt R) : Spec.map (CommRingCat.ofHom f) ≫ (homQsoUPts φ M).1 =
      (homQsoUPts (f.comp φ) (homQsoPtMap f M)).1 := by
  rw [hom_qso_upts_val, hom_qso_upts_val, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hom_qso_of_pt_comp]

/-- The quotient map on R-points is g ↦ z₀·g. -/
theorem hom_qso_upts_proj {R : Type u} [CommRing R] (φ : k →+* R)
    (g : SpecialLinearGroup (Fin 2) R) :
    homQsoSLPt φ g ≫ homQsoProj k = (homQsoUPts φ (homQsoOrb g)).1 := by
  rw [homQsoProj, ← Category.assoc, hom_qso_pi_point, hom_qso_upts_val]

variable (k)

/-- The right action U × SL₂ → U. -/
def homQsoURho : pullback (homQsoUStr k) (homQsoStr k (HomQsoB k)) ⟶ (homQsoU k).toScheme :=
  pullback.lift (pullback.fst _ _ ≫ (homQsoIso k).inv) (pullback.snd _ _)
    (by rw [Category.assoc, ← hom_qso_iso_over, Iso.inv_hom_id_assoc, pullback.condition]) ≫
      homQsoRho k ≫ (homQsoIso k).hom

variable {k}

/-- The action on R-points of U is M·h = h⁻¹Mh. -/
theorem hom_qso_upts_act {R : Type u} [CommRing R] (φ : k →+* R) (M : HomQsoPt R)
    (h : SpecialLinearGroup (Fin 2) R) :
    pullback.lift (homQsoUPts φ M).1 (homQsoSLPt φ h)
      ((homQsoUPts φ M).2.trans (hom_qso_slpt_over φ h).symm) ≫ homQsoURho k =
        (homQsoUPts φ (M <• h)).1 := by
  have h1 : pullback.lift (homQsoUPts φ M).1 (homQsoSLPt φ h)
      ((homQsoUPts φ M).2.trans (hom_qso_slpt_over φ h).symm) ≫
      pullback.lift (pullback.fst (homQsoUStr k) (homQsoStr k (HomQsoB k)) ≫ (homQsoIso k).inv)
        (pullback.snd _ _) (by rw [Category.assoc, ← hom_qso_iso_over, Iso.inv_hom_id_assoc,
          pullback.condition]) = pullback.lift (homQsoVPt φ M) (homQsoSLPt φ h)
            ((hom_qso_vpt_over φ M).trans (hom_qso_slpt_over φ h).symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        hom_qso_upts_val, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  rw [homQsoURho, ← Category.assoc, h1, ← Category.assoc, hom_qso_rho_point, hom_qso_upts_val]

/-- Over a local ring every point of U lifts to SL₂, so U(R) is one orbit of SL₂(R). -/
theorem hom_qso_local_transitive {R : Type*} [CommRing R] [IsLocalRing R] (M : HomQsoPt R) :
    ∃ g : SpecialLinearGroup (Fin 2) R, homQsoOrb g = M := by
  have h1 : IsUnit (homQsoN M 0 1) ∨ IsUnit (-homQsoN M 1 0) :=
    IsLocalRing.isUnit_or_isUnit_of_add_one (by rw [← sub_eq_add_neg, hom_qso_n_one])
  rcases h1 with h | h
  · exact ⟨_, hom_qso_lift_orb M (0, 1) h.unit h.unit_spec⟩
  · exact ⟨_, hom_qso_lift_orb M (1, 0) ((IsUnit.neg_iff _).mp h).unit (IsUnit.unit_spec _)⟩

/-! ### Comparison with the modeled quadric of `HomOhcQuadric` -/

/-- Over a field the R-points are `HomOhcQuadric`, with the same action, base point, torus and base
change. All of this holds by definition. -/
theorem hom_qso_model_field (K L : Type*) [Field K] [Field L] :
    (HomQsoPt K = HomOhcQuadric K) ∧ (homQsoBase K = (homOhcBase K).pt) ∧
    (homQsoTorus K = homQohTorus K) ∧
    (∀ (M : HomOhcQuadric K) (g : SpecialLinearGroup (Fin 2) K),
      (show HomOhcQuadric K from (show HomQsoPt K from M) <• g) = M <• g) ∧
    ∀ (f : K →+* L) (M : HomOhcQuadric K), homQsoPtMap f M = homOhcQuadricMap f M :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **U(K) is `HomOhcQuadric K`** for every field K over k. -/
def homQsoFieldPts {K : Type u} [Field K] (φ : k →+* K) :
    HomOhcQuadric K ≃ {p : Spec (.of K) ⟶ (homQsoU k).toScheme //
      p ≫ homQsoUStr k = Spec.map (CommRingCat.ofHom φ)} := homQsoUPts φ

/-- The identification of U(K) is natural in K, and compatible with π and the action of SL₂(K). -/
theorem hom_qso_field_pts {K L : Type u} [Field K] [Field L] (φ : k →+* K) (f : K →+* L) :
    (∀ M, Spec.map (CommRingCat.ofHom f) ≫ (homQsoFieldPts φ M).1 =
      (homQsoFieldPts (f.comp φ) (homOhcQuadricMap f M)).1) ∧
    (∀ g, homQsoSLPt φ g ≫ homQsoProj k = (homQsoFieldPts φ ((homOhcBase K).pt <• g)).1) ∧
    ∀ M h, pullback.lift (homQsoFieldPts φ M).1 (homQsoSLPt φ h)
      ((homQsoFieldPts φ M).2.trans (hom_qso_slpt_over φ h).symm) ≫ homQsoURho k =
        (homQsoFieldPts φ (M <• h)).1 :=
  ⟨hom_qso_upts_map φ f, hom_qso_upts_proj φ, hom_qso_upts_act φ⟩

end UPoints

/-! ### Integral points -/

section Integral

/-- **Base change of the model.** For ρ : k₀ → k the scheme Spec A over k is the base change of
Spec A over k₀. -/
theorem hom_qso_model_square {k₀ k : Type u} [CommRing k₀] [CommRing k] (ρ : k₀ →+* k) :
    IsPullback (homQsoVPt ((algebraMap k (HomQsoA k)).comp ρ) (homQsoM k))
      (homQsoStr k (HomQsoA k)) (homQsoStr k₀ (HomQsoA k₀)) (Spec.map (CommRingCat.ofHom ρ)) := by
  refine hom_qso_spec_square _ _ _ _ (hom_qso_of_pt_base _ _) fun R _ x y h => ?_
  refine ⟨homQsoOfPt y (homQsoPtMap x (homQsoM k₀)), ⟨?_, hom_qso_of_pt_base _ _⟩, fun l hl => ?_⟩
  · rw [hom_qso_of_pt_comp, ← RingHom.comp_assoc, hom_qso_of_pt_base, hom_qso_of_pt_map, ← h,
      hom_qso_of_pt_eta]
  · refine hom_qso_a_ext (by rw [hl.2, hom_qso_of_pt_base]) ?_
    rw [hom_qso_of_pt_map, ← hl.1, hom_qso_pt_map_map, hom_qso_of_pt_map]

/-- The morphism from U over k to the model Spec A over k₀. -/
def homQsoToModel {k₀ k : Type u} [CommRing k₀] [Field k] (ρ : k₀ →+* k) :
    (homQsoU k).toScheme ⟶ homQsoV k₀ :=
  (homQsoIso k).inv ≫ homQsoVPt ((algebraMap k (HomQsoA k)).comp ρ) (homQsoM k)

/-- **Base change of U.** The open set U over k is the base change of the model over k₀. -/
theorem hom_qso_to_model_square {k₀ k : Type u} [CommRing k₀] [Field k] (ρ : k₀ →+* k) :
    IsPullback (homQsoToModel ρ) (homQsoUStr k) (homQsoStr k₀ (HomQsoA k₀))
      (Spec.map (CommRingCat.ofHom ρ)) :=
  (hom_qso_model_square ρ).of_iso (homQsoIso k) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [homQsoToModel, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id])
    (by rw [hom_qso_iso_over, Iso.refl_hom, Category.comp_id])
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])

theorem hom_qso_to_model {k₀ k R : Type u} [CommRing k₀] [Field k] [CommRing R] (ρ : k₀ →+* k)
    (φ : k →+* R) (M : HomQsoPt R) :
    (homQsoUPts φ M).1 ≫ homQsoToModel ρ = homQsoVPt (φ.comp ρ) M := by
  rw [hom_qso_upts_val, homQsoToModel, Category.assoc, Iso.hom_inv_id_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hom_qso_of_pt_comp, ← RingHom.comp_assoc, hom_qso_of_pt_base,
    hom_qso_of_pt_map]

/-- **Integral points.** Let O be a subring of R that contains the image of k₀. A point of U over R
extends to an O-point of the model over k₀ if and only if its matrix has entries in O. -/
theorem hom_qso_integral {k₀ k R : Type u} [CommRing k₀] [Field k] [CommRing R] (ρ : k₀ →+* k)
    (φ : k →+* R) (O : Subring R) (σ : k₀ →+* O) (hσ : O.subtype.comp σ = φ.comp ρ)
    (M : HomQsoPt R) :
    (∃ p : Spec (.of O) ⟶ homQsoV k₀,
      p ≫ homQsoStr k₀ (HomQsoA k₀) = Spec.map (CommRingCat.ofHom σ) ∧
      Spec.map (CommRingCat.ofHom O.subtype) ≫ p = (homQsoUPts φ M).1 ≫ homQsoToModel ρ) ↔
      ∀ i j, M.1 i j ∈ O := by
  rw [hom_qso_to_model]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨N, hN⟩ := (homQsoVPts σ).surjective ⟨p, hp⟩
    have h1 : p = homQsoVPt σ N := (congrArg Subtype.val hN).symm
    rw [h1, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hom_qso_of_pt_comp] at h
    have h2 := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    have h3 := congrArg (fun f => homQsoPtMap f (homQsoM k₀)) h2
    dsimp only [CommRingCat.hom_ofHom] at h3
    rw [hom_qso_of_pt_map, hom_qso_of_pt_map] at h3
    intro i j
    rw [← h3]
    exact (N.1 i j).2
  · intro h
    let N : HomQsoPt O := ⟨Matrix.of fun i j => ⟨M.1 i j, h i j⟩, by
      refine Subtype.ext ?_
      rw [trace_fin_two]
      exact (hom_qso_pt_eqs M).1, by
      refine Subtype.ext ?_
      rw [det_fin_two]
      exact sub_eq_zero.mpr (hom_qso_pt_eqs M).2⟩
    refine ⟨homQsoVPt σ N, hom_qso_vpt_over σ N, ?_⟩
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hom_qso_of_pt_comp, hσ]
    rfl

end Integral

/-! ### Borel sets of a restricted product -/

section Restricted

open Filter Set TopologicalSpace Topology
open scoped RestrictedProduct

variable {I : Type*} [Countable I] {X : I → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, SecondCountableTopology (X i)] {O : ∀ i, Set (X i)}

/-- The families that are integral outside the finite set s. -/
def homQsoStage (O : ∀ i, Set (X i)) (s : Finset I) : Set (Πʳ i, [X i, O i]) :=
  {x | ∀ i ∉ s, x.1 i ∈ O i}

omit [Countable I] [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)] in
theorem hom_qso_stage_cover : ⋃ s, homQsoStage O s = univ := by
  refine eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨(Filter.eventually_cofinite.mp x.2).toFinset, ?_⟩
  intro i hi
  by_contra h
  exact hi ((Filter.eventually_cofinite.mp x.2).mem_toFinset.mpr h)

omit [Countable I] [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)] in
theorem hom_qso_stage_le (s : Finset I) : cofinite ≤ 𝓟 ((s : Set I)ᶜ) :=
  le_principal_iff.mpr s.finite_toSet.compl_mem_cofinite

omit [Countable I] [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)] in
theorem hom_qso_stage_range (s : Finset I) :
    range (RestrictedProduct.inclusion X O (hom_qso_stage_le s)) = homQsoStage O s := by
  rw [RestrictedProduct.range_inclusion]
  rfl

/-- A restricted product of countably many second countable spaces over open subsets is second
countable. -/
theorem hom_qso_restricted_second (hO : ∀ i, IsOpen (O i)) :
    SecondCountableTopology (Πʳ i, [X i, O i]) := by
  have he (s : Finset I) := RestrictedProduct.isOpenEmbedding_inclusion_principal hO
    (hom_qso_stage_le s)
  haveI (s : Finset I) : SecondCountableTopology (homQsoStage O s) := by
    haveI : SecondCountableTopology (Πʳ i, [X i, O i]_[𝓟 ((s : Set I)ᶜ)]) :=
      RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
    rw [← hom_qso_stage_range]
    exact (he s).toIsEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := homQsoStage O) (fun s => ?_)
    hom_qso_stage_cover
  rw [← hom_qso_stage_range]
  exact (he s).isOpen_range

/-- **Borel sets of a restricted product.** The Borel σ-algebra of the restricted product topology
is generated by the components. -/
theorem hom_qso_restricted_borel [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (hO : ∀ i, IsOpen (O i)) :
    borel (Πʳ i, [X i, O i]) = MeasurableSpace.comap (fun x i => x.1 i) MeasurableSpace.pi := by
  have hpi : (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) = borel _ := BorelSpace.measurable_eq
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun W hW => ?_
    have h1 : W = ⋃ s : Finset I, W ∩ homQsoStage O s := by
      rw [← inter_iUnion, hom_qso_stage_cover, inter_univ]
    rw [h1]
    refine MeasurableSet.iUnion fun s => ?_
    have h2 := hW.preimage (RestrictedProduct.continuous_inclusion (R := X) (A := O)
      (hom_qso_stage_le s))
    rw [RestrictedProduct.isEmbedding_coe_of_principal.isOpen_iff] at h2
    obtain ⟨V, hV, hVW⟩ := h2
    refine ⟨V ∩ {x | ∀ i ∉ s, x i ∈ O i}, ?_, ?_⟩
    · refine MeasurableSet.inter
        (by rw [hpi]; exact MeasurableSpace.measurableSet_generateFrom hV) ?_
      have h3 : {x : ∀ i, X i | ∀ i ∉ s, x i ∈ O i} =
          ⋂ i, ⋂ (_ : i ∉ s), (fun x => x i) ⁻¹' O i := by
        ext x
        simp
      rw [h3]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (hO i).measurableSet.preimage (measurable_pi_apply i)
    · ext x
      constructor
      · rintro ⟨hx, hs⟩
        let z : Πʳ i, [X i, O i]_[𝓟 ((s : Set I)ᶜ)] :=
          ⟨x.1, Filter.eventually_principal.mpr fun i hi => hs i hi⟩
        have h4 : z ∈ DFunLike.coe ⁻¹' V := hx
        rw [hVW] at h4
        exact ⟨h4, hs⟩
      · rintro ⟨hx, hs⟩
        let z : Πʳ i, [X i, O i]_[𝓟 ((s : Set I)ᶜ)] :=
          ⟨x.1, Filter.eventually_principal.mpr fun i hi => hs i hi⟩
        have h4 : z ∈ RestrictedProduct.inclusion X O (hom_qso_stage_le s) ⁻¹' W := hx
        rw [← hVW] at h4
        exact ⟨h4, hs⟩
  · letI : MeasurableSpace (Πʳ i, [X i, O i]) := borel _
    haveI : BorelSpace (Πʳ i, [X i, O i]) := ⟨rfl⟩
    exact measurable_iff_comap_le.mp RestrictedProduct.continuous_coe.measurable

end Restricted

/-! ### Adelic points over a number field -/

section Adeles

open NumberField IsDedekindDomain Filter Set
open scoped RestrictedProduct

variable (F : Type u) [Field F] [NumberField F]

/-- The adele ring of F, as in Mathlib. -/
abbrev HomQsoAdele : Type u := AdeleRing (𝓞 F) F

/-- The component of an adele at a place. -/
def homQsoEv : ∀ v, HomQsoAdele F →+* HomOhcCompletion F v
  | .inl w => (Pi.evalRingHom (fun w : InfinitePlace F => w.Completion) w).comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
  | .inr w => (RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum (𝓞 F) =>
      w.adicCompletion F) w).comp (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

/-- The components of a principal adele are the embeddings of F. -/
theorem hom_qso_ev_principal (v) :
    (homQsoEv F v).comp (algebraMap F (HomQsoAdele F)) = (homOhcNumberField F).emb v := by
  rcases v with w | w <;> rfl

theorem hom_qso_abs_finite (w : HeightOneSpectrum (𝓞 F)) (x : w.adicCompletion F) :
    (homOhcNumberField F).abs (.inr w) x ≤ 1 ↔ x ∈ w.adicCompletionIntegers F :=
  Valued.toNormedField.norm_le_one_iff

theorem hom_qso_adele_ext {x y : HomQsoAdele F} (h : ∀ v, homQsoEv F v x = homQsoEv F v y) :
    x = y :=
  Prod.ext (funext fun w => h (.inl w)) (Subtype.ext (funext fun w => h (.inr w)))

/-- An adele is integral at almost all places. -/
theorem hom_qso_adele_integral (x : HomQsoAdele F) :
    ∀ᶠ v in cofinite, (homOhcNumberField F).abs v (homQsoEv F v x) ≤ 1 := by
  have h1 := Filter.eventually_cofinite.mp x.2.2
  refine Filter.eventually_cofinite.mpr
    (((finite_range Sum.inl).union (h1.image Sum.inr)).subset ?_)
  rintro (w | w) hv
  · exact Or.inl ⟨w, rfl⟩
  · exact Or.inr ⟨w, fun h => hv ((hom_qso_abs_finite F w _).mpr h), rfl⟩

/-- A family that is integral at almost all places is an adele. -/
def homQsoMkAdele (y : ∀ v, HomOhcCompletion F v)
    (hy : ∀ᶠ v in cofinite, (homOhcNumberField F).abs v (y v) ≤ 1) : HomQsoAdele F :=
  (fun w => y (.inl w), ⟨fun w => y (.inr w), by
    refine Filter.eventually_cofinite.mpr (((Filter.eventually_cofinite.mp hy).preimage
      Sum.inr_injective.injOn).subset fun w hw h => hw ((hom_qso_abs_finite F w _).mp h))⟩)

theorem hom_qso_mk_ev (y : ∀ v, HomOhcCompletion F v) (hy) (v) :
    homQsoEv F v (homQsoMkAdele F y hy) = y v := by
  rcases v with w | w <;> rfl

/-- **Adelic points.** The matrices of trace one and determinant zero over the ring 𝔸_F are the
restricted product `HomOhcAdelicQuadric` of #60. -/
def homQsoAdelePts : HomQsoPt (HomQsoAdele F) ≃ HomOhcAdelicQuadric (homOhcNumberField F) where
  toFun M := ⟨fun v => homQsoPtMap (homQsoEv F v) M,
    eventually_all.mpr fun i => eventually_all.mpr fun j => hom_qso_adele_integral F (M.1 i j)⟩
  invFun y := ⟨Matrix.of fun i j => homQsoMkAdele F (fun v => (y.1 v).1 i j)
      (y.2.mono fun v h => h i j), by
    refine hom_qso_adele_ext F fun v => ?_
    rw [trace_fin_two, map_add, map_one]
    simp only [of_apply, hom_qso_mk_ev]
    exact (hom_qso_pt_eqs (R := HomOhcCompletion F v) (y.1 v)).1, by
    refine hom_qso_adele_ext F fun v => ?_
    rw [det_fin_two, map_sub, map_mul, map_mul, map_zero]
    simp only [of_apply, hom_qso_mk_ev]
    exact sub_eq_zero.mpr (hom_qso_pt_eqs (R := HomOhcCompletion F v) (y.1 v)).2⟩
  left_inv M := hom_qso_pt_ext fun i j => hom_qso_adele_ext F fun v =>
    hom_qso_mk_ev F (fun v => homQsoEv F v (M.1 i j)) (hom_qso_adele_integral F (M.1 i j)) v
  right_inv y := Subtype.ext (funext fun v => hom_qso_pt_ext (R := HomOhcCompletion F v)
    fun i j => hom_qso_mk_ev F (fun v => (y.1 v).1 i j) (y.2.mono fun v h => h i j) v)

theorem hom_qso_adele_pts_val (M : HomQsoPt (HomQsoAdele F)) (v) :
    (homQsoAdelePts F M).1 v = homQsoPtMap (homQsoEv F v) M := rfl

/-- SL₂ of the ring 𝔸_F is the group `homOhcAdelicGroup` of #60. -/
def homQsoAdeleGroup :
    SpecialLinearGroup (Fin 2) (HomQsoAdele F) ≃* homOhcAdelicGroup (homOhcNumberField F) :=
  MulEquiv.ofBijective ((Pi.monoidHom fun v => SpecialLinearGroup.map (homQsoEv F v)).codRestrict
    (homOhcAdelicGroup (homOhcNumberField F)) fun g =>
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        hom_qso_adele_integral F (g.1 i j)) (by
    constructor
    · intro g h e
      refine Subtype.ext (Matrix.ext fun i j => hom_qso_adele_ext F fun v => ?_)
      exact congrFun (congrFun (congrArg (fun z => (z.1 v).1) e) i) j
    · intro y
      have hy (i j : Fin 2) : ∀ᶠ v in cofinite,
          (homOhcNumberField F).abs v ((y.1 v).1 i j) ≤ 1 :=
        (show ∀ᶠ v in cofinite, HomOhcIntegral ((homOhcNumberField F).abs v) (y.1 v).1 from
          y.2).mono fun v h => h i j
      refine ⟨⟨Matrix.of fun i j => homQsoMkAdele F (fun v => (y.1 v).1 i j) (hy i j), ?_⟩, ?_⟩
      · refine hom_qso_adele_ext F fun v => ?_
        rw [det_fin_two, map_sub, map_mul, map_mul, map_one]
        simp only [of_apply, hom_qso_mk_ev]
        exact (det_fin_two _).symm.trans (y.1 v).2
      · exact Subtype.ext (funext fun v => Subtype.ext (Matrix.ext fun i j =>
          hom_qso_mk_ev F (fun v => (y.1 v).1 i j) (hy i j) v)))

theorem hom_qso_adele_group_val (g : SpecialLinearGroup (Fin 2) (HomQsoAdele F)) (v) :
    (homQsoAdeleGroup F g).1 v = SpecialLinearGroup.map (homQsoEv F v) g := rfl

/-- The identifications respect the right action. -/
theorem hom_qso_adele_act (M : HomQsoPt (HomQsoAdele F))
    (g : SpecialLinearGroup (Fin 2) (HomQsoAdele F)) :
    homQsoAdelePts F (M <• g) = homQsoAdelePts F M <• homQsoAdeleGroup F g :=
  Subtype.ext (funext fun v => hom_qso_map_act (homQsoEv F v) M g)

/-- The identification sends a rational point to its diagonal image. -/
theorem hom_qso_adele_diag (M : HomOhcQuadric F) :
    homQsoAdelePts F (homQsoPtMap (algebraMap F (HomQsoAdele F)) M) =
      homQohDiag (homOhcNumberField F) M := by
  refine Subtype.ext (funext fun v => ?_)
  rw [hom_qso_adele_pts_val, ← hom_qso_pt_map_map, hom_qso_ev_principal]
  rfl

/-- **U(𝔸_F).** The morphisms Spec 𝔸_F → U over F are the points of `HomOhcAdelicQuadric`. -/
def homQsoAdelicPts : {p : Spec (.of (HomQsoAdele F)) ⟶ (homQsoU F).toScheme //
    p ≫ homQsoUStr F = Spec.map (CommRingCat.ofHom (algebraMap F (HomQsoAdele F)))} ≃
      HomOhcAdelicQuadric (homOhcNumberField F) :=
  (homQsoUPts (algebraMap F (HomQsoAdele F))).symm.trans (homQsoAdelePts F)

/-- The component at v of an adelic point of U is its restriction to Spec F_v. -/
theorem hom_qso_adelic_component (p) (v) :
    Spec.map (CommRingCat.ofHom (homQsoEv F v)) ≫ p.1 =
      (homQsoFieldPts ((homOhcNumberField F).emb v) ((homQsoAdelicPts F p).1 v)).1 := by
  obtain ⟨M, rfl⟩ := (homQsoUPts (algebraMap F (HomQsoAdele F))).surjective p
  have h1 : homQsoAdelicPts F (homQsoUPts (algebraMap F (HomQsoAdele F)) M) =
      homQsoAdelePts F M := by
    rw [homQsoAdelicPts, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [h1, hom_qso_upts_map, hom_qso_ev_principal]
  rfl

/-- The ring map 𝓞_F → 𝒪_w. -/
def homQsoIntMap (w : HeightOneSpectrum (𝓞 F)) :
    𝓞 F →+* (w.adicCompletionIntegers F).toSubring :=
  ((FinitePlace.embedding w).comp (algebraMap (𝓞 F) F)).codRestrict _ fun x =>
    (algebraMap (𝓞 F) (w.adicCompletionIntegers F) x).2

/-- **Local integral points.** At a finite place w a point of U(F_w) is integral in the sense of #60
if and only if it extends to an 𝒪_w-point of the model Spec 𝓞_F[x, y, z, w]/(x + w − 1, xw − yz). -/
theorem hom_qso_integral_place (w : HeightOneSpectrum (𝓞 F))
    (M : HomOhcQuadric (HomOhcCompletion F (.inr w))) :
    (∃ p : Spec (.of (w.adicCompletionIntegers F).toSubring) ⟶ homQsoV (𝓞 F),
      p ≫ homQsoStr (𝓞 F) (HomQsoA (𝓞 F)) = Spec.map (CommRingCat.ofHom (homQsoIntMap F w)) ∧
      Spec.map (CommRingCat.ofHom (w.adicCompletionIntegers F).toSubring.subtype) ≫ p =
        (homQsoUPts (k := F) (R := w.adicCompletion F) (FinitePlace.embedding w) M).1 ≫
          homQsoToModel (algebraMap (𝓞 F) F)) ↔
      HomOhcIntegral ((homOhcNumberField F).abs (.inr w)) M.1 :=
  (hom_qso_integral (algebraMap (𝓞 F) F) (FinitePlace.embedding w)
    (w.adicCompletionIntegers F).toSubring (homQsoIntMap F w) rfl
    (show HomQsoPt (w.adicCompletion F) from M)).trans
      (forall₂_congr fun i j => (hom_qso_abs_finite F w (M.1 i j)).symm)

/-! ### The Borel structure of U(𝔸_F) -/

/-- The topology on the matrices of trace one and determinant zero over a topological ring, from the
entries: it is induced by the inclusion in R⁴. -/
def homQsoTop (R : Type*) [CommRing R] [TopologicalSpace R] : TopologicalSpace (HomQsoPt R) :=
  .induced Subtype.val inferInstance

instance homQsoSecondLocal (v) : SecondCountableTopology (HomOhcCompletion F v) := inferInstance

/-- The ring 𝔸_F is second countable. -/
theorem hom_qso_adele_second : SecondCountableTopology (HomQsoAdele F) := by
  haveI : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  haveI (w : InfinitePlace F) : SecondCountableTopology w.Completion := homQsoSecondLocal F (.inl w)
  haveI (w : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (w.adicCompletion F) :=
    homQsoSecondLocal F (.inr w)
  haveI : SecondCountableTopology (InfiniteAdeleRing F) :=
    inferInstanceAs (SecondCountableTopology (∀ w : InfinitePlace F, w.Completion))
  haveI : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) :=
    hom_qso_restricted_second fun w => Valued.valuationSubring_isOpen _
  exact inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

omit [NumberField F] [∀ v, MeasurableSpace (HomOhcCompletion F v)]
  [∀ v, BorelSpace (HomOhcCompletion F v)] in
theorem hom_qso_ev_continuous [NumberField F] (v) : Continuous (homQsoEv F v) := by
  rcases v with w | w
  · exact (continuous_apply w).comp continuous_fst
  · exact (continuous_apply w).comp (RestrictedProduct.continuous_coe.comp continuous_snd)

/-- The Borel σ-algebra of 𝔸_F is generated by the components. -/
theorem hom_qso_adele_borel :
    borel (HomQsoAdele F) =
      MeasurableSpace.comap (fun x v => homQsoEv F v x) MeasurableSpace.pi := by
  haveI : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  letI (w : InfinitePlace F) : MeasurableSpace w.Completion :=
    inferInstanceAs (MeasurableSpace (HomOhcCompletion F (.inl w)))
  haveI (w : InfinitePlace F) : BorelSpace w.Completion :=
    inferInstanceAs (BorelSpace (HomOhcCompletion F (.inl w)))
  letI (w : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (w.adicCompletion F) :=
    inferInstanceAs (MeasurableSpace (HomOhcCompletion F (.inr w)))
  haveI (w : HeightOneSpectrum (𝓞 F)) : BorelSpace (w.adicCompletion F) :=
    inferInstanceAs (BorelSpace (HomOhcCompletion F (.inr w)))
  haveI (w : InfinitePlace F) : SecondCountableTopology w.Completion := homQsoSecondLocal F (.inl w)
  haveI (w : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (w.adicCompletion F) :=
    homQsoSecondLocal F (.inr w)
  have hfin := hom_qso_restricted_borel (X := fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
    (O := fun w => (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
    fun w => Valued.valuationSubring_isOpen _
  haveI : SecondCountableTopology (InfiniteAdeleRing F) :=
    inferInstanceAs (SecondCountableTopology (∀ w : InfinitePlace F, w.Completion))
  letI : MeasurableSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (MeasurableSpace (∀ w : InfinitePlace F, w.Completion))
  haveI : BorelSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (BorelSpace (∀ w : InfinitePlace F, w.Completion))
  letI : MeasurableSpace (FiniteAdeleRing (𝓞 F) F) := borel _
  haveI : BorelSpace (FiniteAdeleRing (𝓞 F) F) := ⟨rfl⟩
  have hev (v) : @Measurable _ _
      (MeasurableSpace.comap (fun x v => homQsoEv F v x) MeasurableSpace.pi) _ (homQsoEv F v) :=
    (measurable_pi_apply v).comp (comap_measurable fun x v => homQsoEv F v x)
  apply le_antisymm
  · have h1 : borel (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) = Prod.instMeasurableSpace :=
      BorelSpace.measurable_eq.symm
    refine h1.trans_le (sup_le ?_ ?_)
    · rw [← measurable_iff_comap_le]
      exact @measurable_pi_lambda _ _ _ (_) _ _ fun w => hev (.inl w)
    · show MeasurableSpace.comap Prod.snd (borel (FiniteAdeleRing (𝓞 F) F)) ≤ _
      rw [hfin, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
      exact @measurable_pi_lambda _ _ _ (_) _ _ fun w => hev (.inr w)
  · rw [← measurable_iff_comap_le]
    letI : MeasurableSpace (HomQsoAdele F) := borel _
    haveI : BorelSpace (HomQsoAdele F) := ⟨rfl⟩
    exact measurable_pi_lambda _ fun v => (hom_qso_ev_continuous F v).measurable

/-- At each place the σ-algebra of #51 on U(F_v) is the Borel σ-algebra of the topology of the
entries. -/
theorem hom_qso_local_borel (v) :
    @borel (HomQsoPt (HomOhcCompletion F v)) (homQsoTop _) =
      homRmjQuadricMeasurable (K := HomOhcCompletion F v) := by
  have h1 : borel (Fin 2 → Fin 2 → HomOhcCompletion F v) = MeasurableSpace.pi :=
    BorelSpace.measurable_eq.symm
  exact borel_comap.trans (congrArg (MeasurableSpace.comap Subtype.val) h1)

/-- **The Borel structure.** The Borel σ-algebra of U(𝔸_F), for the topology of the matrix entries
in the adele ring, is the σ-algebra of `HomOhcAdelicQuadric` used for the measures in #51. -/
theorem hom_qso_adelic_borel :
    @borel (HomQsoPt (HomQsoAdele F)) (homQsoTop _) =
      (homRmjAdelicMeasurable (homOhcNumberField F)).comap (homQsoAdelePts F) := by
  haveI := hom_qso_adele_second F
  letI mA : MeasurableSpace (HomQsoAdele F) := borel _
  haveI : BorelSpace (HomQsoAdele F) := ⟨rfl⟩
  have h1 : borel (Fin 2 → Fin 2 → HomQsoAdele F) = MeasurableSpace.pi :=
    BorelSpace.measurable_eq.symm
  have h2 : @borel (HomQsoPt (HomQsoAdele F)) (homQsoTop _) =
      ⨆ i : Fin 2, ⨆ j : Fin 2, ⨆ v, MeasurableSpace.comap
        (fun M : HomQsoPt (HomQsoAdele F) => homQsoEv F v (M.1 i j)) inferInstance := by
    refine borel_comap.trans ((congrArg (MeasurableSpace.comap Subtype.val) h1).trans ?_)
    have h3 : mA = _ := hom_qso_adele_borel F
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_congr fun i => iSup_congr fun j => ?_
    rw [h3]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  have h4 : (homRmjAdelicMeasurable (homOhcNumberField F)).comap (homQsoAdelePts F) =
      ⨆ v, ⨆ i : Fin 2, ⨆ j : Fin 2, MeasurableSpace.comap
        (fun M : HomQsoPt (HomQsoAdele F) => homQsoEv F v (M.1 i j)) inferInstance := by
    show MeasurableSpace.comap _ (MeasurableSpace.comap Subtype.val
      (⨆ v, MeasurableSpace.comap _ (MeasurableSpace.comap _
        (⨆ i, MeasurableSpace.comap _ (⨆ j, MeasurableSpace.comap _ _))))) = _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  rw [h2, h4]
  exact (iSup_congr fun i => iSup_comm).trans iSup_comm

end Adeles

end

end Manin
