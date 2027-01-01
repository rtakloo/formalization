import Manin.UnitaryTuple
import Manin.IdealEuler
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! §20, Lemma 20.1 and the box construction (v1 lines 5777–5792 and
5830–5842), and §35, lines 7940–7941. The fixed cosets over the omitted
primes contribute a single background class. For the remaining contacts,
the local character law determines the coarse class from the narrow classes.

The application requires the finite abelian quotient, the Brauer realization
of its characters, the residue and Artin identifications on a common ray
modulus for each label, and the adelic product decomposition with trivial
contribution from the remaining integral cosets. The local law is required
only on the prime support of each chosen ideal. -/

namespace Manin

open NumberField
open scoped nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {Q : Type} [CommGroup Q] {X : Type}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰)

/-- The class tuple keeps the labels distinct even when their fields agree. -/
noncomputable def unitaryContactLabels (J : UnitaryTuple q) : UnitaryLabels q :=
  fun i ↦ narrowClass (J i)

/-- At each supported prime the chosen contact has the prescribed ray
character value. The choices may vary with the whole tuple and its cosets. -/
def UnitaryContactPhase (J : X → UnitaryTuple q) (localClass : X → ∀ i, PrimeAway (q i) → Q)
    (ψ : (Q →* ℂ) → ∀ i, NarrowClass (q i) →* ℂ) : Prop :=
  ∀ (χ : Q →* ℂ) (x : X) (i : ι) (P : PrimeAway (q i)),
    P ∈ (idealExponentEquiv (q i) (J x i)).support →
      χ (localClass x i P) = ψ χ i (narrowClass (primeToIdealOfPrime P))

/-- The class of the finite adelic representative is the product of the
fixed background and the individual contact classes. -/
def UnitaryContactProduct (J : X → UnitaryTuple q) (localClass : X → ∀ i, PrimeAway (q i) → Q)
    (b : Q) (c : X → Q) : Prop :=
  ∀ x, c x = b * ∏ i, (idealExponentEquiv (q i) (J x i)).prod (fun P n ↦ localClass x i P ^ n)

variable {q} {J : X → UnitaryTuple q} {localClass : X → ∀ i, PrimeAway (q i) → Q}
    {ψ : (Q →* ℂ) → ∀ i, NarrowClass (q i) →* ℂ} {b : Q} {c : X → Q}

/-- The character product in the box construction. The exponent of each
prime is one for the squarefree tuples of the paper. -/
theorem unitary_contact_class_eval (hphase : UnitaryContactPhase q J localClass ψ)
    (hprod : UnitaryContactProduct q J localClass b c) (χ : Q →* ℂ) (x : X) :
    χ (c x) = χ b * ∏ i, ψ χ i (unitaryContactLabels q (J x) i) := by
  rw [hprod x, map_mul, map_prod]
  refine congrArg (χ b * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [map_finsuppProd]
  change _ = ψ χ i (narrowClass (J x i))
  refine Eq.trans ?_ (idealMultiplicative_eq_prod
    (idealMultiplicative_comp narrowClass_multiplicative (ψ χ i)) (J x i)).symm
  apply Finsupp.prod_congr
  intro P hP
  rw [map_pow, hphase χ x i P hP]

variable [Finite Q]

private theorem contact_character_ext {u v : Q} (h : ∀ χ : Q →* ℂ, χ u = χ v) : u = v := by
  have e : Additive.ofMul (u * v⁻¹) = 0 := AddChar.forall_apply_eq_zero.mp fun χ ↦ by
    change χ.toMonoidHom (u * v⁻¹) = 1
    calc
      _ = χ.toMonoidHom u * χ.toMonoidHom v⁻¹ := map_mul _ _ _
      _ = χ.toMonoidHom v * χ.toMonoidHom v⁻¹ := congrArg (· * _) (h χ.toMonoidHom)
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact mul_inv_eq_one.mp (congrArg Additive.toMul e)

/-- Fixing the background cosets and the tuple of ray classes fixes the
coarse class of every choice of retained contact cosets. -/
theorem unitary_contact_class_eq (hphase : UnitaryContactPhase q J localClass ψ)
    (hprod : UnitaryContactProduct q J localClass b c) {x y : X}
    (h : unitaryContactLabels q (J x) = unitaryContactLabels q (J y)) : c x = c y := by
  apply contact_character_ext
  intro χ
  rw [unitary_contact_class_eval hphase hprod, unitary_contact_class_eval hphase hprod, h]

/-- The contact contribution factors through the tuple of narrow classes.
The factor takes value one at the principal tuple and is determined on
the realized labels. It can be extended by one elsewhere. -/
theorem unitary_contact_class_factor (hphase : UnitaryContactPhase q J localClass ψ)
    (hprod : UnitaryContactProduct q J localClass b c) :
    ∃ d : UnitaryLabels q → Q, d 1 = 1 ∧ ∀ x, c x = b * d (unitaryContactLabels q (J x)) := by
  let f := fun x ↦ unitaryContactLabels q (J x)
  let g := fun x ↦ b⁻¹ * c x
  have hg : Function.FactorsThrough g f := fun _ _ h ↦
    congrArg (b⁻¹ * ·) (unitary_contact_class_eq hphase hprod h)
  refine ⟨Function.extend f g (fun _ ↦ 1), ?_, fun x ↦ ?_⟩
  · by_cases h : ∃ x, f x = 1
    · obtain ⟨x, hx⟩ := h
      rw [← hx, hg.extend_apply]
      have hc : c x = b := contact_character_ext fun χ ↦ by
        rw [unitary_contact_class_eval hphase hprod, show unitaryContactLabels q (J x) = 1 from hx]
        simp
      exact (congrArg (b⁻¹ * ·) hc).trans (inv_mul_cancel b)
    · exact Function.extend_apply' _ _ _ h
  · change c x = b * Function.extend f g (fun _ ↦ 1) (f x)
    rw [hg.extend_apply]
    exact (mul_inv_cancel_left b (c x)).symm

/-- A single coarse class works for all norm boxes with the same ray labels,
including the subfamilies obtained by imposing squarefreeness. -/
theorem unitary_contact_class_box (hphase : UnitaryContactPhase q J localClass ψ)
    (hprod : UnitaryContactProduct q J localClass b c) (a : UnitaryLabels q) :
    ∃ u : Q, ∀ (I : ι → Set ℝ) (t : ι → ℝ) (x : X),
      J x ∈ unitaryBoxes q I a t → c x = u := by
  classical
  obtain ⟨d, _, hd⟩ := unitary_contact_class_factor hphase hprod
  refine ⟨b * d a, fun I t x hx ↦ ?_⟩
  rw [unitaryBoxes, Fintype.mem_piFinset] at hx
  have ha : unitaryContactLabels q (J x) = a := by
    funext i
    have hi := hx i
    rw [unitaryRayBox, Finset.mem_filter] at hi
    exact hi.2.1
  rw [hd x, ha]

end Manin
