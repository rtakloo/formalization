import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concrete matrix pairing and finite residue calculations for the local
boundary argument of Corollary 37.1. The actual DVR orbit classification,
boundary geometry, and measure comparison remain separate obligations. -/

namespace Manin

section MatrixModel

variable {n : ℕ} {k : Type*} [CommRing k]

/-- The equation defining the affine block-embedding model `U`. -/
def stiefelPairing (x y : Fin n → k) : k := y ⬝ᵥ x

def stiefelOpen (x y : Fin n → k) : Prop := stiefelPairing x y = 1

/-- The right action `(x,y)·g = (g⁻¹x, yg)` preserves the pairing whenever
`h` is a right inverse of `g`. This is an actual matrix identity. -/
theorem stiefel_pairing_action (x y : Fin n → k)
    (g h : Matrix (Fin n) (Fin n) k) (hgh : g * h = 1) :
    stiefelPairing (Matrix.mulVec h x) (Matrix.vecMul y g) = stiefelPairing x y := by
  simp only [stiefelPairing, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hgh, Matrix.vecMul_one]

theorem stiefel_open_action (x y : Fin n → k)
    (g h : Matrix (Fin n) (Fin n) k) (hgh : g * h = 1)
    (hxy : stiefelOpen x y) :
    stiefelOpen (Matrix.mulVec h x) (Matrix.vecMul y g) := by
  rw [stiefelOpen, stiefel_pairing_action x y g h hgh]
  exact hxy

/-- On the diagonal torus the two color equations have the end-coordinate
characters. -/
theorem stiefel_diagonal_end_weights {m : ℕ} (x y d e : Fin (m + 1) → k)
    (hde : ∀ i, d i * e i = 1) :
    (Matrix.mulVec (Matrix.diagonal e) x) (Fin.last m) =
      e (Fin.last m) * x (Fin.last m) ∧
    (Matrix.vecMul y (Matrix.diagonal d)) 0 = y 0 * d 0 ∧
    stiefelPairing (Matrix.mulVec (Matrix.diagonal e) x)
      (Matrix.vecMul y (Matrix.diagonal d)) = stiefelPairing x y := by
  constructor
  · exact Matrix.mulVec_diagonal e x (Fin.last m)
  constructor
  · exact Matrix.vecMul_diagonal y d 0
  · have hmat : Matrix.diagonal d * Matrix.diagonal e =
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simpa using hde i
      · simp [hij]
    exact stiefel_pairing_action x y (Matrix.diagonal d)
      (Matrix.diagonal e) hmat

/-- The first row coordinate transforms by the first diagonal entry for any
upper-triangular matrix, including its unipotent part. -/
theorem stiefel_upper_row_first {m : ℕ}
    (y : Fin (m + 3) → k) (g : Matrix (Fin (m + 3)) (Fin (m + 3)) k)
    (hg : g.BlockTriangular id) :
    (Matrix.vecMul y g) 0 = y 0 * g 0 0 := by
  classical
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single 0]
  · intro i _ hne
    have hi : (0 : Fin (m + 3)) < i := Fin.pos_iff_ne_zero.mpr hne
    have hz : g i 0 = 0 := hg hi
    simp [hz]
  · simp

/-- The last column coordinate transforms by the last diagonal entry for any
upper-triangular matrix. -/
theorem stiefel_upper_column_last {m : ℕ}
    (x : Fin (m + 3) → k) (h : Matrix (Fin (m + 3)) (Fin (m + 3)) k)
    (hh : h.BlockTriangular id) :
    (Matrix.mulVec h x) (Fin.last (m + 2)) =
      h (Fin.last (m + 2)) (Fin.last (m + 2)) * x (Fin.last (m + 2)) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (Fin.last (m + 2))]
  · intro i _ hne
    have hi : i < Fin.last (m + 2) := Fin.lt_last_iff_ne_last.mpr hne
    have hz : h (Fin.last (m + 2)) i = 0 := hh hi
    simp [hz]
  · simp

/-- An invertible upper-triangular matrix preserves the Stiefel pairing and
scales the two end coordinates by the stated diagonal entries. This remains a
matrix-model statement, without identifying the manuscript's Borel action. -/
theorem stiefel_upper_action_end_weights {m : ℕ}
    (x y : Fin (m + 3) → k)
    (g : Matrix (Fin (m + 3)) (Fin (m + 3)) k) [Invertible g]
    (hg : g.BlockTriangular id) :
    (Matrix.mulVec g⁻¹ x) (Fin.last (m + 2)) =
        g⁻¹ (Fin.last (m + 2)) (Fin.last (m + 2)) * x (Fin.last (m + 2)) ∧
      (Matrix.vecMul y g) 0 = y 0 * g 0 0 ∧
      stiefelPairing (Matrix.mulVec g⁻¹ x) (Matrix.vecMul y g) =
        stiefelPairing x y := by
  exact ⟨stiefel_upper_column_last x g⁻¹
      (Matrix.blockTriangular_inv_of_blockTriangular hg),
    stiefel_upper_row_first y g hg,
    stiefel_pairing_action x y g g⁻¹ (Matrix.mul_inv_of_invertible g)⟩

/-- Over a field, the last diagonal entry of the inverse has the expected
inverse character. -/
theorem stiefel_upper_inverse_last {m : ℕ} {F : Type*} [Field F]
    (g : Matrix (Fin (m + 3)) (Fin (m + 3)) F) [Invertible g]
    (hg : g.BlockTriangular id) :
    g⁻¹ (Fin.last (m + 2)) (Fin.last (m + 2)) =
      (g (Fin.last (m + 2)) (Fin.last (m + 2)))⁻¹ := by
  let j : Fin (m + 3) := Fin.last (m + 2)
  have h := congrArg (fun M : Matrix (Fin (m + 3)) (Fin (m + 3)) F => M j j)
    (Matrix.mul_inv_of_invertible g)
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [Finset.sum_eq_single j] at h
  · exact (inv_eq_of_mul_eq_one_right h).symm
  · intro i _ hne
    have hi : i < j := Fin.lt_last_iff_ne_last.mpr hne
    have hz : g j i = 0 := hg hi
    simp [hz]
  · simp

/-- Every diagonal character of an invertible upper-triangular matrix is
nonzero. This is needed to pass from weight formulas to stable color loci. -/
theorem stiefel_upper_diagonal_ne_zero {m : ℕ} {F : Type*} [Field F]
    (g : Matrix (Fin (m + 3)) (Fin (m + 3)) F) [Invertible g]
    (hg : g.BlockTriangular id) (i : Fin (m + 3)) : g i i ≠ 0 := by
  have hdet : g.det ≠ 0 := (Matrix.isUnit_det_of_invertible g).ne_zero
  rw [Matrix.det_of_upperTriangular hg] at hdet
  exact (Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)

/-- The two end-coordinate zero loci are stable under the concrete
upper-triangular action on the Stiefel matrix model. Their identification
with geometric colors on a compactification is still separate. -/
theorem stiefel_upper_color_zero_loci {m : ℕ} {F : Type*} [Field F]
    (x y : Fin (m + 3) → F)
    (g : Matrix (Fin (m + 3)) (Fin (m + 3)) F) [Invertible g]
    (hg : g.BlockTriangular id) :
    ((Matrix.mulVec g⁻¹ x) (Fin.last (m + 2)) = 0 ↔ x (Fin.last (m + 2)) = 0) ∧
      ((Matrix.vecMul y g) 0 = 0 ↔ y 0 = 0) := by
  have he := stiefel_upper_action_end_weights x y g hg
  have hn := stiefel_upper_diagonal_ne_zero g hg (Fin.last (m + 2))
  have h0 := stiefel_upper_diagonal_ne_zero g hg 0
  constructor
  · rw [he.1, stiefel_upper_inverse_last g hg]
    simp [hn]
  · rw [he.2.1]
    simp [h0]

end MatrixModel

section WeightLattice

/-- Coordinate characters at the two ends, written before quotienting by
the diagonal character of `SLₙ`. The last color uses the inverse character. -/
def stiefelFirstWeight (m : ℕ) : Fin (m + 3) → ℤ :=
  fun i => if i = 0 then 1 else 0

def stiefelLastWeight (m : ℕ) : Fin (m + 3) → ℤ :=
  fun i => if i = Fin.last (m + 2) then -1 else 0

def stiefelEndWeightSpan (m : ℕ) (w : Fin (m + 3) → ℤ) : Prop :=
  ∃ a b c : ℤ, ∀ i, w i =
    a * stiefelFirstWeight m i + b * stiefelLastWeight m i + c

private theorem stiefel_middle_ne_last (m : ℕ) :
    (1 : Fin (m + 3)) ≠ Fin.last (m + 2) := by
  intro h
  have hh := congrArg Fin.val h
  simp at hh

/-- The two end weights have no integral relation after quotienting by the
diagonal character. Evaluating at a middle coordinate first removes the
diagonal term, then the two end coordinates remove the color coefficients. -/
theorem stiefel_end_weights_independent_mod_diagonal (m : ℕ) (a b c : ℤ)
    (h : ∀ i : Fin (m + 3),
      a * stiefelFirstWeight m i + b * stiefelLastWeight m i + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc := h 1
  have ha := h 0
  have hb := h (Fin.last (m + 2))
  simp [stiefelFirstWeight, stiefelLastWeight,
    stiefel_middle_ne_last] at hc
  simp [stiefelFirstWeight, stiefelLastWeight] at ha hb
  omega

/-- The end-weight span plus the diagonal character is saturated in the
integral coordinate lattice: if a nonzero multiple belongs, so does the
weight itself. This is the integral calculation behind saturation of the
two colors in `X*(T)=ℤⁿ/ℤ(1,…,1)`. -/
theorem stiefel_end_weight_span_saturated (m : ℕ)
    (w : Fin (m + 3) → ℤ) (k : ℤ) (hk : k ≠ 0)
    (hkw : stiefelEndWeightSpan m (fun i => k * w i)) :
    stiefelEndWeightSpan m w := by
  obtain ⟨a, b, c, habc⟩ := hkw
  have hc : k * w 1 = c := by
    simpa [stiefelFirstWeight, stiefelLastWeight,
      stiefel_middle_ne_last] using habc 1
  refine ⟨w 0 - w 1, w 1 - w (Fin.last (m + 2)), w 1, ?_⟩
  intro i
  by_cases hi0 : i = 0
  · subst i
    simp [stiefelFirstWeight, stiefelLastWeight]
  by_cases hil : i = Fin.last (m + 2)
  · subst i
    simp [stiefelFirstWeight, stiefelLastWeight]
  have hi : k * w i = c := by
    simpa [stiefelFirstWeight, stiefelLastWeight, hi0, hil] using habc i
  have hwi : w i = w 1 := mul_left_cancel₀ hk (hi.trans hc.symm)
  simp [stiefelFirstWeight, stiefelLastWeight, hi0, hil, hwi]

end WeightLattice

section ResidueModel

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- Primitive residue columns are exactly the nonzero vectors over the
residue field. -/
def stiefelPrimitiveResidues (n : ℕ) : Finset (Fin n → k) :=
  Finset.univ.erase 0

theorem stiefel_primitive_residue_count (n : ℕ) :
    (stiefelPrimitiveResidues (k := k) n).card =
      Fintype.card k ^ n - 1 := by
  simp [stiefelPrimitiveResidues, Finset.card_erase_of_mem, Fintype.card_fun]

theorem stiefel_primitive_residue_density (n : ℕ) :
    ((stiefelPrimitiveResidues (k := k) n).card : ℝ) /
      (Fintype.card k : ℝ) ^ n =
        1 - 1 / (Fintype.card k : ℝ) ^ n := by
  letI : Nonempty k := ⟨0⟩
  have hq : 0 < Fintype.card k := Fintype.card_pos
  have hpow : 1 ≤ Fintype.card k ^ n := Nat.one_le_pow n _ hq
  have hnat : (stiefelPrimitiveResidues (k := k) n).card + 1 =
      Fintype.card k ^ n := by
    rw [stiefel_primitive_residue_count]
    omega
  have hreal : ((stiefelPrimitiveResidues (k := k) n).card : ℝ) + 1 =
      (Fintype.card k : ℝ) ^ n := by exact_mod_cast hnat
  have hne : (Fintype.card k : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  linarith

/-- When the pairing residue vanishes, the remaining `n−1` row coordinates
must be primitive; when it is a unit they have no such condition. -/
def stiefelRemainingRowResidues (n : ℕ) (zeroPairingResidue : Bool) :
    Finset (Fin n → k) :=
  if zeroPairingResidue then stiefelPrimitiveResidues n else Finset.univ

theorem stiefel_remaining_row_count (n : ℕ) (zeroPairingResidue : Bool) :
    (stiefelRemainingRowResidues (k := k) n zeroPairingResidue).card =
      if zeroPairingResidue then Fintype.card k ^ n - 1
      else Fintype.card k ^ n := by
  cases zeroPairingResidue <;>
    simp [stiefelRemainingRowResidues, stiefel_primitive_residue_count,
      Fintype.card_fun]

/-- The primitive-column density and the conditional row density produce
the two factors in the manuscript. The ambient/residue scaling is separate. -/
theorem stiefel_residue_density (n m : ℕ) :
    ((stiefelPrimitiveResidues (k := k) n).card : ℝ) /
        (Fintype.card k : ℝ) ^ n *
      (if m = 0 then 1 else
        ((stiefelPrimitiveResidues (k := k) (n - 1)).card : ℝ) /
          (Fintype.card k : ℝ) ^ (n - 1)) =
      (1 - 1 / (Fintype.card k : ℝ) ^ n) *
        (if m = 0 then 1 else
          1 - 1 / (Fintype.card k : ℝ) ^ (n - 1)) := by
  rw [stiefel_primitive_residue_density]
  by_cases hm : m = 0
  · simp [hm]
  · rw [if_neg hm, if_neg hm, stiefel_primitive_residue_density]

/-- The normalized local factor, with the row-primitivity factor present
precisely when `m=r+s>0`. The power of `q` represents the ambient-volume and
residue scaling `q^{nm}q^{-m}`; identifying it with the invariant measure
requires the DVR Jacobian calculation. -/
noncomputable def stiefelLocalResidueFactor (n q m : ℕ) : ℝ :=
  (q : ℝ) ^ ((n - 1) * m) * (1 - 1 / (q : ℝ) ^ n) *
    (if m = 0 then 1 else 1 - 1 / (q : ℝ) ^ (n - 1))

theorem stiefel_residue_factor_from_counts (n m : ℕ) :
    (Fintype.card k : ℝ) ^ ((n - 1) * m) *
      (((stiefelPrimitiveResidues (k := k) n).card : ℝ) /
          (Fintype.card k : ℝ) ^ n *
        (if m = 0 then 1 else
          ((stiefelPrimitiveResidues (k := k) (n - 1)).card : ℝ) /
            (Fintype.card k : ℝ) ^ (n - 1))) =
      stiefelLocalResidueFactor n (Fintype.card k) m := by
  rw [stiefel_residue_density]
  simp [stiefelLocalResidueFactor, mul_assoc]

theorem stiefel_local_factor_zero (n q : ℕ) :
    stiefelLocalResidueFactor n q 0 = 1 - 1 / (q : ℝ) ^ n := by
  simp [stiefelLocalResidueFactor]

theorem stiefel_local_factor_positive (n q m : ℕ) (hm : 0 < m) :
    stiefelLocalResidueFactor n q m =
      (q : ℝ) ^ ((n - 1) * m) * (1 - 1 / (q : ℝ) ^ n) *
        (1 - 1 / (q : ℝ) ^ (n - 1)) := by
  simp [stiefelLocalResidueFactor, Nat.ne_of_gt hm]

/-- The valuation inequality used at a DVR point: if the pairing is a unit,
at least one summand has valuation at most zero. The actual nonarchimedean
valuation lemma supplying `hunit` remains an input. -/
theorem stiefel_orders_sum_nonnegative {n : ℕ}
    (vx vy : Fin n → ℤ) (r s : ℤ)
    (hx : ∀ i, -r ≤ vx i) (hy : ∀ i, -s ≤ vy i)
    (hunit : ∃ i, vx i + vy i ≤ 0) : 0 ≤ r + s := by
  obtain ⟨i, hi⟩ := hunit
  have hxi := hx i
  have hyi := hy i
  omega

/-- The coefficient predicted by comparison of the invariant local measure
with a transversal boundary arc. The comparison itself is not asserted. -/
def stiefelKappa (n : ℕ) (r s : ℤ) : ℤ :=
  1 + ((n : ℤ) - 1) * (r + s)

end ResidueModel

end Manin
