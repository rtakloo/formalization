import Manin.UnitaryDyadicConvolution
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Provisional A206, §29 (v1 lines 6796–6817).

The quarter-average of two probability laws and their inverse images is a
symmetric probability. Its ordered square contains the `μ*ν` term with
coefficient `1/16` even when the finite group is noncommutative.
-/

namespace Manin

open Finset Real
open scoped Classical

variable {G : Type} [Group G] [Fintype G]

/-- Reflection through group inversion. -/
noncomputable def unitaryReflect (μ : G → ℝ) (g : G) : ℝ := μ g⁻¹

/-- The symmetric probability used in the two-factor flattening argument. -/
noncomputable def unitaryFourWayAverage (μ ν : G → ℝ) (g : G) : ℝ :=
  (μ g + ν g + unitaryReflect μ g + unitaryReflect ν g) / 4

omit [Fintype G] in
theorem unitary_four_way_nonneg (μ ν : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hν : ∀ g, 0 ≤ ν g) (g : G) :
    0 ≤ unitaryFourWayAverage μ ν g := by
  unfold unitaryFourWayAverage unitaryReflect
  have h1 := hμ g
  have h2 := hν g
  have h3 := hμ g⁻¹
  have h4 := hν g⁻¹
  positivity

omit [Fintype G] in
theorem unitary_four_way_symmetric (μ ν : G → ℝ) (g : G) :
    unitaryFourWayAverage μ ν g⁻¹ = unitaryFourWayAverage μ ν g := by
  simp [unitaryFourWayAverage, unitaryReflect]
  ring

theorem unitary_four_way_mass (μ ν : G → ℝ)
    (hμ : ∑ g, μ g = 1) (hν : ∑ g, ν g = 1) :
    ∑ g, unitaryFourWayAverage μ ν g = 1 := by
  have hreflect (f : G → ℝ) : ∑ g, unitaryReflect f g = ∑ g, f g := by
    simpa [unitaryReflect] using (Equiv.sum_comp (Equiv.inv G) f)
  simp only [unitaryFourWayAverage, ← sum_div, sum_add_distrib,
    hreflect, hμ, hν]
  norm_num

/-- Reduction commutes with reflection, with inversion on the residue group. -/
theorem unitary_reflect_residue_push
    {R : Type} [Group R] [Fintype R] [DecidableEq R]
    (red : G →* R) (μ : G → ℝ) (r : R) :
    unitaryResiduePush red (unitaryReflect μ) r =
      unitaryResiduePush red μ r⁻¹ := by
  classical
  simp only [unitaryResiduePush, sum_filter, unitaryReflect]
  calc
    (∑ g, if red g = r then μ g⁻¹ else 0) =
        ∑ g, if red g⁻¹ = r then μ g else 0 := by
          simpa using (Equiv.sum_comp (Equiv.inv G)
            (fun g => if red g⁻¹ = r then μ g else 0))
    _ = ∑ g, if red g = r⁻¹ then μ g else 0 := by
      apply sum_congr rfl
      intro g hg
      congr 1
      apply propext
      constructor
      · intro h
        have h' := congrArg Inv.inv h
        simpa [map_inv] using h'
      · intro h
        simp [map_inv, h]

/-- A common pointwise residue cap is preserved by the four-way average.
This uses the reflected pushforward identity at inverse residues. -/
theorem unitary_four_way_residue_cap
    {R : Type} [Group R] [Fintype R] [DecidableEq R]
    (red : G →* R) (μ ν : G → ℝ) (C : ℝ)
    (hμ : ∀ r, unitaryResiduePush red μ r ≤ C)
    (hν : ∀ r, unitaryResiduePush red ν r ≤ C) (r : R) :
    unitaryResiduePush red (unitaryFourWayAverage μ ν) r ≤ C := by
  have hformula : unitaryResiduePush red (unitaryFourWayAverage μ ν) r =
      (unitaryResiduePush red μ r + unitaryResiduePush red ν r +
        unitaryResiduePush red μ r⁻¹ + unitaryResiduePush red ν r⁻¹) / 4 := by
    calc
      _ = (unitaryResiduePush red μ r + unitaryResiduePush red ν r +
          unitaryResiduePush red (unitaryReflect μ) r +
          unitaryResiduePush red (unitaryReflect ν) r) / 4 := by
            simp only [unitaryResiduePush, unitaryFourWayAverage,
              ← sum_div, sum_add_distrib]
      _ = _ := by rw [unitary_reflect_residue_push red μ r,
        unitary_reflect_residue_push red ν r]
  rw [hformula]
  linarith [hμ r, hν r, hμ r⁻¹, hν r⁻¹]

/-- Symmetrization preserves all of Proposition 29.1's law conditions,
including the fixed reduction cap. -/
theorem UnitaryDyadicLaw.fourWay
    {R : Type} [Group R] [Fintype R] [DecidableEq R]
    {n : ℕ} {q : ℝ} {red : G →* R} {μ ν : G → ℝ}
    (hμ : UnitaryDyadicLaw n q red μ)
    (hν : UnitaryDyadicLaw n q red ν) :
    UnitaryDyadicLaw n q red (unitaryFourWayAverage μ ν) := by
  refine ⟨unitary_four_way_nonneg μ ν hμ.nonneg hν.nonneg,
    unitary_four_way_mass μ ν hμ.mass hν.mass, ?_⟩
  exact unitary_four_way_residue_cap red μ ν _ hμ.reduced hν.reduced

omit [Group G] in
private theorem unitary_counting_l2_mono (f g : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    unitaryCountingL2 f ≤ unitaryCountingL2 g := by
  unfold unitaryCountingL2
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro x hx
  nlinarith [hf x, hfg x]

/-- Counting Young inequality for a nonnegative right factor of mass one. -/
theorem unitary_counting_young_right (μ ν : G → ℝ)
    (hν : ∀ g, 0 ≤ ν g) (hνmass : ∑ g, ν g = 1) :
    unitaryCountingL2 (unitaryFiniteConvolution μ ν) ≤ unitaryCountingL2 μ := by
  have hshift (x : G) : ∑ g, ν (x⁻¹ * g) = 1 := by
    calc
      _ = ∑ g, ν g := Equiv.sum_comp (Equiv.mulLeft x⁻¹) ν
      _ = 1 := hνmass
  have hpoint (g : G) :
      (unitaryFiniteConvolution μ ν g) ^ 2 ≤
        ∑ x, ν (x⁻¹ * g) * μ x ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
      (fun x => √(ν (x⁻¹ * g)))
      (fun x => √(ν (x⁻¹ * g)) * μ x)
    simp_rw [mul_pow, Real.sq_sqrt (hν _)] at hcs
    have hm : ∑ x, ν (x⁻¹ * g) = 1 := by
      calc
        _ = ∑ x, ν (x * g) := Equiv.sum_comp (Equiv.inv G) (fun x => ν (x * g))
        _ = ∑ x, ν x := Equiv.sum_comp (Equiv.mulRight g) ν
        _ = 1 := hνmass
    simp only [unitaryFiniteConvolution]
    have hsqrt (x : G) : √(ν (x⁻¹ * g)) * (√(ν (x⁻¹ * g)) * μ x) =
        μ x * ν (x⁻¹ * g) := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hν _)]
      ring
    simp_rw [hsqrt] at hcs
    simpa [hm] using hcs
  unfold unitaryCountingL2
  apply Real.sqrt_le_sqrt
  calc
    (∑ g, unitaryFiniteConvolution μ ν g ^ 2) ≤
        ∑ g, ∑ x, ν (x⁻¹ * g) * μ x ^ 2 := sum_le_sum (fun g _ => hpoint g)
    _ = ∑ x, μ x ^ 2 := by
      rw [sum_comm]
      simp_rw [← sum_mul, hshift, one_mul]

omit [Fintype G] in
/-- The symmetric average retains a quarter of the left law pointwise. -/
theorem unitary_four_way_quarter_left (μ ν : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hν : ∀ g, 0 ≤ ν g) (g : G) :
    μ g / 4 ≤ unitaryFourWayAverage μ ν g := by
  unfold unitaryFourWayAverage unitaryReflect
  have := hμ g⁻¹
  have := hν g⁻¹
  have := hν g
  linarith

/-- First pointwise/Young lower bound of the symmetrization step. -/
theorem unitary_four_way_l2_lower (μ ν : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hν : ∀ g, 0 ≤ ν g)
    (hνmass : ∑ g, ν g = 1) :
    unitaryCountingL2 (unitaryFiniteConvolution μ ν) / 4 ≤
      unitaryCountingL2 (unitaryFourWayAverage μ ν) := by
  have h := unitary_counting_l2_mono (fun g => μ g / 4)
    (unitaryFourWayAverage μ ν) (fun g => div_nonneg (hμ g) (by norm_num))
      (unitary_four_way_quarter_left μ ν hμ hν)
  have hy := unitary_counting_young_right μ ν hν hνmass
  have hscale : unitaryCountingL2 (fun g => μ g / 4) = unitaryCountingL2 μ / 4 := by
    unfold unitaryCountingL2
    simp_rw [div_pow, ← sum_div]
    rw [Real.sqrt_div (sum_nonneg fun g _ => sq_nonneg _)]
    have hsqrt : √(16 : ℝ) = 4 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    simp only [show (4 : ℝ) ^ 2 = 16 by norm_num, hsqrt]
  rw [hscale] at h
  exact (div_le_div_of_nonneg_right hy (by norm_num)).trans h

/-- The ordered convolution `μ*ν` appears in `υ*υ` with coefficient
`1/16`. No commutativity of `G` is used. -/
theorem unitary_four_way_square_pointwise (μ ν : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hν : ∀ g, 0 ≤ ν g) (g : G) :
    unitaryFiniteConvolution μ ν g / 16 ≤
      unitaryFiniteConvolution (unitaryFourWayAverage μ ν)
        (unitaryFourWayAverage μ ν) g := by
  unfold unitaryFiniteConvolution
  rw [sum_div]
  apply sum_le_sum
  intro x hx
  have hleft := unitary_four_way_quarter_left μ ν hμ hν x
  have hright : ν (x⁻¹ * g) / 4 ≤ unitaryFourWayAverage μ ν (x⁻¹ * g) := by
    unfold unitaryFourWayAverage unitaryReflect
    have := hμ (x⁻¹ * g)
    have := hμ (x⁻¹ * g)⁻¹
    have := hν (x⁻¹ * g)⁻¹
    linarith
  have hmul := mul_le_mul hleft hright (div_nonneg (hν _) (by norm_num))
    (unitary_four_way_nonneg μ ν hμ hν x)
  nlinarith [hmul]

/-- Second counting-`L²` lower bound from the ordered pointwise term. -/
theorem unitary_four_way_square_l2_lower (μ ν : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hν : ∀ g, 0 ≤ ν g) :
    unitaryCountingL2 (unitaryFiniteConvolution μ ν) / 16 ≤
      unitaryCountingL2 (unitaryFiniteConvolution (unitaryFourWayAverage μ ν)
        (unitaryFourWayAverage μ ν)) := by
  have hc : ∀ g, 0 ≤ unitaryFiniteConvolution μ ν g := by
    intro g
    unfold unitaryFiniteConvolution
    exact sum_nonneg fun x _ => mul_nonneg (hμ x) (hν _)
  have h := unitary_counting_l2_mono
    (fun g => unitaryFiniteConvolution μ ν g / 16)
    (unitaryFiniteConvolution (unitaryFourWayAverage μ ν)
      (unitaryFourWayAverage μ ν))
    (fun g => div_nonneg (hc g) (by norm_num))
    (unitary_four_way_square_pointwise μ ν hμ hν)
  have hscale : unitaryCountingL2 (fun g => unitaryFiniteConvolution μ ν g / 16) =
      unitaryCountingL2 (unitaryFiniteConvolution μ ν) / 16 := by
    unfold unitaryCountingL2
    simp_rw [div_pow, ← sum_div]
    rw [Real.sqrt_div (sum_nonneg fun g _ => sq_nonneg _)]
    have hsqrt : √(256 : ℝ) = 16 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    simp only [show (16 : ℝ) ^ 2 = 256 by norm_num, hsqrt]
  rwa [hscale] at h

private theorem four_term_square_bound (a b c d : ℝ) :
    ((a + b + c + d) / 4) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 4 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- The four-way average is no larger in counting `L²` than the larger input.
Reflection preserves counting `L²`; the four-term square inequality supplies
the convexity step without a commutativity assumption on the group. -/
theorem unitary_four_way_l2_le_max (μ ν : G → ℝ) :
    unitaryCountingL2 (unitaryFourWayAverage μ ν) ≤
      max (unitaryCountingL2 μ) (unitaryCountingL2 ν) := by
  let A := ∑ g, μ g ^ 2
  let B := ∑ g, ν g ^ 2
  have hreflect (f : G → ℝ) :
      (∑ g, unitaryReflect f g ^ 2) = ∑ g, f g ^ 2 := by
    simpa [unitaryReflect] using
      (Equiv.sum_comp (Equiv.inv G) (fun g => f g ^ 2))
  have hsq : (∑ g, unitaryFourWayAverage μ ν g ^ 2) ≤ max A B := by
    calc
      _ ≤ ∑ g, (μ g ^ 2 + ν g ^ 2 +
          unitaryReflect μ g ^ 2 + unitaryReflect ν g ^ 2) / 4 := by
            apply sum_le_sum
            intro g hg
            exact four_term_square_bound _ _ _ _
      _ = (A + B + A + B) / 4 := by
        simp only [← sum_div, sum_add_distrib, hreflect, A, B]
      _ ≤ max A B := by
        have hA := le_max_left A B
        have hB := le_max_right A B
        linarith
  unfold unitaryCountingL2
  calc
    √(∑ g, unitaryFourWayAverage μ ν g ^ 2) ≤ √(max A B) :=
      Real.sqrt_le_sqrt hsq
    _ ≤ max (√A) (√B) := by
      rcases le_total A B with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _

/-- Failure of the pair contraction forces the exact symmetric-square
trigger needed by the Bourgain--Gamburd input, with `K = q^(2δ)`. -/
theorem unitary_four_way_bad_pair_trigger (μ ν : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hν : ∀ g, 0 ≤ ν g)
    (q δ : ℝ) (hq : 1 < q) (hδ : 0 < δ)
    (hlarge : 16 ≤ q ^ δ)
    (hbad : q ^ (-δ) * max (unitaryCountingL2 μ) (unitaryCountingL2 ν) <
      unitaryCountingL2 (unitaryFiniteConvolution μ ν)) :
    (q ^ (2 * δ))⁻¹ * unitaryCountingL2 (unitaryFourWayAverage μ ν) <
      unitaryCountingL2 (unitaryFiniteConvolution
        (unitaryFourWayAverage μ ν) (unitaryFourWayAverage μ ν)) := by
  let r := q ^ (-δ)
  let s := (q ^ (2 * δ))⁻¹
  have hqdelta : 1 < q ^ δ := Real.one_lt_rpow hq hδ
  have hr : 0 < r := by
    dsimp [r]
    rw [Real.rpow_neg (by linarith : 0 ≤ q)]
    exact inv_pos.mpr (zero_lt_one.trans hqdelta)
  have hqs : q ^ δ * r = 1 := by
    dsimp [r]
    rw [← Real.rpow_add (by linarith : 0 < q)]
    simp
  have hs : s = r * r := by
    dsimp [s, r]
    rw [← Real.rpow_neg (by linarith : 0 ≤ q),
      show -(2 * δ) = -δ + -δ by ring,
      Real.rpow_add (by linarith : 0 < q)]
  have hthreshold : 16 * s ≤ r := by
    rw [hs]
    have hnonneg := mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg r)
    nlinarith [hqs]
  have hu := unitary_four_way_l2_le_max μ ν
  have hw := unitary_four_way_square_l2_lower μ ν hμ hν
  have hunonneg : 0 ≤ unitaryCountingL2 (unitaryFourWayAverage μ ν) :=
    Real.sqrt_nonneg _
  have hlow : s * unitaryCountingL2 (unitaryFourWayAverage μ ν) ≤
      r * unitaryCountingL2 (unitaryFourWayAverage μ ν) / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hthreshold) hunonneg]
  have hbad' : r * unitaryCountingL2 (unitaryFourWayAverage μ ν) <
      unitaryCountingL2 (unitaryFiniteConvolution μ ν) :=
    (mul_le_mul_of_nonneg_left hu hr.le).trans_lt hbad
  change s * unitaryCountingL2 (unitaryFourWayAverage μ ν) < _
  linarith

end Manin
