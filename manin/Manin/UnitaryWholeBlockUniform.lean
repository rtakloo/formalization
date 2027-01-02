import Manin.UnitaryWholeWedgeLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.NumberTheory.NumberField.House

/-! Provisional A178. arXiv:2612.37749v1, §28, lines 6540–6544, 6606–6611,
6653–6660 and 6675–6686. Integral matrix multiples of the adjoint action
form a nested generator chain. The two cleared insertions bound each ratio.
For the local norm test a fixed integer clears the inverse insertion wedge
away from the selected place. Positive scalar order supplies integrality at
that place. The archimedean bound on the cleared wedge is a separate input.

The generator bounds supply the coordinate hypotheses of A176. The local
norm test is separate from A174, whose local model still requires clearing
the full matrix and separating its factorial bound from the selected prime. -/

namespace Manin

open Module NumberField Real Submodule

variable {F M ι G : Type*} [Field F] [NumberField F] [AddCommGroup M] [Module F M]
  [Fintype ι] [DecidableEq ι] [Group G]

/-- Integrality and the house bound are imposed on each entry in the fixed basis. -/
def UnitaryWholeMatrixBound (e : Basis ι F M) (x : End F M) (H : ℝ) : Prop :=
  ∀ i j, ∃ a : 𝓞 F, (a : F) = LinearMap.toMatrix e e x i j ∧ house (a : F) ≤ H

/-- The matrix-unit basis identifies the bounds on adjoint matrix entries
with the coordinate bounds used for the exterior generator tuple. -/
noncomputable def unitaryWholeEndBasis (e : Basis ι F M) : Basis (ι × ι) F (End F M) :=
  (Matrix.stdBasis F ι ι).map (LinearMap.toMatrix e e).symm

omit [NumberField F] in
theorem unitary_whole_end_basis_repr (e : Basis ι F M) (x : End F M) (i j : ι) :
    (unitaryWholeEndBasis e).repr x (i, j) = LinearMap.toMatrix e e x i j := by
  change (Matrix.stdBasis F ι ι).repr (LinearMap.toMatrix e e x) (i, j) = _
  rw [Matrix.stdBasis]
  change ((Pi.basis fun _ : ι ↦ Pi.basisFun F ι).reindex (Equiv.sigmaEquivProd _ _)).repr
    ((Matrix.ofLinearEquiv F).symm (LinearMap.toMatrix e e x)) (i, j) = _
  rw [Basis.repr_reindex_apply, Pi.basis_repr, Pi.basisFun_repr]
  rfl

/-- Matrix multiplication costs one sum over the fixed basis. -/
theorem unitary_whole_matrix_bound_mul (e : Basis ι F M) {x y : End F M} {H P : ℝ}
    (hx : UnitaryWholeMatrixBound e x H) (hy : UnitaryWholeMatrixBound e y P) :
    UnitaryWholeMatrixBound e (x * y) ((Fintype.card ι : ℝ) * H * P) := by
  choose a ha hH using hx
  choose b hb hP using hy
  intro i j
  refine ⟨∑ k, a i k * b k j, ?_, ?_⟩
  · change algebraMap (𝓞 F) F _ = _
    rw [map_sum, LinearMap.toMatrix_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (ha i k) (hb k j)
  · change house (algebraMap (𝓞 F) F _) ≤ _
    rw [map_sum]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc
      _ ≤ ∑ _k : ι, H * P := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [map_mul]
        exact (house_mul_le _ _).trans
          (mul_le_mul (hH i k) (hP k j) (house_nonneg _) ((house_nonneg _).trans (hH i k)))
      _ = _ := by simp [mul_assoc]

/-- The scalar clearing an insertion ratio is the product of the two
clearing scalars, with the inverse of the representative on the left. -/
theorem unitary_whole_ratio_matrix_bound (e : Basis ι F M)
    (Ad : G →* (End F M)ˣ) (h₀ h : G) {H P : ℝ}
    (hleft : ∃ a : F, a ≠ 0 ∧ UnitaryWholeMatrixBound e (a • (Ad h₀⁻¹).val) H)
    (hright : ∃ b : F, b ≠ 0 ∧ UnitaryWholeMatrixBound e (b • (Ad h).val) P) :
    ∃ c : F, c ≠ 0 ∧ UnitaryWholeMatrixBound e (c • (Ad (h₀⁻¹ * h)).val)
      ((Fintype.card ι : ℝ) * H * P) := by
  obtain ⟨a, ha, hA⟩ := hleft
  obtain ⟨b, hb, hB⟩ := hright
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  rw [map_mul, Units.val_mul]
  have hm := unitary_whole_matrix_bound_mul e hA hB
  rw [smul_mul_assoc, mul_smul_comm, smul_smul] at hm
  exact hm

/-- The smaller generator set uses the house cap at its own position.
It contains exactly the bounded integral scalar multiples from the subgroup. -/
def unitaryWholeBoundedGenerators (e : Basis ι F M) (Ad : G →* (End F M)ˣ)
    (Γ : Subgroup G) (X : ℕ → ℝ) (c : ℝ) (k : ℕ) : Set (End F M) :=
  {x | ∃ h : Γ, ∃ a : F, a ≠ 0 ∧ x = a • (Ad h).val ∧
    UnitaryWholeMatrixBound e x (X k ^ c)}

private theorem matrix_bound_mono (e : Basis ι F M) {x : End F M} {H P : ℝ}
    (h : UnitaryWholeMatrixBound e x H) (hle : H ≤ P) :
    UnitaryWholeMatrixBound e x P := by
  intro i j
  obtain ⟨a, ha, hb⟩ := h i j
  exact ⟨a, ha, hb.trans hle⟩

omit [DecidableEq ι] in
private theorem matrix_scale_budget {X a : ℝ} (hX : 1 ≤ X)
    (hcard : (Fintype.card ι : ℝ) ≤ X) :
    (Fintype.card ι : ℝ) * X ^ a * X ^ a ≤ X ^ (1 + 2 * a) := by
  have hp := zero_lt_one.trans_le hX
  rw [two_mul, rpow_add hp, rpow_add hp, rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
    (by positivity)

/-- The adjacent scale inequality absorbs multiplication of any two generators.
Each ratio is supplied by a pair of insertions with bounds for the two factors.
The last conclusion gives the integral-coordinate input of the block history. -/
theorem unitary_whole_generator_uniform (e : Basis ι F M)
    (Ad : G →* (End F M)ˣ) (Γ : Subgroup G) (ratios : ℕ → Set Γ)
    (X : ℕ → ℝ) {a c sep : ℝ} (hc : 0 < c) (ha : 1 + 2 * a ≤ c)
    (hsep : 1 + 2 * c ≤ sep * c)
    (hX : ∀ k, 1 ≤ X k) (hcard : ∀ k, (Fintype.card ι : ℝ) ≤ X k)
    (hnext : ∀ k < finrank F (End F M), X k ^ sep ≤ X (k + 1))
    (hpairs : ∀ k, ∀ g ∈ ratios k, ∃ h₀ h : G, (g : G) = h₀⁻¹ * h ∧
      (∃ r : F, r ≠ 0 ∧ UnitaryWholeMatrixBound e (r • (Ad h₀⁻¹).val) (X k ^ a)) ∧
      (∃ r : F, r ≠ 0 ∧ UnitaryWholeMatrixBound e (r • (Ad h).val) (X k ^ a))) :
    let B := unitaryWholeBoundedGenerators e Ad Γ X c
    UnitaryWholeGeneratorInputs Ad Γ B ratios ∧
      ∀ k, ∀ x ∈ B k, ∀ j, ∃ y : 𝓞 F,
        (y : F) = (unitaryWholeEndBasis e).repr x j ∧ house (y : F) ≤ X k ^ c := by
  have hbudget (k) (hk : k < finrank F (End F M)) :
      (Fintype.card ι : ℝ) * X k ^ c * X k ^ c ≤ X (k + 1) ^ c := by
    refine (matrix_scale_budget (hX k) (hcard k)).trans ?_
    refine (rpow_le_rpow_of_exponent_le (hX k) hsep).trans ?_
    rw [rpow_mul (zero_le_one.trans (hX k))]
    exact rpow_le_rpow (rpow_nonneg (zero_le_one.trans (hX k)) _) (hnext k hk) hc.le
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨1, 1, one_ne_zero, ?_, ?_⟩
    · simp
    · intro i j
      rw [LinearMap.toMatrix_one, Matrix.one_apply]
      have h₁ := one_le_rpow (hX 0) hc.le
      split
      · exact ⟨1, by simp, by simpa [house] using h₁⟩
      · exact ⟨0, by simp, by simpa [house] using zero_le_one.trans h₁⟩
  · intro k hk x hx
    obtain ⟨g, r, hr, he, hbound⟩ := hx
    refine ⟨g, r, hr, he, matrix_bound_mono e hbound ?_⟩
    have hle : c ≤ sep * c := by linarith
    refine (rpow_le_rpow_of_exponent_le (hX k) hle).trans ?_
    rw [rpow_mul (zero_le_one.trans (hX k))]
    exact rpow_le_rpow (rpow_nonneg (zero_le_one.trans (hX k)) _) (hnext k hk) hc.le
  · intro k hk x hx
    obtain ⟨y, ⟨g, r, hr, he, hy⟩, z, ⟨g', r', hr', he', hz⟩, rfl⟩ := hx
    refine ⟨g * g', r * r', mul_ne_zero hr hr', ?_,
      matrix_bound_mono e (unitary_whole_matrix_bound_mul e hy hz) (hbudget k hk)⟩
    change y * z = _
    rw [he, he', Subgroup.coe_mul, map_mul, Units.val_mul, smul_mul_assoc, mul_smul_comm,
      smul_smul]
  · intro k x hx
    obtain ⟨g, r, _, rfl, _⟩ := hx
    exact smul_mem _ r (subset_span (Set.mem_range_self g))
  · intro k g hg
    obtain ⟨h₀, h, he, hleft, hright⟩ := hpairs k g hg
    obtain ⟨r, hr, hbound⟩ := unitary_whole_ratio_matrix_bound e Ad h₀ h hleft hright
    rw [← he] at hbound
    exact ⟨r, hr, g, r, hr, rfl, matrix_bound_mono e hbound
      ((matrix_scale_budget (hX k) (hcard k)).trans
        (rpow_le_rpow_of_exponent_le (hX k) ha))⟩
  · rintro k x ⟨_, _, _, _, h⟩ ⟨i, j⟩
    rw [unitary_whole_end_basis_repr]
    exact h i j

/-- At a stable pair the tuple and its wedge have integral coordinates
bounded using the smaller cap. The ratios at the larger position fix the
line in both directions. -/
theorem unitary_whole_stable_generator_wedge [FiniteDimensional F M] [Nontrivial M]
    [LinearOrder (ι × ι)]
    {H R η : Type*} [Group H] [Finite H] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Fintype η] [DecidableEq η]
    (e : Basis ι F M) (Ad : G →* (End F M)ˣ) (Γ : Subgroup G) (W : Submodule F M)
    (quotient : Γ →* H) (ρ : H →* Matrix η η R) (φ : R →+* F) (coord : W →ₗ[F] (η → F))
    (ratios : ℕ → Set Γ) (X : ℕ → ℝ) (c : ℝ)
    (hclosure : UnitaryWholeClosureInputs Ad Γ W quotient ρ φ coord)
    (hgen : UnitaryWholeGeneratorInputs Ad Γ (unitaryWholeBoundedGenerators e Ad Γ X c)
      ratios) :
    let B := unitaryWholeBoundedGenerators e Ad Γ X c
    ∃ k < finrank F (End F M), ∃ b : Fin (finrank F (span F (B k))) → End F M,
      let n := finrank F (span F (B k))
      let w := exteriorPower.ιMulti F n b
      let L := F ∙ w
      (∀ i, b i ∈ B k) ∧ LinearIndependent F b ∧ span F (Set.range b) = span F (B k) ∧
        w ≠ 0 ∧ finrank F L = 1 ∧
        (∃ g : G, L.map (unitaryWholeWedgeRight Ad n g) ≠ L) ∧
        (∀ h ∈ ratios (k + 1), L.map (unitaryWholeWedgeRight Ad n h) = L ∧
          L.map (unitaryWholeWedgeRight Ad n (h : G)⁻¹) = L) ∧
        (∀ i j, ∃ x : 𝓞 F, (x : F) = (unitaryWholeEndBasis e).repr (b i) j ∧
          house (x : F) ≤ X k ^ c) ∧
        ∀ j, ∃ x : 𝓞 F, (x : F) = unitaryWholeWedgeCoord (unitaryWholeEndBasis e) j w ∧
          house (x : F) ≤ (n.factorial : ℝ) * (X k ^ c) ^ n := by
  obtain ⟨k, hk, b, hb, hi, hs, hw, hdim, hmove, hrat, _⟩ :=
    unitary_whole_stable_wedge_transport Ad Γ W quotient ρ φ coord _ ratios hclosure hgen
  have hcoord (i) (j) : ∃ x : 𝓞 F, (x : F) = (unitaryWholeEndBasis e).repr (b i) j ∧
      house (x : F) ≤ X k ^ c := by
    obtain ⟨_, _, _, _, h⟩ := hb i
    rcases j with ⟨a, d⟩
    rw [unitary_whole_end_basis_repr]
    exact h a d
  exact ⟨k, hk, b, hb, hi, hs, hw, hdim, hmove, hrat, hcoord,
    unitary_whole_wedge_house (unitaryWholeEndBasis e) b hcoord⟩

open IsDedekindDomain
open scoped Matrix

variable [LinearOrder ι] {t : ℕ}

/-- At the selected prime a positive scalar order makes the residual image
integral. Together with the fixed clearing away from that prime this gives
a global integer in the selected ideal. -/
theorem unitary_whole_cleared_coordinate_mem (q : HeightOneSpectrum (𝓞 F))
    {J : Type*} [Fintype J] (R : Matrix J J (q.adicCompletion F))
    (hR : ∀ i j, Valued.v (R i j) ≤ 1)
    (w : J → q.adicCompletion F) (hw : ∀ i, Valued.v (w i) ≤ 1)
    {α : q.adicCompletion F} (hα : Valued.v α < 1)
    (i : J) (d : ℕ) (z : F)
    (haway : ∀ r : HeightOneSpectrum (𝓞 F), r ≠ q → r.valuation F ((d : F) * z) ≤ 1)
    (hloc : algebraMap F (q.adicCompletion F) z = (R *ᵥ (α • w)) i) :
    ∃ x : 𝓞 F, (x : F) = (d : F) * z ∧ x ∈ q.asIdeal := by
  have hint : ∀ r : HeightOneSpectrum (𝓞 F), r.valuation F ((d : F) * z) ≤ 1 := by
    intro r
    by_cases hr : r = q
    · subst r
      rw [← q.valuedAdicCompletion_eq_valuation']
      change Valued.v (algebraMap F (q.adicCompletion F) ((d : F) * z)) ≤ 1
      rw [map_mul, map_natCast, hloc, map_mul]
      have hd : Valued.v (d : q.adicCompletion F) ≤ 1 := by
        rw [← map_natCast (algebraMap (𝓞 F) (q.adicCompletion F)) d,
          q.valuedAdicCompletion_eq_valuation]
        exact q.valuation_le_one _
      apply (mul_le_of_le_one_left zero_le' hd).trans
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      apply (mul_le_of_le_one_left zero_le' hα.le).trans
      unfold Matrix.mulVec dotProduct
      apply Valued.v.map_sum_le
      intro j _
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le' (hR i j)).trans (hw j)
    · exact haway r hr
  obtain ⟨x, hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F _ hint
  change (x : F) = (d : F) * z at hx
  refine ⟨x, hx, unitary_whole_local_coordinate_mem q R hR w hw hα i d x ?_⟩
  rw [hx, map_mul, map_natCast, hloc]

/-- The cleared coordinate bound is on the inverse insertion wedge itself.
The integer is fixed away from the selected prime. The archimedean bound
uses the smaller generator cap and the size of the insertion. -/
theorem unitary_whole_wedge_norm_separation {X H a sep : ℝ} {f p : ℕ}
    (hX : 1 < X) (hH : 0 ≤ H) (hsize : H ≤ X ^ a)
    (hexp : a * (f : ℝ) < sep) (hnext : X ^ sep ≤ (p : ℝ)) :
    H ^ f < (p : ℝ) := by
  refine (pow_le_pow_left₀ hH hsize f).trans_lt ?_
  rw [← rpow_natCast, ← rpow_mul (zero_lt_one.trans hX).le]
  exact (rpow_lt_rpow_of_exponent_lt hX hexp).trans_le hnext

omit [DecidableEq ι] in
/-- For positive scalar order the norm test uses the nonzero inverse insertion
wedge. At nonpositive order the divisibility implication is vacuous and the
integer one suffices. No clearing of the full insertion matrix is needed. -/
theorem unitary_whole_inverse_insertion_norm (q : HeightOneSpectrum (𝓞 F)) {p : ℕ}
    (hp : p.Prime) (hq : Ideal.absNorm q.asIdeal = p)
    (e : Basis ι F (End F M)) {b : Fin t → End F M} (hb : LinearIndependent F b)
    (Ad : G →* (End F M)ˣ) (h : G) (d : ℕ) (hd : 0 < d)
    (R C : Matrix (Fin t ↪o ι) (Fin t ↪o ι) (q.adicCompletion F))
    (hR : ∀ i j, Valued.v (R i j) ≤ 1)
    (w : (Fin t ↪o ι) → q.adicCompletion F) (hw : ∀ i, Valued.v (w i) ≤ 1)
    (α : q.adicCompletion F) (a v : ℤ)
    (hscalar : Valued.v α = ↑(Multiplicative.ofAdd (-a)))
    (hint : ∀ i, Valued.v ((C *ᵥ (α • w)) i) ≤ 1)
    (hmin : ∃ i, Valued.v ((C *ᵥ w) i) = ↑(Multiplicative.ofAdd (-v)))
    (hloc : ∀ i, algebraMap F (q.adicCompletion F)
      (unitaryWholeWedgeCoord e i
        (unitaryWholeWedgeRight Ad t h⁻¹ (exteriorPower.ιMulti F t b))) =
      (R *ᵥ (α • w)) i)
    (haway : ∀ i, ∀ r : HeightOneSpectrum (𝓞 F), r ≠ q →
      r.valuation F ((d : F) * unitaryWholeWedgeCoord e i
        (unitaryWholeWedgeRight Ad t h⁻¹ (exteriorPower.ιMulti F t b))) ≤ 1)
    {X H c sep : ℝ} (hX : 1 < X) (hH : 0 ≤ H)
    (hhouse : ∀ i, house ((d : F) * unitaryWholeWedgeCoord e i
      (unitaryWholeWedgeRight Ad t h⁻¹ (exteriorPower.ιMulti F t b))) ≤ H)
    (hsize : H ≤ X ^ c) (hexp : c * (finrank ℚ F : ℝ) < sep)
    (hnext : X ^ sep ≤ (p : ℝ)) :
    ∃ a' D : ℤ, 0 ≤ a' + v ∧ (1 ≤ a' → (p : ℤ) ∣ D) ∧
      D ≠ 0 ∧ |D| < (p : ℤ) := by
  have hav : 0 ≤ a + v := by
    obtain ⟨i, hi⟩ := hmin
    have hi' := hint i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, hscalar, hi,
      ← WithZero.coe_mul, WithZero.coe_le_one] at hi'
    change -a + -v ≤ 0 at hi'
    omega
  by_cases ha : 1 ≤ a
  · have hα : Valued.v α < 1 := by
      rw [hscalar, WithZero.coe_lt_one]
      change -a < 0
      omega
    have hinj : Function.Injective (LinearMap.mulLeft F (Ad h).val) := by
      intro x y he
      change (Ad h).val * x = (Ad h).val * y at he
      simpa only [Units.inv_mul_cancel_left] using
        congrArg (fun z ↦ ((Ad h)⁻¹).val * z) he
    obtain ⟨j, hj⟩ := unitary_whole_wedge_coord_ne_zero e
      (hb.map' _ (LinearMap.ker_eq_bot.mpr hinj))
    have hne : unitaryWholeWedgeCoord e j
        (unitaryWholeWedgeRight Ad t h⁻¹ (exteriorPower.ιMulti F t b)) ≠ 0 := by
      rw [unitaryWholeWedgeRight, inv_inv, exteriorPower.map_apply_ιMulti]
      exact hj
    obtain ⟨x, hx, hmem⟩ := unitary_whole_cleared_coordinate_mem q R hR w hw hα j d _
      (haway j) (hloc j)
    have hxne : x ≠ 0 := by
      intro he
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hne (by rw [← hx, he]; simp)
    obtain ⟨hn, hbound⟩ := unitary_whole_coordinate_norm x hxne
    refine ⟨a, Algebra.norm ℤ x, hav, fun _ ↦ ?_, hn, ?_⟩
    · rw [← hq]
      exact Ideal.absNorm_dvd_norm_of_mem hmem
    · rw [hx] at hbound
      have hnorm := hbound.trans (pow_le_pow_left₀ (house_nonneg _) (hhouse j) _)
      exact_mod_cast hnorm.trans_lt (unitary_whole_wedge_norm_separation
        hX hH hsize hexp hnext)
  · refine ⟨a, 1, hav, fun h ↦ (ha h).elim, one_ne_zero, ?_⟩
    rw [abs_one]
    exact_mod_cast hp.one_lt

end Manin
