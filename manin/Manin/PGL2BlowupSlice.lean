import Manin.BigPicardSlice
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The coordinate calculation of Example 36.1. The matrix lemmas concern the
right action on matrix representatives. The integral lattice below is the
explicit blowup Picard *model*; identifying it with `Pic(X)` and identifying
its Haar measure with Peyre's choice remain geometric obligations. -/

namespace Manin

open MeasureTheory Set

section Matrices

variable {k : Type*} [Field k]

/-- The line `a=b=0` in the projective matrix coordinates. -/
def pgl2BlowupCenter (g : Matrix (Fin 2) (Fin 2) k) : Prop :=
  g 0 0 = 0 ∧ g 0 1 = 0

theorem pgl2BlowupCenter_right (g h : Matrix (Fin 2) (Fin 2) k)
    (hg : pgl2BlowupCenter g) : pgl2BlowupCenter (g * h) := by
  rcases hg with ⟨ha, hb⟩
  constructor <;> simp [pgl2BlowupCenter, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

theorem pgl2BlowupDet_right (g h : Matrix (Fin 2) (Fin 2) k)
    (hh : h.det = 1) : (g * h).det = g.det := by
  rw [Matrix.det_mul, hh, mul_one]

theorem pgl2BlowupQuadric_right (g h : Matrix (Fin 2) (Fin 2) k)
    (hg : g.det = 0) : (g * h).det = 0 := by
  rw [Matrix.det_mul, hg, zero_mul]

theorem pgl2BlowupCenter_quadric (g : Matrix (Fin 2) (Fin 2) k)
    (hg : pgl2BlowupCenter g) : g.det = 0 := by
  rcases hg with ⟨ha, hb⟩
  rw [Matrix.det_fin_two, ha, hb]
  ring

/-- In the blowup chart `a=a' b`, the determinant has one explicit factor `b`. -/
theorem pgl2BlowupChart_det (a' b c d : k) :
    (Matrix.of (fun i j : Fin 2 =>
      if i = 0 then (if j = 0 then a' * b else b)
      else (if j = 0 then c else d))).det = b * (a' * d - c) := by
  simp [Matrix.det_fin_two]
  ring

/-- The two numerators in `adj(g) (0,1)^t` on the same chart. -/
theorem pgl2BlowupChart_color (a' b : k) :
    (-b, a' * b) = (b * (-1), b * a') := by
  congr 1 <;> ring

theorem pgl2BlowupAdjugate_second (a b c d : k) :
    let g : Matrix (Fin 2) (Fin 2) k := !![a, b; c, d]
    (g.adjugate 0 1, g.adjugate 1 1) = (-b, a) := by
  simp [Matrix.adjugate_fin_two]

theorem pgl2BlowupChart_adjugate (a' b c d : k) :
    let g : Matrix (Fin 2) (Fin 2) k := !![a' * b, b; c, d]
    (g.adjugate 0 1, g.adjugate 1 1) = (b * (-1), b * a') := by
  simp [Matrix.adjugate_fin_two]
  ring

end Matrices

section Lattice

abbrev PGL2BlowupLattice := Fin 2 → ℤ

/-- Hyperplane and exceptional classes in their explicit integral basis. -/
def pgl2H : PGL2BlowupLattice := ![1, 0]
def pgl2D2 : PGL2BlowupLattice := ![0, 1]
def pgl2D1 : PGL2BlowupLattice := ![2, -1]
def pgl2F : PGL2BlowupLattice := ![1, -1]
def pgl2AntiK : PGL2BlowupLattice := ![4, -1]

theorem pgl2_divisor_relations :
    pgl2D1 = 2 • pgl2H - pgl2D2 ∧
    pgl2F = pgl2H - pgl2D2 ∧
    pgl2AntiK = 2 • pgl2D1 + pgl2D2 ∧
    pgl2AntiK = 4 • pgl2F + 3 • pgl2D2 ∧
    pgl2D1 - pgl2D2 = 2 • pgl2F := by
  constructor <;> try constructor <;> try constructor <;> try constructor
  all_goals funext i; fin_cases i <;>
    norm_num [pgl2H, pgl2D1, pgl2D2, pgl2F, pgl2AntiK]

def pgl2ColorClass : PGL2BlowupLattice :=
  (1 - 2 * 0 : ℤ) • pgl2D1 + (1 - 2 * 1 : ℤ) • pgl2D2

theorem pgl2_color_class : pgl2ColorClass = pgl2D1 - pgl2D2 := by
  funext i
  fin_cases i <;> norm_num [pgl2ColorClass, pgl2D1, pgl2D2]

/-- Columns are the boundary classes `D₁,D₂` in the `(h,D₂)` basis. -/
def pgl2BoundaryMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; -1, 1]

theorem pgl2_boundary_det : pgl2BoundaryMatrix.det = 2 := by
  norm_num [pgl2BoundaryMatrix, Matrix.det_fin_two]

/-- The boundary coordinate map has index two; no geometric Picard
identification is made by this statement. -/
def pgl2BoundaryMap : PGL2BlowupLattice →ₗ[ℤ] PGL2BlowupLattice :=
  Matrix.toLin' pgl2BoundaryMatrix

theorem pgl2_boundary_columns :
    pgl2BoundaryMap ((Pi.basisFun ℤ (Fin 2)) 0) = pgl2D1 ∧
    pgl2BoundaryMap ((Pi.basisFun ℤ (Fin 2)) 1) = pgl2D2 := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [pgl2BoundaryMap, pgl2BoundaryMatrix, pgl2D1, pgl2D2,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.basisFun_apply, Pi.single_apply]

theorem pgl2_boundary_injective : Function.Injective pgl2BoundaryMap := by
  intro x y h
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  simp [pgl2BoundaryMap, pgl2BoundaryMatrix, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have h1' : x 1 = y 1 := by omega
  funext i
  fin_cases i
  · exact h0
  · exact h1'

theorem pgl2_boundary_index :
    Nat.card (PGL2BlowupLattice ⧸ LinearMap.range pgl2BoundaryMap) = 2 := by
  rw [← torus_index_natAbs (Pi.basisFun ℤ (Fin 2))
    (Pi.basisFun ℤ (Fin 2)) pgl2BoundaryMap pgl2_boundary_injective]
  norm_num [pgl2BoundaryMap, pgl2BoundaryMatrix, Matrix.det_fin_two,
    LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem pgl2_picard_model_measure :
    torusPicardMeasure (Pi.basisFun ℤ (Fin 2)) (Pi.basisFun ℤ (Fin 2))
      pgl2BoundaryMap =
      ENNReal.ofReal (1 / 2 : ℝ) • (volume : Measure (Fin 2 → ℝ)) := by
  rw [big_picard_measure (Pi.basisFun ℤ (Fin 2)) (Pi.basisFun ℤ (Fin 2))
    pgl2BoundaryMap pgl2_boundary_injective, pgl2_boundary_index]
  norm_num

/-- The effective rays `(h-D₂,D₂)` form an integral Picard basis. -/
def pgl2EffectiveMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; -1, 1]

def pgl2EffectiveMap : PGL2BlowupLattice →ₗ[ℤ] PGL2BlowupLattice :=
  Matrix.toLin' pgl2EffectiveMatrix

theorem pgl2_effective_columns :
    pgl2EffectiveMap ((Pi.basisFun ℤ (Fin 2)) 0) = pgl2F ∧
    pgl2EffectiveMap ((Pi.basisFun ℤ (Fin 2)) 1) = pgl2D2 := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [pgl2EffectiveMap, pgl2EffectiveMatrix, pgl2F, pgl2D2,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.basisFun_apply, Pi.single_apply]

theorem pgl2_effective_det : pgl2EffectiveMatrix.det = 1 := by
  norm_num [pgl2EffectiveMatrix, Matrix.det_fin_two]

theorem pgl2_effective_injective : Function.Injective pgl2EffectiveMap := by
  intro x y h
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  simp [pgl2EffectiveMap, pgl2EffectiveMatrix, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have h1' : x 1 = y 1 := by omega
  funext i
  fin_cases i
  · exact h0
  · exact h1'

theorem pgl2_effective_index :
    Nat.card (PGL2BlowupLattice ⧸ LinearMap.range pgl2EffectiveMap) = 1 := by
  rw [← torus_index_natAbs (Pi.basisFun ℤ (Fin 2))
    (Pi.basisFun ℤ (Fin 2)) pgl2EffectiveMap pgl2_effective_injective]
  norm_num [pgl2EffectiveMap, pgl2EffectiveMatrix, Matrix.det_fin_two,
    LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Pairing with the explicit `(h,D₂)` Picard coordinates. -/
def pgl2Eval (t : Fin 2 → ℝ) (p : PGL2BlowupLattice) : ℝ :=
  t 0 * (p 0 : ℝ) + t 1 * (p 1 : ℝ)

def pgl2BoundaryCoordinates (t : Fin 2 → ℝ) : ℝ × ℝ :=
  (pgl2Eval t pgl2D1, pgl2Eval t pgl2D2)

theorem pgl2_boundary_coordinates (t : Fin 2 → ℝ) :
    pgl2BoundaryCoordinates t = (2 * t 0 - t 1, t 1) := by
  simp [pgl2BoundaryCoordinates, pgl2Eval, pgl2D1, pgl2D2]
  ring

theorem pgl2_color_coordinates (t : Fin 2 → ℝ) :
    pgl2Eval t (pgl2D1 - pgl2D2) =
      (pgl2BoundaryCoordinates t).1 - (pgl2BoundaryCoordinates t).2 := by
  simp [pgl2BoundaryCoordinates, pgl2Eval, pgl2D1, pgl2D2]
  ring

theorem pgl2_F_coordinates (t : Fin 2 → ℝ) :
    pgl2Eval t pgl2F =
      ((pgl2BoundaryCoordinates t).1 - (pgl2BoundaryCoordinates t).2) / 2 := by
  rw [pgl2_boundary_coordinates]
  norm_num [pgl2Eval, pgl2F]
  ring

theorem pgl2_effective_dual (t : Fin 2 → ℝ) :
    (0 ≤ pgl2Eval t pgl2F ∧ 0 ≤ pgl2Eval t pgl2D2) ↔
      0 ≤ (pgl2BoundaryCoordinates t).2 ∧
      (pgl2BoundaryCoordinates t).2 ≤ (pgl2BoundaryCoordinates t).1 := by
  rw [pgl2_boundary_coordinates]
  norm_num [pgl2Eval, pgl2F, pgl2D2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem pgl2_anticanonical_coordinates (t : Fin 2 → ℝ) :
    pgl2Eval t pgl2AntiK =
      2 * (pgl2BoundaryCoordinates t).1 + (pgl2BoundaryCoordinates t).2 := by
  rw [pgl2_boundary_coordinates]
  norm_num [pgl2Eval, pgl2AntiK]
  ring

end Lattice

section Slice

/-- The boundary coordinate chart keeps `x₁` and uses `2x₁+x₂` as height. -/
noncomputable def pgl2BoundaryHeightChart : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun x => (x.1, 2 * x.1 + x.2)
       invFun := fun y => (y.1, y.2 - 2 * y.1)
       left_inv := by
         intro x
         apply Prod.ext
         · rfl
         · dsimp; ring
       right_inv := by
         intro x
         apply Prod.ext
         · rfl
         · dsimp; ring
       map_add' := by
         intro x y
         apply Prod.ext
         · rfl
         · simp only [Prod.fst_add, Prod.snd_add]; ring
       map_smul' := by
         intro c x
         change (c * x.1, 2 * (c * x.1) + c * x.2) =
           (c * x.1, c * (2 * x.1 + x.2))
         apply Prod.ext
         · rfl
         · dsimp; ring } :
      (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ))

theorem pgl2_chart_preserving :
    MeasurePreserving pgl2BoundaryHeightChart
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  let S : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, x.1 + x.2)
  have hs : MeasurePreserving S ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume) := measurePreserving_prod_add volume volume
  have he : (pgl2BoundaryHeightChart : ℝ × ℝ → ℝ × ℝ) = S ∘ S := by
    funext x
    change (x.1, 2 * x.1 + x.2) = (x.1, x.1 + (x.1 + x.2))
    apply Prod.ext
    · rfl
    · dsimp; ring
  rw [he]
  exact hs.comp hs

def pgl2EffectiveDual (x : ℝ × ℝ) : Prop := 0 ≤ x.2 ∧ x.2 ≤ x.1
def pgl2BoundaryDual (x : ℝ × ℝ) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2

theorem pgl2_effective_section :
    {v : ℝ | pgl2EffectiveDual (pgl2BoundaryHeightChart.symm (v, 1))} =
      Icc (1 / 3) (1 / 2) := by
  ext v
  change 0 ≤ 1 - 2 * v ∧ 1 - 2 * v ≤ v ↔ v ∈ Icc (1 / 3) (1 / 2)
  simp only [mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem pgl2_boundary_section :
    {v : ℝ | pgl2BoundaryDual (pgl2BoundaryHeightChart.symm (v, 1))} =
      Icc 0 (1 / 2) := by
  ext v
  change 0 ≤ v ∧ 0 ≤ 1 - 2 * v ↔ v ∈ Icc 0 (1 / 2)
  simp only [mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem pgl2_effective_mass :
    (ENNReal.ofReal (1 / 2 : ℝ) • (volume : Measure ℝ)).real
      {v | pgl2EffectiveDual (pgl2BoundaryHeightChart.symm (v, 1))} = 1 / 12 := by
  rw [pgl2_effective_section, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ)), Real.volume_real_Icc]
  norm_num

theorem pgl2_unrestricted_mass :
    (ENNReal.ofReal (1 / 2 : ℝ) • (volume : Measure ℝ)).real
      {v | pgl2BoundaryDual (pgl2BoundaryHeightChart.symm (v, 1))} = 1 / 4 := by
  rw [pgl2_boundary_section, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ)), Real.volume_real_Icc]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    {C : Set E} (e : (E →L[ℝ] ℝ) ≃L[ℝ] (ℝ × ℝ))
    (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure]

omit [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)] in
theorem pgl2_geometric_cone_dual (D₁ D₂ F : E)
    (he : ∀ t : E →L[ℝ] ℝ, e t = (t D₁, t D₂))
    (hF : D₁ = (2 : ℝ) • F + D₂)
    (hC : C = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • F + b • D₂})
    (t : E →L[ℝ] ℝ) :
    t ∈ dualRegion C ↔ pgl2EffectiveDual (e t) := by
  have hD₁ : t D₁ = 2 * t F + t D₂ := by
    rw [hF, map_add, map_smul, smul_eq_mul]
  rw [hC]
  constructor
  · intro h
    have hf : 0 ≤ t F := h F ⟨1, 0, zero_le_one, le_rfl, by simp⟩
    have hd : 0 ≤ t D₂ := h D₂ ⟨0, 1, le_rfl, zero_le_one, by simp⟩
    rw [he]
    change 0 ≤ t D₂ ∧ t D₂ ≤ t D₁
    exact ⟨hd, by linarith⟩
  · intro h
    rw [he] at h
    change 0 ≤ t D₂ ∧ t D₂ ≤ t D₁ at h
    rintro z ⟨a, b, ha, hb, rfl⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (by linarith : 0 ≤ t F)) (mul_nonneg hb h.1)

omit [dt.IsAddHaarMeasure] in
private theorem pgl2_map_measure
    (hdt : dt.map e = ENNReal.ofReal (1 / 2 : ℝ) •
      ((volume : Measure ℝ).prod volume)) :
    dt.map (e.trans pgl2BoundaryHeightChart) =
      (ENNReal.ofReal (1 / 2 : ℝ) • (volume : Measure ℝ)).prod volume := by
  change dt.map (pgl2BoundaryHeightChart ∘ e) = _
  rw [← Measure.map_map pgl2BoundaryHeightChart.continuous.measurable
    e.continuous.measurable, hdt, Measure.map_smul, pgl2_chart_preserving.map_eq]
  ext s hs
  rw [Measure.smul_apply, Measure.prod_apply hs, Measure.prod_apply hs,
    lintegral_smul_measure]

/-- The color-cut quotient slice, conditional on identifying the actual
Picard dual coordinates, effective cone and normalized measure. -/
theorem pgl2_geometric_slice
    (hdt : dt.map e = ENNReal.ofReal (1 / 2 : ℝ) •
      ((volume : Measure ℝ).prod volume))
    (hC : ∀ t : E →L[ℝ] ℝ,
      t ∈ dualRegion C ↔ pgl2EffectiveDual (e t)) :
    (quotientSlice dt (e.trans pgl2BoundaryHeightChart) C).real univ = 1 / 12 := by
  have hs : sliceDirections (e.trans pgl2BoundaryHeightChart) C =
      {v : ℝ | pgl2EffectiveDual (pgl2BoundaryHeightChart.symm (v, 1))} := by
    ext v
    change e.symm (pgl2BoundaryHeightChart.symm (v, 1)) ∈ dualRegion C ↔ _
    rw [hC, e.apply_symm_apply]
    simp only [mem_setOf_eq]
  have hc : Continuous (fun v : ℝ =>
      (e.trans pgl2BoundaryHeightChart).symm (v, 1)) :=
    (e.trans pgl2BoundaryHeightChart).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  rw [quotientSlice_eq dt _ C (pgl2_map_measure e dt hdt), hs,
    measureReal_def, Measure.map_apply hc.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  exact pgl2_effective_mass

/-- Supply the actual divisor classes and cone, rather than a bare dual-cone
predicate. The blowup Picard and measure identifications remain hypotheses. -/
theorem pgl2_geometric_slice_of_cone (D₁ D₂ F : E)
    (he : ∀ t : E →L[ℝ] ℝ, e t = (t D₁, t D₂))
    (hF : D₁ = (2 : ℝ) • F + D₂)
    (hC : C = {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • F + b • D₂})
    (hdt : dt.map e = ENNReal.ofReal (1 / 2 : ℝ) •
      ((volume : Measure ℝ).prod volume)) :
    (quotientSlice dt (e.trans pgl2BoundaryHeightChart) C).real univ = 1 / 12 := by
  exact pgl2_geometric_slice e dt hdt
    (pgl2_geometric_cone_dual e D₁ D₂ F he hF hC)

theorem pgl2_geometric_unrestricted
    (hdt : dt.map e = ENNReal.ofReal (1 / 2 : ℝ) •
      ((volume : Measure ℝ).prod volume))
    (hC : ∀ t : E →L[ℝ] ℝ,
      t ∈ dualRegion C ↔ pgl2BoundaryDual (e t)) :
    (quotientSlice dt (e.trans pgl2BoundaryHeightChart) C).real univ = 1 / 4 := by
  have hs : sliceDirections (e.trans pgl2BoundaryHeightChart) C =
      {v : ℝ | pgl2BoundaryDual (pgl2BoundaryHeightChart.symm (v, 1))} := by
    ext v
    change e.symm (pgl2BoundaryHeightChart.symm (v, 1)) ∈ dualRegion C ↔ _
    rw [hC, e.apply_symm_apply]
    simp only [mem_setOf_eq]
  have hc : Continuous (fun v : ℝ =>
      (e.trans pgl2BoundaryHeightChart).symm (v, 1)) :=
    (e.trans pgl2BoundaryHeightChart).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  rw [quotientSlice_eq dt _ C (pgl2_map_measure e dt hdt), hs,
    measureReal_def, Measure.map_apply hc.measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  exact pgl2_unrestricted_mass

/-- The unrestricted `1/4` is also the `BigPicardSlice` result for the
explicit boundary-to-Picard map of index two. The actual Picard and cone
identifications are precisely `hdt` and `hC`. -/
theorem pgl2_big_picard_unrestricted
    (e₂ : (E →L[ℝ] ℝ) ≃L[ℝ] (Fin 2 → ℝ))
    (hdt : dt.map e₂ = torusPicardMeasure
      (Pi.basisFun ℤ (Fin 2)) (Pi.basisFun ℤ (Fin 2)) pgl2BoundaryMap)
    (hC : ∀ t : E →L[ℝ] ℝ,
      t ∈ dualRegion C ↔ ∀ j : Fin 2, 0 ≤ e₂ t j) :
    (quotientSlice dt (e₂.trans (bigOrthantChart (![2, 1] : Fin 2 → ℝ)
      (by intro j; fin_cases j <;> norm_num))) C).real univ = 1 / 4 := by
  let ℓ : Fin 2 → ℝ := ![2, 1]
  have hℓ : ∀ j, 0 < ℓ j := by intro j; fin_cases j <;> norm_num [ℓ]
  have h := big_picard_slice (Pi.basisFun ℤ (Fin 2))
    (Pi.basisFun ℤ (Fin 2)) pgl2BoundaryMap pgl2_boundary_injective
    ℓ hℓ e₂ dt hdt hC
  norm_num [ℓ, pgl2_boundary_index, Fin.prod_univ_succ] at h ⊢
  exact h

/-- In the effective integral basis `(h-D₂,D₂)`, the same anticanonical
class has weights `(4,3)` and `BigPicardSlice` gives `1/12`. -/
theorem pgl2_big_picard_effective
    (e₂ : (E →L[ℝ] ℝ) ≃L[ℝ] (Fin 2 → ℝ))
    (hdt : dt.map e₂ = torusPicardMeasure
      (Pi.basisFun ℤ (Fin 2)) (Pi.basisFun ℤ (Fin 2)) pgl2EffectiveMap)
    (hC : ∀ t : E →L[ℝ] ℝ,
      t ∈ dualRegion C ↔ ∀ j : Fin 2, 0 ≤ e₂ t j) :
    (quotientSlice dt (e₂.trans (bigOrthantChart (![4, 3] : Fin 2 → ℝ)
      (by intro j; fin_cases j <;> norm_num))) C).real univ = 1 / 12 := by
  let ℓ : Fin 2 → ℝ := ![4, 3]
  have hℓ : ∀ j, 0 < ℓ j := by intro j; fin_cases j <;> norm_num [ℓ]
  have h := big_picard_slice (Pi.basisFun ℤ (Fin 2))
    (Pi.basisFun ℤ (Fin 2)) pgl2EffectiveMap pgl2_effective_injective
    ℓ hℓ e₂ dt hdt hC
  norm_num [ℓ, pgl2_effective_index, Fin.prod_univ_succ] at h ⊢
  exact h

end Slice

end Manin
