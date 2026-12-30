import Manin.LiftIntegral
import Mathlib.Probability.ConditionalProbability

/-! §6, Lemmas 6.2 and 6.3. A constant change of density cancels on a
tube after conditioning. Uniformity on the residue points and on their
normal unit lifts comes from the two finite partitions. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ ω : Measure X} {T : Set X}

/-- Only the restrictions to the tube are compared. Neither ambient
measure has to be finite. -/
theorem cond_tube_eq_of_restrict_smul {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hcfin : c ≠ ⊤)
    (hscale : ω.restrict T = c • μ.restrict T) :
    ProbabilityTheory.cond ω T = ProbabilityTheory.cond μ T := by
  have he : ω T = c * μ T := by
    simpa only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] using
      congrArg (fun m : Measure X => m Set.univ) hscale
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, he, hscale, smul_smul,
    ENNReal.mul_inv (Or.inl hc₀) (Or.inl hcfin), mul_comm c⁻¹, ENNReal.inv_mul_cancel_right hc₀ hcfin]

theorem cond_real_tube_subset {D : Set X} (hm : MeasurableSet D) (hs : D ⊆ T) :
    (ProbabilityTheory.cond μ T).real D = μ.real D / μ.real T := by
  rw [measureReal_def, ProbabilityTheory.cond_apply' hm, inter_eq_right.mpr hs,
    ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv]
  rfl

variable {P : Type*} [Fintype P] {D : P → Set X} {M : ℝ}
    (hT : T = ⋃ a, D a) (hd : Pairwise (fun a b => Disjoint (D a) (D b)))
    (hm : ∀ a, MeasurableSet (D a)) (hM : 0 < M) (he : ∀ a, μ.real (D a) = M)

include hT hd hm hM he

theorem measureReal_tube_partition : μ.real T = (Fintype.card P : ℝ) * M := by
  have hf (a) : μ (D a) ≠ ⊤ :=
    (ENNReal.toReal_pos_iff.mp (show 0 < μ.real (D a) by rw [he]; exact hM)).2.ne
  rw [hT, measureReal_iUnion_fintype hd hm hf, Finset.sum_congr rfl (fun a _ => he a),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem isProbabilityMeasure_cond_tube [Nonempty P] :
    IsProbabilityMeasure (ProbabilityTheory.cond μ T) := by
  have hp : 0 < μ.real T := by
    rw [measureReal_tube_partition hT hd hm hM he]
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hM
  obtain ⟨h₀,hfin⟩ := ENNReal.toReal_pos_iff.mp hp
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite h₀.ne' hfin.ne

/-- The exceptional portion over any finite set of residue points has
conditional mass equal to their fraction in the whole set of points. -/
theorem cond_real_tube_points (E : Finset P) :
    (ProbabilityTheory.cond μ T).real (⋃ a ∈ E, D a) =
      (E.card : ℝ) / (Fintype.card P : ℝ) := by
  have hs : (⋃ a ∈ E, D a) ⊆ T := by
    rw [hT]
    exact iUnion_subset fun a => iUnion_subset fun _ => subset_iUnion D a
  have hf (a) (_ : a ∈ E) : μ (D a) ≠ ⊤ :=
    (ENNReal.toReal_pos_iff.mp (show 0 < μ.real (D a) by rw [he]; exact hM)).2.ne
  have hE : MeasurableSet (⋃ a ∈ E, D a) :=
    MeasurableSet.biUnion E.countable_toSet (fun a _ => hm a)
  rw [cond_real_tube_subset hE hs,
    measureReal_tube_partition hT hd hm hM he,
    measureReal_biUnion_finset (f := D) (fun _ _ _ _ hab => hd hab) (fun a _ => hm a) hf,
    Finset.sum_congr rfl (fun a _ => he a), Finset.sum_const, nsmul_eq_mul,
    mul_div_mul_right _ _ hM.ne']

theorem cond_real_tube_point (a : P) :
    (ProbabilityTheory.cond μ T).real (D a) = 1 / (Fintype.card P : ℝ) := by
  classical
  simpa using cond_real_tube_points hT hd hm hM he {a}

omit hT hd hm hM he

/-- The unit residues are equiprobable above a fixed point. This step
does not need equal masses of the distinct residue points. -/
theorem cond_real_tube_lift {U : Type*} [Fintype U] {q : ℝ} {D : Set X} {L : U → Set X}
    (hq : (Fintype.card U : ℝ) = q - 1) (hs : D ⊆ T) (hf : μ D ≠ ⊤)
    (hD : D = ⋃ i, L i) (hd : Pairwise (fun i j => Disjoint (L i) (L j)))
    (hm : ∀ i, MeasurableSet (L i)) (he : ∀ i j, μ.real (L i) = μ.real (L j)) (u : U) :
    (ProbabilityTheory.cond μ T).real (L u) = (ProbabilityTheory.cond μ T).real D / (q - 1) := by
  have hmD : MeasurableSet D := hD.symm ▸ MeasurableSet.iUnion hm
  have hsub : L u ⊆ D := by rw [hD]; exact subset_iUnion L u
  rw [cond_real_tube_subset (hm u) (hsub.trans hs), cond_real_tube_subset hmD hs,
    (measureReal_lift_parts u hq hD hd hm hf (fun i => he i u)).1]
  simp only [div_eq_mul_inv, mul_right_comm]

include hT hd hm hM he in
theorem cond_real_tube_point_lift {U : Type*} [Fintype U] {q : ℝ}
    (a : P) {L : U → Set X} (hq : (Fintype.card U : ℝ) = q - 1)
    (hD : D a = ⋃ i, L i) (hdl : Pairwise (fun i j => Disjoint (L i) (L j)))
    (hml : ∀ i, MeasurableSet (L i)) (hel : ∀ i j, μ.real (L i) = μ.real (L j)) (u : U) :
    (ProbabilityTheory.cond μ T).real (L u) = 1 / ((Fintype.card P : ℝ) * (q - 1)) := by
  have hs : D a ⊆ T := by rw [hT]; exact subset_iUnion D a
  have hf : μ (D a) ≠ ⊤ :=
    (ENNReal.toReal_pos_iff.mp (show 0 < μ.real (D a) by rw [he]; exact hM)).2.ne
  rw [cond_real_tube_lift hq hs hf hD hdl hml hel u, cond_real_tube_point hT hd hm hM he a,
    div_div]

end Manin
