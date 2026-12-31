import Manin.LocalReduction

/-! §§10–11. The first-contact integral errors still have exponent 3/2.
Only the discarded mass needs the weaker exponent 1 + ε. -/

namespace Manin

open MeasureTheory IsDedekindDomain Filter Asymptotics Set
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    (t : ∀ j, IdealTwist (primeModulus (F j) S))
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    {u : ∀ v, X v → I → ℝ} {χ : ∀ v, X v → ℂ}
    (C : ∀ v, ContactCell F hcov v → Set (X v))

theorem localEstimate_of_cells_eps (hu : ∀ v, Measurable (u v))
    (hi : ∀ v, Integrable (χ v) (μ v)) (hn : ∀ v y, ‖χ v y‖ ≤ 1)
    (hc : ∀ v i, MeasurableSet (C v i))
    (hd : ∀ v, Pairwise (fun i j => Disjoint (C v i) (C v j)))
    (hw : ∀ v i, ∀ y ∈ C v i, u v y = cellShift F hcov v i)
    {ε : ℝ} (hε : ε ≤ 1 / 2)
    (ha : (fun v => (μ v).real (⋃ i, C v i)ᶜ) =O[atTop]
      (fun v => placeNorm V v ^ (-(1 + ε))))
    {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ᶠ v in atTop, ∀ i, ‖(∫ y in C v i, χ v y ∂μ v) - cellMass F hcov t v i‖ ≤
      D * placeNorm V v ^ (-(1 + (1 / 2 : ℝ)))) :
    LocalEstimate (placeNorm V) ε (fun j => twistRow hcov (t j)) μ u χ := by
  let b (v) (i : ContactCell F hcov v) := ‖(∫ y in C v i, χ v y ∂μ v) - cellMass F hcov t v i‖
  refine ⟨fun v => 4 * ((μ v).real (⋃ i, C v i)ᶜ + ∑ i, b v i),?_,?_⟩
  · intro v
    rw [firstContact_cells F hcov t v]
    exact variation_of_cell_integrals (hu v) (hi v) (hn v) (hc v) (hd v) (hw v) _
  · refine isBigO_cell_errors (b := b) (contactCell_card_le F hcov) ha hD ?_
    filter_upwards [he] with v hv
    intro i
    have hq := (one_lt_placeNorm V v).le
    dsimp only [b]
    rw [norm_norm,Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hq) _)]
    exact (hv i).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg (add_le_add le_rfl hε))) hD)

omit [Fintype I] [DecidableEq I] [∀ v, IsFiniteMeasure (μ v)] in
theorem big_cell_errors
    (hempty : ∀ v j P, (fieldRow (F j) hcov).degree v P ≠ 1 → C v (some ⟨j,P⟩) = ∅)
    (href : ∀ v, (μ v).real (C v none) = 1)
    {n : ℕ} (hdim : ∀ _ : I, 1 ≤ n)
    (hb : BranchSums F hcov (fun _ => .trivial) C μ (fun _ _ => 1) (fun _ => 1) n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ v in atTop, ∀ i,
      ‖(∫ _y in C v i, (1 : ℂ) ∂μ v) - cellMass F hcov (fun _ => .trivial) v i‖ ≤
        D * placeNorm V v ^ (-(1 + (1 / 2 : ℝ))) := by
  obtain ⟨D,hD,he⟩ := hb
  have hD' := add_nonneg hD zero_le_one
  refine ⟨D+1,hD',?_⟩
  filter_upwards [he] with v hv
  have hp := zero_lt_one.trans (one_lt_placeNorm V v)
  have hpow := Real.rpow_nonneg hp.le (-(1 + (1 / 2 : ℝ)))
  rintro (_ | ⟨j,P⟩)
  · rw [setIntegral_const,href,one_smul,cellMass,sub_self,norm_zero]
    exact mul_nonneg hD' hpow
  · by_cases h : (fieldRow (F j) hcov).degree v P = 1
    · obtain ⟨b,hb',hs⟩ := hv j P h
      simp only [cellMass,h,if_true,hb']
      have hL : ‖(1 : ℂ) - 1‖ ≤ (0 : ℝ) * (placeNorm V v)⁻¹ := by simp
      simpa only [zero_add,one_mul] using
        norm_raw_branch_coefficient (two_le_placeNorm V v) (hdim j) le_rfl hD hL
          (show ‖branchPhase hcov (IdealTwist.trivial (q := primeModulus (F j) S)) v P‖ ≤ 1
            from by simp [branchPhase]) hs
    · simp only [hempty v j P h,setIntegral_empty,cellMass,h,if_false,sub_zero,norm_zero]
      exact mul_nonneg hD' hpow

omit [Fintype I] [DecidableEq I] [∀ v, IsFiniteMeasure (μ v)] in
theorem big_cell_mass_bound {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ᶠ v in atTop, ∀ i,
      ‖(∫ _y in C v i, (1 : ℂ) ∂μ v) - cellMass F hcov (fun _ => .trivial) v i‖ ≤
        D * placeNorm V v ^ (-(1 + (1 / 2 : ℝ)))) :
    ∀ᶠ v in atTop, ∀ p, (μ v).real (C v (some p)) ≤ (D+1) * (placeNorm V v)⁻¹ := by
  filter_upwards [he] with v hv
  intro p
  have hq := (one_lt_placeNorm V v).le
  have hp := zero_le_one.trans hq
  have hm : ‖cellMass F hcov (fun _ => .trivial) v (some p)‖ ≤ (placeNorm V v)⁻¹ := by
    simp only [cellMass]
    split
    · simp only [branchPhase,one_div,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp,le_refl]
    · rw [norm_zero]
      exact inv_nonneg.mpr hp
  have hr : placeNorm V v ^ (-(1 + (1 / 2 : ℝ))) ≤ (placeNorm V v)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  have h := (norm_le_norm_add_norm_sub' (∫ _y in C v (some p), (1 : ℂ) ∂μ v)
    (cellMass F hcov (fun _ => .trivial) v (some p))).trans
      (add_le_add hm ((hv (some p)).trans (mul_le_mul_of_nonneg_left hr hD)))
  rw [setIntegral_const,Complex.real_smul,mul_one,Complex.norm_real,
    Real.norm_of_nonneg measureReal_nonneg] at h
  rw [add_mul,one_mul,add_comm]
  exact h

end Manin
