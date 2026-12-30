import Manin.CellContactEstimate
import Manin.PlaceAsymptotics

/-! §3, Lemma 3.2. Reduction to the reference mass, exceptional-set
mass and phase sums on the smooth degree-one branches. -/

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

theorem two_le_placeNorm (V : ℕ → HeightOneSpectrum (𝓞 K)) (v : ℕ) : 2 ≤ placeNorm V v :=
  le_trans (by exact_mod_cast (rationalPrimeBelow_prime (V v)).two_le)
    (rationalPrimeBelow_le_absNorm (V v))

/-- The same bound is used for every degree-one branch, with the
predicted phase zero in a coordinate of nonconstant geometric residue. -/
def BranchSums (μ : ∀ v, Measure (X v)) (χ : ∀ v, X v → ℂ)
    (L : ℕ → ℂ) (n : ℕ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ v in atTop, ∀ j P,
    (fieldRow (F j) hcov).degree v P = 1 → ∃ B : ℂ,
    (∫ y in C v (some ⟨j,P⟩), χ v y ∂μ v) =
      L v * (1 - (((placeNorm V v)⁻¹ : ℝ) : ℂ)) * B / (placeNorm V v : ℂ) ^ n ∧
    ‖B - branchPhase hcov (t j) v P * (placeNorm V v : ℂ) ^ (n - 1)‖ ≤
      D * placeNorm V v ^ (n - 1) * Real.sqrt (placeNorm V v)⁻¹

theorem localEstimate_of_branchSums (ht : ∀ j, TwistBounds (t j))
    (hu : ∀ v, Measurable (u v))
    (hi : ∀ v, Integrable (χ v) (μ v)) (hn : ∀ v y, ‖χ v y‖ ≤ 1)
    (hc : ∀ v i, MeasurableSet (C v i))
    (hd : ∀ v, Pairwise (fun i j => Disjoint (C v i) (C v j)))
    (hw : ∀ v i, ∀ y ∈ C v i, u v y = cellShift F hcov v i)
    (h₁ : ∀ v, ∀ y ∈ C v none, χ v y = 1)
    (hempty : ∀ v j P, (fieldRow (F j) hcov).degree v P ≠ 1 → C v (some ⟨j,P⟩) = ∅)
    (href : (fun v => (μ v).real (C v none) - 1) =O[atTop]
      (fun v => (placeNorm V v)⁻¹ ^ 2))
    (ha : (fun v => (μ v).real (⋃ i, C v i)ᶜ) =O[atTop]
      (fun v => (placeNorm V v)⁻¹ ^ 2))
    {n : ℕ} (hdim : ∀ _ : I, 1 ≤ n) {L : ℕ → ℂ}
    (hL : (fun v => L v - 1) =O[atTop] (fun v => (placeNorm V v)⁻¹))
    (hb : BranchSums F hcov t C μ χ L n) :
    LocalEstimate (placeNorm V) (1 / 2) (fun j => twistRow hcov (t j)) μ u χ := by
  obtain ⟨D,hD,he⟩ := hb
  obtain ⟨A,hA,hL'⟩ := hL.exists_nonneg
  obtain ⟨B,hB,hR⟩ := (isBigO_placeNorm_of_inv_sq href).exists_nonneg
  refine localEstimate_of_cells F hcov t C hu hi hn hc hd hw
    (isBigO_placeNorm_of_inv_sq ha) (D := max B ((A+1)*(D+1))) (le_max_of_le_left hB) ?_
  filter_upwards [he,hL'.bound,hR.bound] with v hv hl hr
  have hp : 0 < placeNorm V v := zero_lt_one.trans (one_lt_placeNorm V v)
  have hpow := Real.rpow_nonneg hp.le (-(1 + (1 / 2 : ℝ)))
  simp only [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at hl
  simp only [Real.norm_of_nonneg hpow] at hr
  rintro (_ | ⟨j,P⟩)
  · have heq : (∫ y in C v none, χ v y ∂μ v) = ((μ v).real (C v none) : ℂ) := by
      rw [setIntegral_congr_fun (hc v none) (g := fun _ => (1 : ℂ)) (h₁ v),
        setIntegral_const,Complex.real_smul,mul_one]
    rw [heq,cellMass,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real]
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  · by_cases h : (fieldRow (F j) hcov).degree v P = 1
    · obtain ⟨b,hb',hs⟩ := hv j P h
      simp only [cellMass,h,if_true,hb']
      exact (norm_raw_branch_coefficient (two_le_placeNorm V v) (hdim j) hA hD hl
        (norm_branchPhase_le hcov (ht j) v P) hs).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)
    · simp only [hempty v j P h,setIntegral_empty,cellMass,h,if_false,sub_zero,norm_zero]
      exact mul_nonneg (hB.trans (le_max_left _ _)) hpow

end Manin
