import HilbertCompactAverages
/-! §23. Closure of common local tests under the conductor polynomials. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
variable (D : TestDual)

/-- The masks of §23 can be differences of two compact averages. -/
theorem difference_average {A B : FamilyOp D}
    (ha : twoSidedAverage D A) (hb : twoSidedAverage D B) :
    twoSidedAverage D (A-B) := by
  intro T ht
  rw [sub_mul,mul_sub]
  exact ⟨(testSpace D).sub_mem (ha T ht).1 (hb T ht).1,
    (testSpace D).sub_mem (ha T ht).2 (hb T ht).2⟩

/-- In particular every common smooth test preserves the common test
space by multiplication on either side. -/
theorem smooth_two_sided {A : FamilyOp D} (ha : A ∈ testSpace D) :
    twoSidedAverage D A := by
  obtain ⟨f,hf,he⟩ := ha
  exact average_test D D.μ hf.1.continuous hf.2 id continuous_id A he

theorem common_product {A B : FamilyOp D} (ha : A ∈ testSpace D)
    (hb : B ∈ testSpace D) : A * B ∈ testSpace D :=
  (smooth_two_sided D ha B hb).1

theorem common_positive_power {A : FamilyOp D} (ha : A ∈ testSpace D)
    (n : ℕ) (hn : 0 < n) : A^n ∈ testSpace D := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · simpa [h] using ha
    rw [pow_succ]
    exact common_product D (ih (by omega)) ha

/-- The two convolution polynomials for levels zero and one.
The positive exponent avoids assuming that the identity operator is a test. -/
theorem common_low_polynomials {A V : FamilyOp D} (ha : A ∈ testSpace D)
    (hv : V ∈ testSpace D) (m : ℕ) (hm : 0 < m) (η : ℂ) :
    A - V^(2*m) ∈ testSpace D ∧
    (2:ℂ)⁻¹ • (V^(2*m) * (A + η • V)) ∈ testSpace D := by
  have hp := common_positive_power D hv (2*m) (by omega)
  exact ⟨(testSpace D).sub_mem ha hp,(testSpace D).smul_mem _
    (common_product D hp ((testSpace D).add_mem ha ((testSpace D).smul_mem _ hv)))⟩

/-- The signed higher-level difference. The identity and the point mass
only occur between genuine tests. -/
theorem common_high_polynomial {A B : FamilyOp D} (ha : A ∈ testSpace D)
    (hb : B ∈ testSpace D) (w : D.G) (η : ℂ) :
    (2:ℂ)⁻¹ • ((A-B) * (1 + η • pointMass D w) * (A-B)) ∈ testSpace D := by
  have hd := (testSpace D).sub_mem ha hb
  rw [mul_add,mul_one,mul_smul_comm]
  exact (testSpace D).smul_mem _ (common_product D
    ((testSpace D).add_mem hd ((testSpace D).smul_mem _ ((test_left D hd).2 w))) hd)

end QuadraticTwists.Hilbert.Hecke
