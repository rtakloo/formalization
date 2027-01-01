import Manin.UnitaryActualCuspWeights
import Manin.IdealInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Provisional A83. Proposition 27.1, arXiv:2612.37749v1, §27 lines 6450–6454.

The linear narrow ideal count and Lemma 3.3 partial summation give the
residual bound, including norm one. A81 supplies the individual deletion
estimate. For a finite family of possible insertions at each residual tuple,
retain distinct primes off its support. The enlarged sum tests no original
class or box condition. Different contact cosets for one tuple may require
different deletions. A union bound over the finite witness set suffices.
Each residual tuple and insertion determines its original tuple uniquely.

The application still needs the geometric margins, forced deletions for the
bad event, comparison of each witness event mass with its contact product, and
the uniform insertion savings in both branches of lines 6456–6480.
This reduction gives only the conditional power saving for the chosen set. -/

namespace Manin

open Filter MeasureTheory NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    {a b : ι → ℝ} {S : Finset ℕ} {ζ : ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hs : ∀ i, UnitaryRaySupport (q i) S)

private theorem cusp_reciprocal {α : Type} {N : α → ℝ} {W : ℝ → Finset α}
    (hn : ∀ x, 1 ≤ N x) (hw : ∀ T x, x ∈ W T ↔ N x ≤ T)
    {C : ℝ} (hc : ∀ T : ℝ, 0 < T → ((W T).card : ℝ) ≤ C * T)
    {T : ℝ} (ht : 1 ≤ T) :
    ∑ x ∈ W T, (N x)⁻¹ ≤ C * (1 + Real.log T) := by
  have ht' := zero_lt_one.trans_le ht
  let F (s : ℝ) : ℂ := (∑ _x ∈ W (Real.exp s), (1 : ℂ)) / (Real.exp s : ℂ)
  have hp := (ideal_partial_summation hn hw (fun _ ↦ 1) (Real.log_nonneg ht) 0).2
  simp only [zero_add, Real.exp_zero, Real.exp_log ht', one_div] at hp
  have hsub : W 1 ⊆ W T := fun x hx ↦ (hw T x).mpr (((hw 1 x).mp hx).trans ht)
  have hsmall : (∑ x ∈ W 1, (N x : ℂ)⁻¹) = F 0 := by
    simp only [F, Real.exp_zero, Complex.ofReal_one, div_one]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [le_antisymm ((hw 1 x).mp hx) (hn x), Complex.ofReal_one, inv_one]
  have he : (∑ x ∈ W T, (N x : ℂ)⁻¹) = (∫ s in Set.Icc 0 (Real.log T), F s) +
      F (Real.log T) := by
    rw [← Finset.sum_sdiff hsub, hsmall]
    simpa only [F, Real.exp_zero, Real.exp_log ht', Complex.ofReal_one, div_one] using hp.symm
  have hf (s : ℝ) : ‖F s‖ ≤ C := by
    simp only [F, Finset.sum_const, nsmul_eq_mul, mul_one, norm_div, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
    exact (div_le_iff₀ (Real.exp_pos s)).mpr (hc _ (Real.exp_pos s))
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Set.Icc 0 (Real.log T)) (f := F) measure_Icc_lt_top (fun s _ ↦ hf s)
  rw [Real.volume_real_Icc, sub_zero, max_eq_left (Real.log_nonneg ht)] at hb
  have hsum := (norm_add_le (∫ s in Set.Icc 0 (Real.log T), F s) (F (Real.log T))).trans
    (add_le_add hb (hf (Real.log T)))
  rw [← he] at hsum
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    at hsum
  exact (le_abs_self _).trans (hsum.trans_eq (by ring))

include h in
/-- The residual sum is uniform in every upper scale and counts repeated
field labels independently. The enlarged windows include their right endpoints. -/
theorem unitary_actual_cusp_partial (hz : 0 < ζ) :
    ∃ H : ℝ, 0 < H ∧ ∀ (B : ℝ) (X : ι → ℝ), 1 ≤ B →
      (∀ i, X i ≤ B ^ (1 / ζ)) →
      (∑ M ∈ Fintype.piFinset (fun i ↦ normWindow (q i) (2 * X i)),
        ∏ i, (idealNorm (M i))⁻¹) ≤ H * (1 + Real.log B) ^ Fintype.card ι := by
  choose C hc hb using fun i ↦ unitary_ray_linear (h i)
  let D := 1 + Real.log 2 + 1 / ζ
  have hd : 0 < D := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    unfold D
    positivity
  refine ⟨∏ i, C i * D, Finset.prod_pos fun i _ ↦ mul_pos (hc i) hd, ?_⟩
  intro B X hB hx
  have hB' := zero_lt_one.trans_le hB
  have hl := Real.log_nonneg hB
  rw [← Finset.prod_univ_sum (fun i ↦ normWindow (q i) (2 * X i))
      (fun _ J ↦ (idealNorm J)⁻¹),
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ ↦ Finset.sum_nonneg fun J _ ↦
    inv_nonneg.mpr (zero_le_one.trans (one_le_idealNorm J))) fun i _ ↦ ?_
  let T := 2 * B ^ (1 / ζ)
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow hB (by positivity))
  have hsub : normWindow (q i) (2 * X i) ⊆ normWindow (q i) T := fun J hJ ↦
    (mem_normWindow _ _ _).mpr (((mem_normWindow _ _ _).mp hJ).trans
      (mul_le_mul_of_nonneg_left (hx i) (by norm_num)))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun J _ _ ↦
    inv_nonneg.mpr (zero_le_one.trans (one_le_idealNorm J)))).trans ?_
  refine (cusp_reciprocal one_le_idealNorm (mem_normWindow (q i)) (hb i) ht).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hc i).le
  unfold T D
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hB' _).ne', Real.log_rpow hB']
  have h₂ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hz' : 0 < 1 / ζ := by positivity
  linarith [mul_nonneg h₂ hl, mul_nonneg hz'.le hl]

/-- A finite set of inserted primes carries one labelled place per prime. -/
abbrev UnitaryCuspInsertion (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] :=
  Σ P : Finset ℕ, ↥P → UnitaryPlace K

/-- No box restriction is imposed on the inserted tuple. -/
def unitaryCuspEligible (S : Finset ℕ) (M : UnitaryTuple q) (t : UnitaryCuspInsertion K) :
    Prop :=
  t.1.Nonempty ∧ (∀ p ∈ t.1, p.Prime ∧ p ∉ S) ∧
    (∀ p, t.2 p ∈ unitaryLinearPlaces K p.val) ∧ unitaryResidual q t.1 M

private theorem cusp_absorb (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ B : ℝ in atTop, (1 + Real.log B) ^ n * B ^ (-δ) ≤
      2 ^ n * B ^ (-(δ / 2)) := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (n : ℝ) (half_pos hd)).bound zero_lt_one,
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    eventually_gt_atTop (1 : ℝ)] with B hlog hl hB
  have hb := zero_lt_one.trans hB
  rw [Real.rpow_natCast, one_mul, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hl) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hb.le _)] at hlog
  calc
    _ ≤ (2 * Real.log B) ^ n * B ^ (-δ) := by
      gcongr
      linarith
    _ ≤ 2 ^ n * B ^ (δ / 2) * B ^ (-δ) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity))
        (Real.rpow_nonneg hb.le _)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hb, show δ / 2 + -δ = -(δ / 2) by ring]

include h hp hi hs in
/-- A uniform insertion bound for each residual tuple gives a power saving
for the normalized bad mass. Witness events may overlap. Their masses cover
the bad mass of each original tuple and are bounded separately by the local
contact products. Reconstruction prevents counting one pair for two tuples. -/
theorem unitary_actual_cusp_insertion (hz : 0 < ζ) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ (X : ι → ℝ)
      (c : UnitaryLabels q) (bad : Finset (UnitaryTuple q)) (weight : UnitaryTuple q → ℝ)
      (witness : UnitaryTuple q → Finset (Σ _ : UnitaryTuple q, UnitaryCuspInsertion K))
      (event : UnitaryTuple q → (Σ _ : UnitaryTuple q, UnitaryCuspInsertion K) → ℝ)
      (R : UnitaryTuple q → Finset (UnitaryCuspInsertion K))
      (contact : UnitaryTuple q → UnitaryCuspInsertion K → ℝ),
      (∀ i, B ^ ζ ≤ X i ∧ X i ≤ B ^ (1 / ζ)) →
      (∀ J ∈ bad, J ∈ (unitaryBoxes q I c X).filter (unitaryFree q) ∧
        weight J ≤ ∑ y ∈ witness J, event J y) →
      (∀ J ∈ bad, ∀ y ∈ witness J, y.2 ∈ R y.1 ∧ y.2.1.Nonempty ∧
        (∀ p ∈ y.2.1, p.Prime ∧ p ∉ S) ∧
        (∀ p, y.2.2 p ∈ unitaryLinearPlaces K p.val) ∧
        J = unitaryTimes q (unitaryPrescription q y.2.2) y.1 ∧ event J y ≤ contact y.1 y.2) →
      (∀ M t, 0 ≤ contact M t) →
      (∀ M, (∀ i, idealNorm (M i) ≤ 2 * X i) →
        (∑ t ∈ (R M).filter (unitaryCuspEligible q S M),
          (∏ p ∈ t.1, (p : ℝ)⁻¹) * contact M t) ≤ B ^ (-δ)) →
      (∑ J ∈ bad, weight J) / unitaryPopulation q I (unitaryFree q) c X ≤
        C * B ^ (-(δ / 2)) := by
  obtain ⟨A, ha, hdel⟩ := unitary_actual_cusp_deletion q I h hp hi hs hz
  obtain ⟨H, hH, hsum⟩ := unitary_actual_cusp_partial q h hz
  let n := Fintype.card ι
  let D := A * 2 ^ n
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * H * 2 ^ n, by positivity, ?_⟩
  filter_upwards [hdel, cusp_absorb n hd, eventually_ge_atTop (1 : ℝ)] with B hB hpow hb
  intro X c bad weight witness event R contact hx hcover hrec hc hsav
  let W := Fintype.piFinset fun i ↦ normWindow (q i) (2 * X i)
  let E (M : UnitaryTuple q) := (R M).filter (unitaryCuspEligible q S M)
  let N := unitaryPopulation q I (unitaryFree q) c X
  let w (M : UnitaryTuple q) := ∏ i, (idealNorm (M i))⁻¹
  let cost (y : Σ _ : UnitaryTuple q, UnitaryCuspInsertion K) :=
    D * w y.1 * ((∏ p ∈ y.2.1, (p : ℝ)⁻¹) * contact y.1 y.2)
  have hw (M : UnitaryTuple q) : 0 ≤ w M :=
    Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (zero_le_one.trans (one_le_idealNorm (M i)))
  have hcost (y : Σ _ : UnitaryTuple q, UnitaryCuspInsertion K) : 0 ≤ cost y :=
    mul_nonneg (mul_nonneg hD.le (hw _))
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (hc _ _))
  have hn' : 0 ≤ N := Nat.cast_nonneg _
  have he (J : UnitaryTuple q) (hj : J ∈ bad) (y : Σ _ : UnitaryTuple q, UnitaryCuspInsertion K)
      (hy : y ∈ witness J) : y ∈ W.sigma E ∧ event J y * N⁻¹ ≤ cost y := by
    obtain ⟨M, t⟩ := y
    obtain ⟨ht, hn, hP, hv, hJ, hwt⟩ := hrec J hj ⟨M, t⟩ hy
    obtain ⟨hr, hm, hN, hA⟩ := hB X (fun i ↦ (hx i).1) c t.1 hP t.2 hv M
      (hJ ▸ (hcover J hj).1)
    refine ⟨Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
      (mem_normWindow _ _ _).mpr (hm i), Finset.mem_filter.mpr ⟨ht, hn, hP, hv, hr⟩⟩, ?_⟩
    calc
      _ ≤ contact M t * N⁻¹ := mul_le_mul_of_nonneg_right hwt (inv_nonneg.mpr hn')
      _ ≤ contact M t * (D * (∏ p ∈ t.1, (p : ℝ)⁻¹) * w M) :=
        mul_le_mul_of_nonneg_left (hN.trans hA) (hc M t)
      _ = cost ⟨M, t⟩ := by dsimp only [cost]; ring
  let U := bad.sigma witness
  let f (z : Σ J : UnitaryTuple q, (Σ _ : UnitaryTuple q, UnitaryCuspInsertion K)) := z.2
  have hinj : Set.InjOn f (↑U : Set _) := by
    rintro ⟨J, y⟩ hj ⟨L, z⟩ hL eq
    change y = z at eq
    subst z
    obtain ⟨hj, hy⟩ := Finset.mem_sigma.mp hj
    obtain ⟨hL, hz'⟩ := Finset.mem_sigma.mp hL
    have hJL := (hrec J hj y hy).2.2.2.2.1.trans (hrec L hL y hz').2.2.2.2.1.symm
    cases hJL
    rfl
  change (∑ J ∈ bad, weight J) / N ≤ _
  rw [div_eq_mul_inv, Finset.sum_mul]
  calc
    _ ≤ ∑ z ∈ U, cost (f z) := by
      unfold U
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun J hj ↦ ?_
      refine (mul_le_mul_of_nonneg_right (hcover J hj).2 (inv_nonneg.mpr hn')).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y hy ↦ (he J hj y hy).2
    _ ≤ ∑ y ∈ W.sigma E, cost y := by
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr ?_)
        fun y _ _ ↦ hcost y
      intro z hz'
      obtain ⟨hj, hy⟩ := Finset.mem_sigma.mp hz'
      exact (he z.1 hj z.2 hy).1
    _ ≤ ∑ M ∈ W, D * w M * B ^ (-δ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun M hm ↦ ?_
      dsimp only [cost]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsav M fun i ↦
        (mem_normWindow _ _ _).mp (Fintype.mem_piFinset.mp hm i)) (mul_nonneg hD.le (hw M))
    _ ≤ D * (H * (1 + Real.log B) ^ n) * B ^ (-δ) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hsum B X hb fun i ↦ (hx i).2) hD.le)
        (Real.rpow_nonneg (zero_le_one.trans hb) _)
    _ = D * H * ((1 + Real.log B) ^ n * B ^ (-δ)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (D * H)]
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hD.le hH.le)

end Manin
