import Manin.UnitaryActualCuspPartial
import Manin.UnitaryMarkEnlarged
import Manin.UnitaryPlace
import Mathlib.Algebra.GeomSum

/-! Provisional A85. Proposition 27.1, arXiv:2612.37749v1, §27 lines 6456–6463.

For a fixed residual tuple, group one-prime insertions by dyadic interval and
apply the chart estimate separately for each label. The complement is bounded
using the number of labelled places. A geometric series bounds the interval sum.
The geometric application must supply a common residual lattice, the index and
gap comparisons, the chart model and the averaged estimate, and control the
discarded mass. For a singleton at label i, the upper bound p ≤ 2 Xᵢ follows
only after reconstructing an actual witness in the original box. Its i-th
ideal norm equals p times the residual norm, which is at least one. The
enlarged insertion family R may be empty outside geometric applicability.

To use A83, split the witnesses by the deletion rule in lines 6439–6443.
Use A85 for a single deficient p ≥ B^δ and A84 when smaller primes are
accumulated to reach B^δ. Singleton cardinality alone does not establish
the large-prime hypotheses. For any common exponent strictly between zero
and min(δ/4, δ * min(ε, 1)/2), the factor two from adding both savings
is absorbed for sufficiently large B before applying A83. -/

namespace Manin

open Filter NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) {S : Finset ℕ} {δ ζ ε C D : ℝ}

/-- One rational prime and one labelled degree-one place, with no box or class test. -/
noncomputable def unitaryCuspSingle (u : Σ _ : ℕ, UnitaryPlace K) : UnitaryCuspInsertion K :=
  ⟨{u.1}, fun _ ↦ u.2⟩

omit [Fintype ι] in
private theorem cusp_single_injective :
    Function.Injective (unitaryCuspSingle (K := K)) := by
  rintro ⟨p, v⟩ ⟨r, w⟩ h
  have hpr : p = r := by simpa [unitaryCuspSingle] using congrArg Sigma.fst h
  subst r
  have hvw : v = w := by
    have hf := (Sigma.mk.inj_iff.mp h).2.eq
    exact congrFun hf ⟨p, Finset.mem_singleton_self p⟩
  rw [hvw]

/-- The full interval before any choice of deletion witnesses. The prime is
outside both the fixed exceptional set and the support of the residual tuple. -/
noncomputable def unitaryCuspLargeBlock (S : Finset ℕ) (M : UnitaryTuple q) (n : ℕ) :
    Finset (Σ _ : ℕ, UnitaryPlace K) :=
  ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter fun p ↦
    p.Prime ∧ p ∉ S ∧ ¬ p ∣ unitaryTupleNorm q M).sigma (unitaryLinearPlaces K)

private theorem cusp_large_card (M : UnitaryTuple q) (n : ℕ) :
    ((unitaryCuspLargeBlock q S M n).card : ℝ) ≤
      (2 : ℝ) ^ n * ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) := by
  let d := ∑ i, Module.finrank ℚ (K i)
  have h : (unitaryCuspLargeBlock q S M n).card ≤ 2 ^ n * d := by
    rw [unitaryCuspLargeBlock, Finset.card_sigma]
    calc
      _ ≤ ∑ _p ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), d := by
        refine (Finset.sum_le_sum (g := fun _ ↦ d) fun p _ ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            Nat.zero_le _)
        exact (Finset.card_filter_le _ _).trans (unitary_places_card K p)
      _ = _ := by simp [Nat.card_Ico, pow_succ', two_mul]
  exact_mod_cast h

private theorem cusp_large_tail {B τ : ℝ} (hb : 0 < B) (ht : 0 < τ) (N : Finset ℕ)
    (hN : ∀ n ∈ N, B ^ δ ≤ 2 * (2 : ℝ) ^ n) :
    (∑ n ∈ N, ((2 : ℝ) ^ n) ^ (-τ)) ≤
      ((2 : ℝ) ^ (-τ))⁻¹ / (1 - (2 : ℝ) ^ (-τ)) * B ^ (-(δ * τ)) := by
  let z := (2 : ℝ) ^ (-τ)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos ht)
  have hp : 0 ≤ z⁻¹ / (1 - z) := div_nonneg (inv_nonneg.mpr hz.le) (sub_nonneg.mpr hz'.le)
  rcases N.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    exact mul_nonneg hp (Real.rpow_nonneg hb.le _)
  let m := N.min' h
  have hm : z ^ m ≤ z⁻¹ * B ^ (-(δ * τ)) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hb δ)
      (hN m (Finset.min'_mem _ _)) (neg_nonpos.mpr ht.le)
    rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hb.le, mul_neg] at hpow
    apply (le_inv_mul_iff₀ hz).mpr
    unfold z
    rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-τ), Real.rpow_natCast_mul zero_le_two]
    exact hpow
  have hsub : N ⊆ Finset.Ico m (N.max' h + 1) := fun n hn ↦
    Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hn, Nat.lt_succ_of_le (Finset.le_max' _ _ hn)⟩
  calc
    _ = ∑ n ∈ N, z ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      unfold z
      rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-τ), Real.rpow_natCast_mul zero_le_two]
    _ ≤ ∑ n ∈ Finset.Ico m (N.max' h + 1), z ^ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hz.le _
    _ ≤ z ^ m / (1 - z) := geom_sum_Ico_le_of_lt_one hz.le hz'
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hm (sub_nonneg.mpr hz'.le)

private theorem cusp_large_interval (hC : 0 ≤ C) (hD : 0 ≤ D)
    (M : UnitaryTuple q) (n : ℕ) (hx : Real.exp 1 ≤ (2 : ℝ) ^ n)
    (chart : (Σ _ : ℕ, UnitaryPlace K) → ℝ) (contact : UnitaryCuspInsertion K → ℝ)
    (hc : ∀ t, 0 ≤ contact t)
    (hchart : ∀ u, 0 ≤ chart u)
    (hcost : ∀ u ∈ unitaryCuspLargeBlock q S M n,
      contact (unitaryCuspSingle u) ≤ chart u + D / u.1)
    (havg : ∀ i : ι, Real.log ((2 : ℝ) ^ n) / (2 : ℝ) ^ n *
      (∑ u ∈ (unitaryCuspLargeBlock q S M n).filter (fun u ↦ u.2.1 = i), chart u) ≤
        C * ((2 : ℝ) ^ n) ^ (-ε)) :
    (∑ u ∈ unitaryCuspLargeBlock q S M n, (u.1 : ℝ)⁻¹ * contact (unitaryCuspSingle u)) ≤
      ((Fintype.card ι : ℝ) * C + ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) * D) *
        ((2 : ℝ) ^ n) ^ (-(min ε 1)) := by
  let x := (2 : ℝ) ^ n
  let W := unitaryCuspLargeBlock q S M n
  let d := ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ)
  have hx' : 0 < x := by unfold x; positivity
  have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx').mpr hx
  have hx1 : 1 ≤ x := one_le_pow₀ one_le_two
  have hchartSum : x⁻¹ * (∑ u ∈ W, chart u) ≤
      (Fintype.card ι : ℝ) * C * x ^ (-ε) := by
    rw [← Finset.sum_fiberwise W (fun u ↦ u.2.1) chart, Finset.mul_sum, mul_assoc]
    calc
      _ ≤ ∑ _i : ι, C * x ^ (-ε) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun u _ ↦ hchart u)).trans
          (havg i)
        rw [← one_div]
        exact div_le_div_of_nonneg_right hl hx'.le
      _ = _ := by simp
  have hcomp : (W.card : ℝ) * (x⁻¹ * (D / x)) ≤ d * D * x ^ (-1 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (cusp_large_card (S := S) q M n)
      (mul_nonneg (inv_nonneg.mpr hx'.le) (div_nonneg hD hx'.le))).trans_eq ?_
    rw [Real.rpow_neg_one]
    change x * d * (x⁻¹ * (D / x)) = d * D * x⁻¹
    field_simp
    ring
  calc
    _ ≤ ∑ u ∈ W, (x⁻¹ * chart u + x⁻¹ * (D / x)) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hp : x ≤ (u.1 : ℝ) := by
        unfold x
        exact_mod_cast (Finset.mem_Ico.mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hu).1).1).1
      rw [← mul_add]
      refine mul_le_mul (inv_anti₀ hx' hp)
        ((hcost u hu).trans (add_le_add_left (div_le_div_of_nonneg_left hD hx' hp) _))
        (hc _) (inv_nonneg.mpr hx'.le)
    _ ≤ (Fintype.card ι : ℝ) * C * x ^ (-ε) + d * D * x ^ (-1 : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add hchartSum hcomp
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
          (neg_le_neg (min_le_left _ _))) (mul_nonneg (Nat.cast_nonneg _) hC))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
          (neg_le_neg (min_le_right _ _))) (mul_nonneg (Nat.cast_nonneg _) hD))

private theorem cusp_large_single (M : UnitaryTuple q) (t : UnitaryCuspInsertion K)
    (ht : unitaryCuspEligible q S M t) (hone : t.1.card = 1) :
    ∃ u ∈ unitaryCuspLargeBlock q S M (∑ p ∈ t.1, Nat.log 2 p), t = unitaryCuspSingle u := by
  obtain ⟨P, v⟩ := t
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hone
  let a : ↥({p} : Finset ℕ) := ⟨p, Finset.mem_singleton_self p⟩
  have hp := ht.2.1 p (Finset.mem_singleton_self p)
  refine ⟨⟨p, v a⟩, ?_, ?_⟩
  · rw [Finset.sum_singleton, unitaryCuspLargeBlock, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_Ico]
    exact ⟨⟨⟨Nat.pow_log_le_self 2 hp.1.ne_zero, Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) p⟩, hp.1, hp.2, ht.2.2.2.2 p (Finset.mem_singleton_self p)⟩,
      ht.2.2.1 a⟩
  · have hv : v = fun _ ↦ v a := by
      funext b
      have hba : b = a := Subtype.ext (Finset.mem_singleton.mp b.2)
      rw [hba]
    exact congrArg (Sigma.mk ({p} : Finset ℕ)) hv

/-- Supply the large-prime branch of the insertion estimate in A83. The chart
hypothesis is normalized as in the averaged estimate, with domination included
in the constant. It is taken on full intervals, before witness selection. -/
theorem unitary_actual_cusp_large_insertion (hd : 0 < δ) (he : 0 < ε)
    (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∀ᶠ B : ℝ in atTop, ∀ (M : UnitaryTuple q) (R : Finset (UnitaryCuspInsertion K))
      (contact : UnitaryCuspInsertion K → ℝ) (chart : (Σ _ : ℕ, UnitaryPlace K) → ℝ),
      (∀ t, 0 ≤ contact t) → (∀ u, 0 ≤ chart u) →
      (∀ t ∈ R.filter (unitaryCuspEligible q S M), t.1.card = 1 ∧
        B ^ δ ≤ (∏ p ∈ t.1, (p : ℝ)) ∧ (∏ p ∈ t.1, (p : ℝ)) ≤ 2 * B ^ (1 / ζ)) →
      (∀ n : ℕ, B ^ δ ≤ 2 * (2 : ℝ) ^ n → (2 : ℝ) ^ n ≤ 2 * B ^ (1 / ζ) →
        (∀ u ∈ unitaryCuspLargeBlock q S M n,
          contact (unitaryCuspSingle u) ≤ chart u + D / u.1) ∧
        (∀ i : ι, Real.log ((2 : ℝ) ^ n) / (2 : ℝ) ^ n *
          (∑ u ∈ (unitaryCuspLargeBlock q S M n).filter (fun u ↦ u.2.1 = i), chart u) ≤
            C * ((2 : ℝ) ^ n) ^ (-ε))) →
      (∑ t ∈ R.filter (unitaryCuspEligible q S M),
        (∏ p ∈ t.1, (p : ℝ)⁻¹) * contact t) ≤ B ^ (-(δ * min ε 1 / 2)) := by
  let τ := min ε 1
  let A := (Fintype.card ι : ℝ) * C + ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) * D
  let L := ((2 : ℝ) ^ (-τ))⁻¹ / (1 - (2 : ℝ) ^ (-τ))
  have ht : 0 < τ := lt_min he zero_lt_one
  have hA : 0 ≤ A := by unfold A; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (2 * Real.exp 1)),
    (tendsto_rpow_atTop (half_pos (mul_pos hd ht))).eventually
      (eventually_ge_atTop (A * L))] with B hb hB hL
  intro M R contact chart hc hchart hR havg
  let V := R.filter (unitaryCuspEligible q S M)
  let key := fun t : UnitaryCuspInsertion K ↦ ∑ p ∈ t.1, Nat.log 2 p
  let N := V.image key
  let f := fun t : UnitaryCuspInsertion K ↦ (∏ p ∈ t.1, (p : ℝ)⁻¹) * contact t
  have hN (n : ℕ) (hn : n ∈ N) :
      B ^ δ ≤ 2 * (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n ≤ 2 * B ^ (1 / ζ) := by
    obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨u, hu, heq⟩ := cusp_large_single q M t (Finset.mem_filter.mp ht').2 (hR t ht').1
    have hp := (Finset.mem_filter.mp (Finset.mem_sigma.mp hu).1).2.1
    have hbounds := (hR t ht').2
    unfold key
    rw [heq] at hbounds ⊢
    simp only [unitaryCuspSingle, Finset.prod_singleton, Finset.sum_singleton] at hbounds ⊢
    obtain ⟨_, hl, hh⟩ := unitary_mark_endpoint_bounds hp
    exact ⟨hbounds.1.trans hh.le, hl.trans hbounds.2⟩
  calc
    _ = ∑ n ∈ N, ∑ t ∈ V.filter (fun t ↦ key t = n), f t :=
      (Finset.sum_fiberwise_of_maps_to (fun t ht' ↦ Finset.mem_image_of_mem key ht') f).symm
    _ ≤ ∑ n ∈ N, A * ((2 : ℝ) ^ n) ^ (-τ) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      let W := unitaryCuspLargeBlock q S M n
      have hsub : V.filter (fun t ↦ key t = n) ⊆ W.image unitaryCuspSingle := by
        intro t ht'
        obtain ⟨ht'', hk⟩ := Finset.mem_filter.mp ht'
        obtain ⟨u, hu, heq⟩ :=
          cusp_large_single q M t (Finset.mem_filter.mp ht'').2 (hR t ht'').1
        unfold key at hk
        rw [hk] at hu
        exact Finset.mem_image.mpr ⟨u, hu, heq.symm⟩
      have hbound := hN n hn
      have hx : Real.exp 1 ≤ (2 : ℝ) ^ n := by linarith [hbound.1]
      obtain ⟨hcost, hmean⟩ := havg n hbound.1 hbound.2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (hc t)).trans ?_
      rw [Finset.sum_image cusp_single_injective.injOn]
      simpa only [f, unitaryCuspSingle, Finset.prod_singleton] using
        cusp_large_interval q hC hD M n hx chart contact hc hchart hcost hmean
    _ ≤ A * (L * B ^ (-(δ * τ))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (cusp_large_tail hb ht N (fun n hn ↦ (hN n hn).1)) hA
    _ ≤ B ^ (-(δ * τ / 2)) := by
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hb.le _)).trans_eq ?_
      rw [← Real.rpow_add hb, show δ * τ / 2 + -(δ * τ) = -(δ * τ / 2) by ring]

end Manin
