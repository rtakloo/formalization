import Manin.UnitaryMarkBoost
import Manin.UnitaryMarkFinalCollision

/-! A126. arXiv:2612.37749v1, §§32–33, lines 6551–6557, 7404–7426,
7705–7718, 7725–7740 and 7805–7813. For fixed background and dyadic
blocks the restricted test retains the full law. The extra charge for
the excluded support uses the same prime weights. -/

namespace Manin

open NumberField Real Filter Topology
open scoped Classical nonZeroDivisors

variable {ι β : Type} [Fintype ι] [Fintype β] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (a : UnitaryMarkWindows K S β) {z : β → ℝ}

private theorem block_marginal (hz : z ∈ unitaryMarkBlocks a) (b : β) (U : Finset ℕ) :
    (∑ x ∈ unitaryBlockChoices a z, unitaryBlockProbability a z x *
      (if (x b).val ∈ U then 1 else 0)) =
    ∑ p ∈ unitaryBlockPrimes a b (z b), 1 / ((p.val : ℝ) * unitaryBlockMass a b (z b)) *
      (if p.val ∈ U then 1 else 0) := by
  let f (j : β) (p : ↥(a.window j)) := 1 / ((p.val : ℝ) * unitaryBlockMass a j (z j))
  let g (j : β) (p : ↥(a.window j)) : ℝ :=
    f j p * (if j = b then (if p.val ∈ U then 1 else 0) else 1)
  have hn (j : β) : ∑ p ∈ unitaryBlockPrimes a j (z j), f j p = 1 := by
    simp_rw [f, one_div, mul_inv]
    rw [← Finset.sum_mul, ← unitaryBlockMass, mul_inv_cancel₀ (unitary_block_pos a hz j).2.ne']
  calc
    _ = ∑ x ∈ unitaryBlockChoices a z, ∏ j, g j (x j) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold g
      rw [Finset.prod_mul_distrib, Finset.prod_eq_single (f := fun j ↦
        if j = b then (if (x j).val ∈ U then (1 : ℝ) else 0) else 1) b]
      · simp [unitaryBlockProbability, f]
      · intro j _ hj
        simp [hj]
      · simp
    _ = ∏ j, ∑ p ∈ unitaryBlockPrimes a j (z j), g j p :=
      (Finset.prod_univ_sum _ g).symm
    _ = _ := by
      rw [Finset.prod_eq_single b]
      · simp [g, f]
      · intro j _ hj
        simp [g, hj, hn]
      · simp

/-- The support is fixed for the entire draw. The union bound counts slots,
including repeated labels, with no conditioning on the remaining primes. -/
theorem unitary_block_collision (hz : z ∈ unitaryMarkBlocks a) (U : Finset ℕ)
    {R : ℝ} (hR : 0 ≤ R)
    (hcap : ∀ j, ∀ p ∈ unitaryBlockPrimes a j (z j),
      1 / ((p.val : ℝ) * unitaryBlockMass a j (z j)) ≤ R) :
    (∑ x ∈ unitaryBlockChoices a z, unitaryBlockProbability a z x *
      (if Disjoint (unitaryMarkPrimes a x) U then 0 else 1)) ≤
      (Fintype.card β : ℝ) * ((U.card : ℝ) * R) := by
  calc
    _ ≤ ∑ x ∈ unitaryBlockChoices a z, ∑ j, unitaryBlockProbability a z x *
        (if (x j).val ∈ U then 1 else 0) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ ↦
        one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (unitary_block_pos a hz j).2.le))
      have hp (j : β) : 0 ≤ (if (x j).val ∈ U then (1 : ℝ) else 0) := by split <;> norm_num
      split
      · exact Finset.sum_nonneg fun j _ ↦ hp j
      · rename_i hd
        obtain ⟨p, hp', hu⟩ := Finset.not_disjoint_iff.mp hd
        obtain ⟨j, rfl⟩ := (unitary_mem_mark_primes a x).mp hp'
        exact (if_pos hu).symm.trans_le (Finset.single_le_sum (fun j _ ↦ hp j)
          (Finset.mem_univ j))
    _ ≤ ∑ _j : β, (U.card : ℝ) * R := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [block_marginal a hz]
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      let T := (unitaryBlockPrimes a j (z j)).filter fun p ↦ p.val ∈ U
      have ht : T.card ≤ U.card := by
        rw [← Finset.card_image_of_injective T Subtype.val_injective]
        exact Finset.card_le_card fun p hp ↦ by
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
          exact (Finset.mem_filter.mp hr).2
      refine (Finset.sum_le_sum fun p hp ↦ hcap j p (Finset.mem_filter.mp hp).1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hR
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- A product bound on the union of the excluded supports suffices. -/
theorem unitary_excluded_card (U : Finset ℕ) {D L : ℝ} (hp : ∀ p ∈ U, p.Prime)
    (hU : (∏ p ∈ U, (p : ℝ)) ≤ exp (D * L)) : (U.card : ℝ) ≤ D * L / log 2 := by
  have h : (2 : ℝ) ^ U.card ≤ ∏ p ∈ U, (p : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ ↦ zero_le_two)
      fun p hp' ↦ by exact_mod_cast (hp p hp').two_le
  have hl := log_le_log (show 0 < (2 : ℝ) ^ U.card by positivity) (h.trans hU)
  rw [log_pow, log_exp] at hl
  exact (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr hl

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {α : Type} [Fintype α] {block : α → ℕ} (g : UnitaryFixed E S N block)

/-- Full dyadic blocks in the fixed grid. The same constant works for
every round, since the lower endpoint is at least exp(L^β*). -/
theorem unitary_block_weight_cap (ht : UnitaryChebotarev) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ L : ℝ in atTop, ∀ s : ℝ, 0 ≤ s →
      s ≤ (1 - unitaryScaleBeta N) * log L →
      ∀ (τ : Type) [Fintype τ] (slot : τ → α) (a : UnitaryMarkWindows K S τ),
        (∀ j, a.window j = unitaryFixedSlot g L s (slot j)) →
      ∀ z ∈ unitaryMarkBlocks a, ∀ j, ∀ p ∈ unitaryBlockPrimes a j (z j),
        1 / ((p.val : ℝ) * unitaryBlockMass a j (z j)) ≤
          2 / c₀ * (L ^ unitaryScaleBeta N / exp (L ^ unitaryScaleBeta N)) := by
  obtain ⟨c₀, hc₀, hc⟩ := unitary_mesh_contact ht g (fun _ : Unit ↦ 1) (fun _ ↦ 2)
    (fun _ ↦ le_rfl) (fun _ ↦ one_lt_two) (fun _ ↦ le_rfl)
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (1 : ℝ)] with L hL h₁
  intro s hs hf τ _ slot a ha z _ j p hp
  have he := (Finset.mem_filter.mp hp).2
  have hp' := Eq.mp (congrArg (fun U : Finset ℕ ↦ p.val ∈ U) (ha j)) p.property
  have hq := unitary_mark_mesh_endpoint hp'
  rw [he] at hq
  obtain ⟨hsub, _, hcap, _⟩ := hL s hs hf (slot j) (z j) hq ()
  simp only [one_mul] at hsub hcap
  have hq' := unitary_mesh_lower (zero_lt_one.trans_le h₁) hs hf hq
  have h₀ := exp_le_exp.mpr (one_le_rpow h₁ (unitary_beta_range N).1.le)
  have hlog : log (z j) / z j ≤ L ^ unitaryScaleBeta N / exp (L ^ unitaryScaleBeta N) := by
    simpa only [log_exp] using log_div_self_antitoneOn h₀ (h₀.trans hq') hq'
  let W := unitaryWindow (unitarySplit E \ (S : Set ℕ)) (z j) (2 * z j)
  have hW : unitaryBlockMass a j (z j) = unitaryMass W := by
    obtain ⟨n, hn⟩ := hq.1
    rw [hn, unitary_block_mass_eq]
    apply congrArg unitaryMass
    refine Finset.ext fun r ↦ ?_
    rw [Finset.mem_filter, ← hn]
    constructor
    · rintro ⟨hr, hl, hu⟩
      rw [ha j] at hr
      obtain ⟨Q, _, h⟩ := unitary_mesh_block hr
      obtain ⟨hn', hsplit, _, _⟩ := unitary_mem_window.mp h
      exact unitary_mem_window.mpr ⟨hn', hsplit, hl, hu⟩
    · intro hr
      obtain ⟨_, _, hl, hu⟩ := unitary_mem_window.mp hr
      exact ⟨(ha j).symm ▸ hsub hr, hl, hu⟩
  have hpW : p.val ∈ W := by
    obtain ⟨Q, _, hr⟩ := unitary_mesh_block hp'
    obtain ⟨hn, hsplit, _, _⟩ := unitary_mem_window.mp hr
    have hb := (unitary_mark_endpoint_bounds (a.eligible j _ p.property).1).2
    rw [he] at hb
    exact unitary_mem_window.mpr ⟨hn, hsplit, hb.1, hb.2⟩
  refine le_trans ?_ ((hcap p.val).trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
  rw [unitaryContactWeight, if_pos hpW, hW, one_div, mul_inv, div_eq_mul_inv]

/-- The explicit collision bound is eventually smaller than the second
term of the joint comparison error. -/
theorem unitary_block_collision_rate (k : ℕ) {b : ℝ} (hb : 0 < b) (c₀ D : ℝ) :
    ∀ᶠ L : ℝ in atTop, unitaryFinalCollisionBound k b c₀ D L ≤ L ^ (-b) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / b + 1 + 1)
    1 zero_lt_one).comp (tendsto_rpow_atTop hb)).const_mul ((k : ℝ) * (D / log 2 * (2 / c₀)))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℝ)] with L hL h₀
  have h' : unitaryFinalCollisionBound k b c₀ D L * L ^ b < 1 := by
    simp only [Function.comp_apply, unitaryFinalCollisionBound] at hL ⊢
    rw [neg_one_mul, exp_neg, rpow_add (rpow_pos_of_pos h₀ _),
      rpow_add (rpow_pos_of_pos h₀ _), rpow_one, ← rpow_mul h₀.le, one_div,
      mul_inv_cancel₀ hb.ne', rpow_one] at hL
    exact lt_of_eq_of_lt (by ring) hL
  rw [rpow_neg h₀.le, ← one_div]
  exact (le_div_iff₀ (rpow_pos_of_pos h₀ b)).mpr h'.le

variable {κ : Type} [Fintype κ] [Nonempty κ]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (hs : ∀ i, UnitaryRaySupport (q i) S)
    {A : UnitaryPlace K → Type} [∀ b, Fintype (A b)] (w : UnitaryPlaceWeights A)
    (f : ∀ J : UnitaryTuple q, (∀ b : ↥(unitaryActiveContacts q hs J), A b.val) → κ → ℝ)
    (excluded : UnitaryTuple q → Finset ℕ) (i : κ) (X : ι → ℝ)

/-- The fixed-background §32 comparison on the collision-free restriction.
Identification of the test with the geometric restriction and the Hecke
estimate are inputs. The active prime law is the original full product. -/
def UnitaryRestrictedFactorComparison (t u error : ℝ) : Prop :=
  ∀ z ∈ unitaryMarkBlocks a, ∀ M : UnitaryTuple q, unitaryFree q M →
    (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X →
    (∑ x ∈ unitaryBlockChoices a z, unitaryBlockProbability a z x *
      (if Disjoint (unitaryMarkPrimes a x) (excluded M) then
        unitaryEnlargedTest q a (unitaryFactorMass q hs w f a i t u) x M else 0)) ≤ error

/-- Add the excluded mass with no renormalization. The support bound
is uniform over the enlarged backgrounds in the factor comparison. -/
theorem unitary_factor_comparison_of_restricted {t u e R B : ℝ} (hR : 0 ≤ R)
    (hcap : ∀ z ∈ unitaryMarkBlocks a, ∀ j, ∀ p ∈ unitaryBlockPrimes a j (z j),
      1 / ((p.val : ℝ) * unitaryBlockMass a j (z j)) ≤ R)
    (hsup : ∀ M : UnitaryTuple q, unitaryFree q M →
      (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X →
      ((excluded M).card : ℝ) ≤ B)
    (hcomp : UnitaryRestrictedFactorComparison a q hs w f excluded i X t u e) :
    UnitaryFactorComparison q hs w f excluded i X a t u
      (e + (Fintype.card β : ℝ) * (B * R)) := by
  intro z hz M hf hM
  refine le_trans ?_ (add_le_add (hcomp z hz M hf hM)
    ((unitary_block_collision a hz (excluded M) hR (hcap z hz)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hsup M hf hM) hR)
        (Nat.cast_nonneg _))))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split <;> simp

/-- A common bound for the active lists of a round. The number of slots
may be bounded by the size of the whole round, including inactive factors. -/
theorem unitary_factor_comparison_round {t u s L H c₀ D₀ : ℝ} {k k₀ : ℕ}
    (hL : 0 < L) (hc₀ : 0 < c₀) (hD : 0 ≤ D₀) (hcard : Fintype.card β ≤ k₀)
    (hrate : unitaryFinalCollisionBound k₀ (unitaryScaleBeta N) c₀ D₀ L ≤
      L ^ (-unitaryScaleBeta N))
    (hcap : ∀ z ∈ unitaryMarkBlocks a, ∀ j, ∀ p ∈ unitaryBlockPrimes a j (z j),
      1 / ((p.val : ℝ) * unitaryBlockMass a j (z j)) ≤
        2 / c₀ * (L ^ unitaryScaleBeta N / exp (L ^ unitaryScaleBeta N)))
    (hsup : ∀ M : UnitaryTuple q, unitaryFree q M →
      (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X →
      ((excluded M).card : ℝ) ≤ D₀ * L / log 2)
    (hcomp : UnitaryRestrictedFactorComparison a q hs w f excluded i X t u
      (H * unitaryFactorError N s L k)) :
    UnitaryFactorComparison q hs w f excluded i X a t u
      ((H + 1) * unitaryFactorError N s L k) := by
  let R := 2 / c₀ * (L ^ unitaryScaleBeta N / exp (L ^ unitaryScaleBeta N))
  have hR : 0 ≤ R := by unfold R; positivity
  have h := unitary_factor_comparison_of_restricted a q hs w f excluded i X hR hcap hsup hcomp
  intro z hz M hf hM
  refine (h z hz M hf hM).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ unitaryFinalCollisionBound k₀ (unitaryScaleBeta N) c₀ D₀ L :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (mul_nonneg (div_nonneg (mul_nonneg hD hL.le)
          (log_pos (by norm_num : (1 : ℝ) < 2)).le) hR)
    _ ≤ L ^ (-unitaryScaleBeta N) := hrate
    _ ≤ unitaryFactorError N s L k := by
      unfold unitaryFactorError
      exact (le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right (exp_pos _).le)

end Manin
