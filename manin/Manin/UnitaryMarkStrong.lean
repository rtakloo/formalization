import Manin.UnitaryMarkBlockCollision
import Manin.UnitaryMarkFinalException

/-! Provisional A127. arXiv:2612.37749v1, §§33–34, lines 7743–7819 and 7841–7860.
The initial depth estimate, the comparisons on fixed dyadic blocks and the
forgetting estimate control the terminal depth on the same grid. -/

namespace Manin

open NumberField Real Filter Topology
open scoped Classical nonZeroDivisors

variable {ι α κ σ τ : Type} [Fintype ι] [Fintype α] [Fintype κ] [Fintype σ] [Fintype τ]
    [Nonempty κ] {B E : Type} [Field B] [NumberField B] [Field E] [NumberField E]
    [IsGalois ℚ E] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Algebra B (K i)] {S : Finset ℕ} {N : ℕ} {block : α → ℕ} {δ ζ : ℝ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (hs : ∀ i, UnitaryRaySupport (q i) S)
    (g : UnitaryFixed E S N block) (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ)
    {A : UnitaryPlace K → Type} [∀ b, Fintype (A b)] (w : UnitaryPlaceWeights A)
    (f : ∀ J : UnitaryTuple q, (∀ b : ↥(unitaryActiveContacts q hs J), A b.val) → κ → ℝ)
    (excluded : UnitaryTuple q → Finset ℕ) (factor : α → κ) (label : α → ι)
    (pick : ∀ p ∈ unitarySplit E \ (S : Set ℕ), UnitaryMarking B q S p)

/-- The fixed-block estimate for the actual round lists. The constants
are common to the grid, the factor and all intervening deletions.

For an arbitrary factor map the premise includes empty active lists. In the
paper each factor has a distinguished last slot in its fibre, retained since
all deletions occur after the active round. The geometric application must
identify the contact samples with their weights and show that the collision-free
test lies in §32's `F₀`. The tests of all partial restorations include every
subset of the ordinary slots before the last contact. The other partial tests
give a further restriction. -/
def UnitaryRestrictedRoundComparisons (ζ : ℝ) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∃ s₀ : ℝ, ∀ᶠ L : ℝ in atTop,
    ∀ (m : ℕ) (s : ℝ), 0 < s → s₀ ≤ s → s * (1 + unitaryScaleBeta N / 2)^m =
      (1 - unitaryScaleBeta N) * log L →
    ∀ V : UnitaryMarkWindows K S (Fin m × α),
      V.label = (fun a ↦ label a.2) →
      V.window = (fun a ↦ unitaryFixedSlot g L
        (s * (1 + unitaryScaleBeta N / 2)^a.1.val) a.2) →
      UnitaryMarkCompatible q pick V →
      ∀ X, UnitaryMargins ℓ ζ (exp L) X →
        ∀ k < m, ∀ (i : κ) (D : Finset (Fin m × α)), (∀ j ∈ D, k < j.1.val) →
          UnitaryRestrictedFactorComparison (unitaryFactorSlots V factor k i D)
            q hs w f excluded i X
            (L * exp (-(s * (1 + unitaryScaleBeta N / 2)^k)))
            (L * exp (-(s * (1 + unitaryScaleBeta N / 2)^(k + 1))))
            (H * unitaryFactorError N s L k)

variable (mesh : UnitaryMarkMesh τ δ) {a₀ b₀ : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a₀ i) (b₀ i))
    [Algebra B E] (R : ι → Type) [∀ i, Field (R i)] [∀ i, NumberField (R i)]
    [∀ i, Algebra (K i) (R i)] [∀ i, Algebra (R i) E]
    (ha : ∀ i, UnitaryArtin (q i) (R i))

include h hp hi mesh in
/-- The bounded number of initial deletions fixes the inner tolerance.
The summed round error then tends to zero at that tolerance, uniformly in
the classes and box scales. The final window uses the same chosen places. -/
theorem unitary_mark_terminal_strong (ht : UnitaryChebotarev) (hz : 0 < ζ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hpre : UnitaryPreliminaryDepth q I ℓ (ζ / 2)
      (unitaryContactDepthLaw q hs w (unitaryFactorMaximum q hs f)))
    {c₀ : ℝ} (hc : 0 ≤ c₀)
    (hlip : ∀ (m : ℕ) (V : UnitaryMarkWindows K S (Fin m × α)),
      UnitaryMarkCompatible q (unitaryMarkingChoice (E := E) B R ha hs) V →
      ∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryContactLipschitz q hs w f V I c X c₀)
    {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hsup : ∀ᶠ L : ℝ in atTop, ∀ X, UnitaryMargins ℓ (ζ / 2) (exp L) X →
      ∀ M : UnitaryTuple q, unitaryFree q M →
        (unitaryTupleNorm q M : ℝ) ≤ 2 ^ Fintype.card ι * unitaryVolume X →
        ((excluded M).card : ℝ) ≤ D₀ * L / log 2)
    (hcomp : UnitaryRestrictedRoundComparisons q hs g ℓ w f excluded factor label
      (unitaryMarkingChoice (E := E) B R ha hs) (ζ / 2)) :
    UnitaryTerminalStrong q I ℓ (unitaryContactDepthLaw q hs w (unitaryFactorMaximum q hs f))
      N ζ ∧
    ∀ᶠ L : ℝ in atTop, ∃ W : UnitaryMarkWindows K S α,
      W.label = label ∧
      (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) ∧
      UnitaryMarkCompatible q (unitaryMarkingChoice (E := E) B R ha hs) W := by
  let r := 1 + unitaryScaleBeta N / 2
  have hr : 1 < r := lt_add_of_pos_right _ (half_pos (unitary_beta_range N).1)
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (r / 0.9) hr
  have hd' : r < 0.9 * r ^ d := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.9)).mp hd
  have hdpos : 0 < d := by
    by_contra h'
    rw [show d = 0 by omega, pow_zero] at hd'
    exact (not_lt_of_ge (show 0.9 * 1 ≤ (1 : ℝ) by norm_num)) (hr.trans hd')
  obtain ⟨H, hH, s₀, hcompare⟩ := hcomp
  obtain ⟨p₀, hp₀, hcap⟩ := unitary_block_weight_cap (K := K) g ht
  have hrate := unitary_block_collision_rate (Fintype.card α) (unitary_beta_range N).1 p₀ D₀
  obtain ⟨_, _, _, m, s, _, C₀, M, _, _, _, hC₀, hM, _, _, hs', herr, hgrid⟩ :=
    unitary_mark_handoff_diagonal (B := B) q I hs g ℓ mesh h hp hi R ha ht
      (half_pos hz) hδ hδ' label _ hpre hd'
  constructor
  · intro η hη
    let A₀ : ℝ := 2 ^ (d * Fintype.card α) + 1
    have hA : 0 < A₀ := by dsimp [A₀]; positivity
    let ε := min (1 / (2 * (c₀ + 1))) (η / (2 * A₀))
    have he : 0 < ε := lt_min (by positivity) (by positivity)
    have hε : c₀ * ε ≤ 1 / 2 := by
      have hb : ε ≤ 1 / (2 * (c₀ + 1)) := min_le_left _ _
      rw [le_div_iff₀ (by positivity)] at hb
      linarith only [hb, he]
    have hsmall : A₀ * ε ≤ η / 2 := by
      have hb : ε ≤ η / (2 * A₀) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at hb
      rw [mul_comm ε, mul_assoc] at hb
      exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr hb
    let P := (Fintype.card κ : ℝ) * 2 ^ ((d - 1) * Fintype.card α) *
      ((1 + ε) * M * (C₀ * (H + 1)))
    have hsum := herr.const_mul P
    rw [mul_zero] at hsum
    filter_upwards [hgrid ε he, hcompare, hsup, hs'.eventually (eventually_ge_atTop s₀),
      hcap, hrate, eventually_gt_atTop (0 : ℝ), hsum.eventually (gt_mem_nhds (half_pos hη))]
      with L hL hcompL hsupL hsL hcapL hrateL hpos hsumL
    obtain ⟨_, _, hspos, hend, _, V, _, hv, _, hV, _, hcompat, _, hround, hinit, _⟩ := hL
    intro c X hx
    have hb := unitary_mark_boost_bound q hs w f excluded V factor I c X ℓ
      hround.2.1 hdpos hc hε he.le hpos hM.le hC₀.le (add_nonneg hH zero_le_one)
      (hlip _ V hcompat c X)
      (fun k hk i D hD ↦ (hround.2.2.2 c X hx).2 k hk (fun a ↦ factor a = i) D hD)
      (fun k hk i D hD ↦ by
        let a := unitaryFactorSlots V factor k i D
        let T := {j // unitaryActive k (fun b ↦ factor b = i) (unitaryFactorDeleted D) j}
        let slot : T → α := fun j ↦ j.val.val.2
        have hw (j : T) : a.window j = unitaryFixedSlot g L (s L * r ^ k) (slot j) := by
          change V.window j.val.val = _
          rw [hV]
          exact congrArg (fun n ↦ unitaryFixedSlot g L (s L * r ^ n) (slot j)) j.property.1
        have ht' : s L * r ^ k ≤ (1 - unitaryScaleBeta N) * log L :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hk.le) hspos.le).trans_eq hend
        have hcap' := hcapL _ (mul_nonneg hspos.le (pow_nonneg (zero_le_one.trans hr.le) k))
          ht' T slot a hw
        have hafter : ∀ j ∈ D, k < j.1.val := fun j hj ↦ (Finset.mem_filter.mp (hD hj)).2.1
        exact unitary_factor_comparison_round a q hs w f excluded i X hpos hp₀ hD₀
          (unitary_active_card k (fun b ↦ factor b = i) (unitaryFactorDeleted D))
          hrateL hcap' (hsupL X hx)
          (hcompL _ _ hspos hsL hend V hv hV hcompat X hx k hk i D hafter))
      (hround.1.2.2 c X hx).2.1 (hinit c X hx).2
    refine hb.trans ?_
    change A₀ * ε + P * unitaryBoostError N (m L) (s L) L ≤ η
    have htail : P * unitaryBoostError N (m L) (s L) L < η / 2 := hsumL
    exact (add_le_add hsmall htail.le).trans_eq (add_halves η)
  · filter_upwards [hgrid 1 zero_lt_one] with L hL
    obtain ⟨_, _, _, _, _, _, W, _, hw, _, hW, _, hw', _⟩ := hL
    exact ⟨W, hw, hW, hw'⟩

end Manin
