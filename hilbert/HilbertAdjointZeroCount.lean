import HilbertAdjointDensityRow
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.Basic

/-! §29, v1 lines 6897–6907. The zeros counted in Thorner–Zaman,
An unconditional GL_n large sieve, arXiv:1906.07717, (1.4), Theorem
1.2, have strict real cutoff and inclusive height. Construct them from
the analytic function and check multiplicities under finite deletion.
The log-free density inequality itself is a literature input. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Finset NumberField
open scoped Classical
set_option maxHeartbeats 1000000

/-- Convergence to the first Dirichlet coefficient uniformly in the
imaginary part, without assuming nonvanishing of the Euler product. -/
theorem adjoint_series_limit {L : ℂ → ℂ} {a : ℕ → ℂ} (ha : a 1 = 1)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (L s)) :
    Tendsto L (comap Complex.re atTop) (𝓝 1) := by
  let G := comap Complex.re atTop
  have hr : Tendsto Complex.re G atTop := tendsto_comap
  have hsum : Summable (fun k => ‖LSeries.term a 2 k‖) :=
    (hs 2 (by norm_num)).summable.norm
  have hlim (k : ℕ) : Tendsto (fun s => LSeries.term a s k) G (𝓝 (LSeries.delta k)) := by
    by_cases h0 : k = 0
    · simp [h0,LSeries.delta]
      exact tendsto_const_nhds
    by_cases h1 : k = 1
    · simp [h1,LSeries.delta, LSeries.term,ha]
      exact tendsto_const_nhds
    have hk : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    rw [LSeries.delta,if_neg h1,tendsto_zero_iff_norm_tendsto_zero]
    simp only [LSeries.norm_term_eq, if_neg h0,div_eq_mul_inv,← Real.rpow_neg (Nat.cast_nonneg k)]
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_atTop_of_base_gt_one _ hk).comp
        (tendsto_neg_atTop_atBot.comp hr)).const_mul ‖a k‖
  have bound : ∀ᶠ z in G, ∀ k, ‖LSeries.term a z k‖ ≤ ‖LSeries.term a 2 k‖ := by
    filter_upwards [hr.eventually (eventually_ge_atTop (2:ℂ).re)] with z hz
    exact LSeries.norm_term_le_of_re_le_re a hz
  have H : Tendsto (fun s => ∑' k, LSeries.term a s k) G (𝓝 (∑' k, LSeries.delta k)) :=
    tendsto_tsum_of_dominated_convergence hsum hlim bound
  rw [show (∑' k, LSeries.delta k) = 1 by simp [LSeries.delta]] at H
  apply H.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 1)] with s h
  exact (hs s h).tsum_eq

theorem adjoint_series_zero_cap {L : ℂ → ℂ} {a : ℕ → ℂ} (ha : a 1 = 1)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (L s)) :
    ∃ B : ℝ, ∀ z : ℂ, B ≤ z.re → L z ≠ 0 := by
  have h := (adjoint_series_limit ha hs).eventually (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨B,fun z hz => hB z.re hz z rfl⟩

def adjointZeroSet (L : ℂ → ℂ) (σ T : ℝ) : Set ℂ :=
  {z | L z = 0 ∧ σ < z.re ∧ |z.im| ≤ T}

variable {L : ℂ → ℂ} {B : ℝ}

theorem adjoint_zero_set_finite (hL : Differentiable ℂ L)
    (cap : ∀ z : ℂ, B ≤ z.re → L z ≠ 0) (σ T : ℝ) :
    (adjointZeroSet L σ T).Finite := by
  have sub : adjointZeroSet L σ T ⊆ Metric.closedBall 0 (|σ|+|B|+T) := by
    rintro z ⟨hz,hσ,ht⟩
    have hb := lt_of_not_ge (fun h => cap z h hz)
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    exact add_le_add (abs_le.mpr ⟨by linarith [neg_le_abs σ,abs_nonneg B],
      by linarith [le_abs_self B,abs_nonneg σ]⟩) ht
  by_contra h
  obtain ⟨z,_,hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (isCompact_closedBall _ _) sub
  have hf : AnalyticOnNhd ℂ L Set.univ := fun w _ => hL.analyticAt w
  have hm : z ∈ closure ({w | L w = 0} \ {z}) := by
    apply closure_mono _ (mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp hz))
    exact fun w hw => ⟨hw.1.1,hw.2⟩
  have he := hf.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ
    (Set.mem_univ z) hm
  exact cap B (by simp) (he (Set.mem_univ _))

/-- A total function on series labels as required by adjoint_density_family.
Only the differentiable, finite-support branch is used on the family. -/
def adjointZeros (L : ℂ → ℂ) (σ T : ℝ) : Multiset ℂ :=
  if h : Differentiable ℂ L ∧ (adjointZeroSet L σ T).Finite then
    ∑ z ∈ h.2.toFinset, Multiset.replicate (h.1.analyticAt z).order.toNat z
  else 0

theorem adjoint_zero_multiplicity (hL : Differentiable ℂ L)
    (cap : ∀ z : ℂ, B ≤ z.re → L z ≠ 0) (σ T : ℝ) (z : ℂ) :
    (adjointZeros L σ T).count z =
      if z ∈ adjointZeroSet L σ T then (hL.analyticAt z).order.toNat else 0 := by
  have h := adjoint_zero_set_finite hL cap σ T
  rw [adjointZeros,dif_pos ⟨hL,h⟩,Multiset.count_sum']
  simp only [Multiset.count_replicate,sum_ite_eq',Set.Finite.mem_toFinset]

theorem adjoint_zero_card (hL : Differentiable ℂ L)
    (cap : ∀ z : ℂ, B ≤ z.re → L z ≠ 0) (σ T : ℝ) :
    (adjointZeros L σ T).card =
      ∑ z ∈ (adjoint_zero_set_finite hL cap σ T).toFinset, (hL.analyticAt z).order.toNat := by
  rw [adjointZeros,dif_pos ⟨hL,adjoint_zero_set_finite hL cap σ T⟩,Multiset.card_sum]
  simp only [Multiset.card_replicate]

theorem adjoint_zero_positive (hL : Differentiable ℂ L)
    (cap : ∀ z : ℂ, B ≤ z.re → L z ≠ 0) (z : ℂ) :
    0 < (hL.analyticAt z).order.toNat ↔ L z = 0 := by
  have hf : AnalyticOnNhd ℂ L Set.univ := fun w _ => hL.analyticAt w
  have hb : (hL.analyticAt (B:ℂ)).order = 0 :=
    (hL.analyticAt _).order_eq_zero_iff.mpr (cap _ (by simp))
  have hn : (hL.analyticAt z).order ≠ ⊤ :=
    hf.order_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ (B:ℂ))
      (Set.mem_univ z) (by rw [hb]; simp)
  rw [Nat.pos_iff_ne_zero,Ne,ENat.toNat_eq_zero,or_iff_left hn,
    AnalyticAt.order_eq_zero_iff,not_ne_iff]

theorem adjoint_zero_law (hL : Differentiable ℂ L) {a : ℕ → ℂ} (ha : a 1 = 1)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (L s)) (σ T : ℝ) (z : ℂ) :
    z ∈ adjointZeros L σ T ↔ L z = 0 ∧ σ < z.re ∧ |z.im| ≤ T := by
  obtain ⟨B,cap⟩ := adjoint_series_zero_cap ha hs
  rw [← Multiset.count_pos,adjoint_zero_multiplicity hL cap]
  split
  · next h =>
      exact iff_of_true ((adjoint_zero_positive hL cap z).mpr h.1) h
  · next h => exact iff_of_false (lt_irrefl _) h

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

/-- Removing any finite set of factors, including factors padded by
zero roots, preserves all multiplicities to the right of zero. -/
theorem adjoint_zeros_deleted (E : Finset P) (β : P × Fin 3 → ℂ)
    (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (hL : Differentiable ℂ L)
    (cap : ∀ z : ℂ, B ≤ z.re → L z ≠ 0) {σ : ℝ} (hσ : 0 ≤ σ) (T : ℝ) :
    adjointZeros (L * adjointDeletion E β) σ T = adjointZeros L σ T := by
  obtain ⟨hd,hn⟩ := adjoint_deletion_control E β hb
  have hc (z : ℂ) (hz : max B 1 ≤ z.re) : (L * adjointDeletion E β) z ≠ 0 := by
    obtain ⟨h1,h2⟩ := max_le_iff.mp hz
    exact mul_ne_zero (cap z h1) (hn z (zero_lt_one.trans_le h2)).1
  apply Multiset.ext'
  intro z
  have hmul : Differentiable ℂ (L * adjointDeletion E β) := hL.mul hd
  rw [adjoint_zero_multiplicity hmul hc,adjoint_zero_multiplicity hL cap]
  by_cases h : σ < z.re
  · have he := (hn z (hσ.trans_lt h)).1
    have ho : (hmul.analyticAt z).order = (hL.analyticAt z).order := by
      exact ((hL.analyticAt z).order_mul (hd.analyticAt z)).trans
        (by rw [(hd.analyticAt z).order_eq_zero_iff.mpr he,add_zero])
    rw [ho]
    simp only [adjointZeroSet,Set.mem_setOf_eq,Pi.mul_apply,mul_eq_zero,he,or_false]
    split_ifs <;> rfl
  · simp [adjointZeroSet,h]

/-- Start with the strict left edge in (1.4) and retain exactly the
closed exceptional rectangle. The top and bottom edges are retained. -/
def adjointClosedZeros (L : ℂ → ℂ) (η T : ℝ) :=
  (adjointZeros L (1-2*η) T).filter (fun z => 1-η ≤ z.re)

theorem adjoint_closed_zero_law (hL : Differentiable ℂ L) {a : ℕ → ℂ} (ha : a 1 = 1)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (L s)) {η : ℝ} (hη : 0 < η)
    (T : ℝ) (z : ℂ) :
    z ∈ adjointClosedZeros L η T ↔ L z = 0 ∧ 1-η ≤ z.re ∧ |z.im| ≤ T := by
  rw [adjointClosedZeros,Multiset.mem_filter,adjoint_zero_law hL ha hs]
  exact ⟨fun ⟨⟨hz,_,ht⟩,hl⟩ => ⟨hz,hl,ht⟩,
    fun ⟨hz,hl,ht⟩ => ⟨⟨hz,by linarith,ht⟩,hl⟩⟩

/-- A bound on the weighted sum over all preimages. Neither a choice
of inverse to the lift nor a unique twisting character is required. -/
theorem adjoint_zero_fibers {ι Λ Χ : Type} (s : Finset ι) (U : Finset Λ) (X : Finset Χ)
    (lift : ι → Λ) (tw : Χ → ι → ι) (hu : ∀ i ∈ s, lift i ∈ U)
    (ht : ∀ i ∈ s, ∀ j ∈ s, lift i = lift j → ∃ χ ∈ X, tw χ i = j)
    (N : Λ → ℕ) :
    (∑ i ∈ s, (N (lift i):ℝ)) ≤ X.card * ∑ u ∈ U, (N u:ℝ) := by
  rw [← sum_fiberwise_of_maps_to hu (fun i => (N (lift i):ℝ)),mul_sum]
  refine sum_le_sum fun u _ => ?_
  have h : (s.filter (fun i => lift i = u)).card ≤ X.card := by
    simpa using adjoint_twist_fibers s {u} X lift tw ht
  calc
    _ = ∑ _i ∈ s.filter (fun i => lift i = u), (N u:ℝ) :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

/-- Apply the universal estimate to full functions, retaining the
total multiplicity of deleted zeros on the family of forms before
bounding the number of exceptional forms. The removed local roots can
vary even within a single fiber of the adjoint lift. -/
theorem adjoint_deleted_zero_density {ι Λ Χ : Type} (E : Finset P)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (K : ℝ) (hk : 3 ≤ K) (Ω D : Finset ι) (X : Finset Χ)
    (lift : ι → Λ) (tw : Χ → ι → ι)
    (hu : ∀ i ∈ Ω \ D, lift i ∈ family (K^(2+1:ℝ)))
    (ht : ∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j)
    (β : ι → P × Fin 3 → ℂ) (hb : ∀ i ∈ Ω \ D, ∀ j, j.1 ∈ E → ‖β i j‖ ≤ 1) :
    let η := adjointEta 2 adjointTZPower (Module.finrank ℚ F)
    let T := adjointTZHeight K
    let L := fun i => full (lift i) * adjointDeletion E (β i)
    let bad := Ω.filter fun i => i ∈ D ∨
      ∃ z : ℂ, L i z = 0 ∧ 1-η ≤ z.re ∧ |z.im| ≤ T
    (∑ i ∈ Ω \ D, ((adjointClosedZeros (L i) η T).card:ℝ)) ≤
      A * X.card * K^(1/16:ℝ) ∧
    (bad.card:ℝ) ≤ D.card + A * X.card * K^(1/16:ℝ) := by
  intro η T L bad
  let d := Module.finrank ℚ F
  let σ := 1-2*η
  let N := fun u => (adjointZeros (full u) σ T).card
  let S := Ω \ D
  let M := fun i => (adjointClosedZeros (L i) η T).card
  have hp : 0 ≤ adjointTZPower := by unfold adjointTZPower; positivity
  obtain ⟨hη,hη'⟩ := adjoint_eta_bound 2 adjointTZPower d (by norm_num) hp
  have hσ : 0 ≤ σ := by change 0 ≤ 1-2*adjointEta 2 adjointTZPower d; linarith
  have total : ∑ i ∈ S, (M i:ℝ) ≤ A * X.card * K^(1/16:ℝ) := by
    have hh := adjoint_density_image d family (fun u => adjointZeros (full u)) A tz K hk
      (family (K^(2+1:ℝ))) (Subset.refl _)
    have power := adjoint_density_power K 2 adjointTZPower d (by linarith) (by norm_num) hp
    calc
      _ ≤ ∑ i ∈ S, (N (lift i):ℝ) := by
        refine sum_le_sum fun i hi => Nat.cast_le.mpr ?_
        obtain ⟨hf,a,h1,hs⟩ := analytic _ _ (hu i hi)
        obtain ⟨_,cap⟩ := adjoint_series_zero_cap h1 hs
        unfold M adjointClosedZeros L
        rw [adjoint_zeros_deleted E (β i) (hb i hi) hf cap hσ]
        exact Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ X.card * ∑ u ∈ family (K^(2+1:ℝ)), (N u:ℝ) :=
        adjoint_zero_fibers S _ X lift tw hu ht N
      _ ≤ X.card * (A * K^(1/16:ℝ)) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left power ha))
          (Nat.cast_nonneg _)
      _ = _ := by ring
  refine ⟨total,?_⟩
  let Z := S.filter fun i => 0 < M i
  have sub : bad ⊆ D ∪ Z := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    by_cases hdi : i ∈ D
    · exact mem_union_left _ hdi
    have his := mem_sdiff.mpr ⟨hi,hdi⟩
    obtain ⟨z,hz,hl,ht'⟩ := h.resolve_left hdi
    have hpos : 0 < z.re := by
      change 1-adjointEta 2 adjointTZPower d ≤ z.re at hl
      linarith
    obtain ⟨hf,a,h1,hs⟩ := analytic _ _ (hu i his)
    have hn := ((adjoint_deletion_control E (β i) (hb i his)).2 z hpos).1
    have he := (mul_eq_zero.mp hz).resolve_right hn
    refine mem_union_right _ (mem_filter.mpr ⟨his,Multiset.card_pos_iff_exists_mem.mpr
      ⟨z,?_⟩⟩)
    obtain ⟨_,cap⟩ := adjoint_series_zero_cap h1 hs
    have eq : adjointClosedZeros (L i) η T = adjointClosedZeros (full (lift i)) η T := by
      unfold adjointClosedZeros L
      rw [adjoint_zeros_deleted E (β i) (hb i his) hf cap hσ]
    rw [eq]
    exact (adjoint_closed_zero_law hf h1 hs hη T z).mpr ⟨he,hl,ht'⟩
  have hZ : (Z.card:ℝ) ≤ ∑ i ∈ S, (M i:ℝ) := by
    calc
      _ = ∑ _i ∈ Z, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ Z, (M i:ℝ) :=
        sum_le_sum fun i hi => Nat.one_le_cast.mpr (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hx := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at hx
  exact hx.trans (add_le_add le_rfl (hZ.trans total))

end QuadraticTwists.Hilbert.Hecke
