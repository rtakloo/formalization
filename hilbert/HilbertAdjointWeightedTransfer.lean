import HilbertAdjointWeightedShort
import HilbertAdjointQuarterTransfer
import HilbertAdjointNormEnlargement

/-! §29, lines 6960–6977. Compare the whole-row weighted approximation
with the sharp correction. The error is measured before restricting
to events, and the weight limit is taken at each fixed cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology MeasureTheory QuadraticTwists.Moments
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def adjointTransferCost (E : Finset P) (C R K f : ℝ) :=
  f + adjointMeanBound (mixedPrimeSet E) C C R K 0 (adjointSharpError E R K)

/-- Only weighted L¹ control of the short approximation is required.
The sieve compares the two polynomials on the entire packet. -/
theorem adjoint_weighted_sharp (E : Finset P) {K C D : ℝ} (hk : 0 ≤ K)
    {Ω : Finset ι} {d W : ι → ℝ} {a : ι → P → ℂˣ}
    (sv : adjointCommonBounds E K C D Ω d a)
    (ha : ∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1)
    (R f : ℝ) (short : ∑ i ∈ Ω, d i * ‖(W i:ℂ) - adjointShortValue E K (a i)‖ ≤ f) :
    ∑ i ∈ Ω, d i * |W i - adjointCorrection E R (fun w => 2*(a i w:ℂ).re)| ≤
      adjointTransferCost E C R K f := by
  let p := fun i => adjointCorrection E R (fun w => 2*(a i w:ℂ).re)
  have h := adjoint_good_bound (mixedPrimeSet E) (adjoint_base_primes E) hk C C R 0
    (adjointSharpError E R K) Ω Ω (Subset.refl _) d sv.1 sv.2.1
    (fun i => wwEulerCoeff E (fun w => (a i w:ℂ))) sv.2.2.2.1
    (fun i => adjointShortValue E K (a i)) (fun i => (p i : ℂ))
    (by intros; simp [adjointShortValue])
    (fun i hi => adjoint_sharp_error_bound E R K hk (a i) (ha i hi))
  refine le_trans ?_ (add_le_add short h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sv.1 i hi)
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    norm_sub_le_norm_sub_add_norm_sub (W i:ℂ) (adjointShortValue E K (a i)) (p i:ℂ)

/-- The limiting majorant retains only the ideal tail with a prime above R. -/
theorem adjoint_transfer_limits [IsTotallyReal F] (E : Finset P) (C : ℝ)
    {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    let b := fun R => √(C * (|C| * ∑' m, adjointLargePrime (mixedPrimeSet E) R m))
    Tendsto b atTop (𝓝 0) ∧
    ∀ R, Tendsto (fun n => adjointTransferCost E C R (K n) (f (K n))) atTop (𝓝 (b R)) := by
  intro b
  obtain ⟨J,_,count⟩ := ideal_linear_count F
  constructor
  · simpa only [b,mul_zero,sqrt_zero] using
      (((adjoint_large_prime_limit (mixedPrimeSet E) J count).const_mul |C|).const_mul C).sqrt
  intro R
  have h := adjoint_good_fixed_limit (mixedPrimeSet E) K hK C C J count R
    (fun _ => 0) (fun n => adjointSharpError E R (K n)) tendsto_const_nhds
    ((adjoint_sharp_error_limit E R).comp hK)
  simpa only [adjointTransferCost,b,zero_add,Function.comp_apply] using (hf.comp hK).add h

/-- A row with the normalization and enlargement identities of the
common norm formula controls every bounded complex test simultaneously. -/
theorem adjoint_weighted_test (Ω : Finset ι) (r : ℝ) (m : ι → ℝ) (B : ℝ)
    (total : ∑ i ∈ Ω, |r - m i| ≤ B) :
    adjointEventError Ω r m ≤ B ∧
    ∀ u : ι → ℂ, (∀ i ∈ Ω, ‖u i‖ ≤ 1) →
      ‖(r:ℂ) * ∑ i ∈ Ω, u i - ∑ i ∈ Ω, u i * (m i:ℂ)‖ ≤ B := by
  constructor
  · apply Finset.sup'_le
    intro T hT
    have hu := sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hT)
      (f := fun i => |r - m i|) (fun _ _ _ => abs_nonneg _)
    have h := (abs_sum_le_sum_abs _ _).trans (hu.trans total)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ r] at h
    exact h
  intro u hu
  rw [mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans total)
  intro i hi
  rw [mul_comm (r:ℂ),← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu i hi)


def adjointWeightedMass (n : V → ℕ) (ρ : ι → Finset P → ℂ) (T : Finset P) (i : ι) :=
  adjointMass (fun U => ‖ρ i U‖^2) (Real.sqrt (absDiscWW F) * ∏ v, projMass (n v)) T

/-- Inputs from the common norm calculation and the weighted short
approximation. No exceptional subset, pointwise short approximation
or sharp mass identity occurs among these hypotheses. -/
def adjointWeightedNormRow (E : Finset P) (c : ℝ) (q : V → ℝ) (C D R K f : ℝ)
    (n : V → ℕ) (Ω : Finset ι) (ρ : ι → Finset P → ℂ) : Prop :=
  let U := adjointCutoff E R
  (∀ v, Even (n v + 1)) ∧ (∏ v, ((n v:ℝ)+1)) = K ∧
  ∃ (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ) (L : ∀ w ∈ U, TracePlace w (τ w) (d w))
    (σ : ι → ∀ w hw, (L w hw).D.Ω) (A₀ : ι → P → ℝ)
    (g : ι → ∀ w : P, w ∉ E → AdjointGoodData w)
    (B : ι → V → ℝ) (J : ι → ℝ),
    (∀ T : Finset P, ∀ h : E ⊆ T, ∀ ht : T ⊆ U, ∀ i ∈ Ω,
      1 = c * ‖ρ i T‖^2 * (J i * (∏ w ∈ E, A₀ i w) * (∏ v, B i v)) *
      (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
        (q v * B i v)) *
      (∏' w, adjointFiniteRatio T τ d (fun w => L w.val (ht w.property))
        (fun w => σ i w.val (ht w.property)) (adjointNormLocal E (g i) (A₀ i))
        adjointZetaOne adjointZetaTwo (fun v hv => g i v (fun h' => hv (h h'))) w).re) ∧
    let a := fun i => adjointNormParam E (g i)
    let m := adjointWeightedMass n ρ E
    adjointCommonBounds E K C D Ω m a ∧
    ∑ i ∈ Ω, m i * ‖((J i / adjointDeletedTwo E : ℝ) : ℂ) -
      adjointShortValue E K (a i)‖ ≤ f

theorem adjoint_weighted_norm (E : Finset P) (c : ℝ) (q : V → ℝ)
    (hc : 0 < c) (hq : ∀ v, 0 < q v) {C D R K f : ℝ}
    {n : V → ℕ} {Ω : Finset ι} {ρ : ι → Finset P → ℂ}
    (row : adjointWeightedNormRow E c q C D R K f n Ω ρ) :
    let r := adjointFieldConstant c q / ∏ v, (n v:ℝ)
    let m := adjointWeightedMass n ρ (adjointCutoff E R)
    ∑ i ∈ Ω, |r - m i| ≤ adjointTransferCost E C R K f := by
  intro r m
  obtain ⟨he,hK,τ,d,L,σ,A₀,g,B,J,hn,sv,short⟩ := row
  have h := adjoint_norm_enlargement c q hc hq Ω E (adjointCutoff E R)
    subset_union_left n he τ d L σ A₀ g B ρ J hn
  have hk : 0 ≤ K := hK ▸ prod_nonneg (fun _ _ => by positivity)
  let W := fun i => J i / adjointDeletedTwo E
  refine le_trans ?_ (adjoint_weighted_sharp E (W:=W) hk sv
    (fun i hi => (h i hi).1) R f short)
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,hp,hw,_,hm,_⟩ := h i hi
  change |r - m i| ≤ adjointWeightedMass n ρ E i * |W i - _|
  change adjointWeightedMass n ρ E i * W i = r at hw
  change m i = adjointWeightedMass n ρ E i * _ at hm
  change 0 < adjointWeightedMass n ρ E i at hp
  rw [← hw,hm,← mul_sub,abs_mul,abs_of_pos hp]
  exact le_rfl

/-- Maximize over events inside each row. For every sufficiently large
fixed R, the threshold on the weight index may depend on R. The final
ordinary event T is fixed independently of R. -/
theorem adjoint_weighted_transfer [IsTotallyReal F]
    (E : Finset P) (c : ℝ) (q : V → ℝ) (hc : 0 < c) (hq : ∀ v, 0 < q v)
    (C D : ℝ) (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (n : ℕ → V → ℕ) (Ω : ℕ → Finset ι) (ρ : ℕ → ι → Finset P → ℂ)
    (rows : ∀ᶠ R in atTop, ∀ᶠ j in atTop,
      adjointWeightedNormRow E c q C D R (K j) (f (K j)) (n j) (Ω j) (ρ j)) :
    let r := fun j => adjointFieldConstant c q / ∏ v, (n j v:ℝ)
    let m := fun R j => adjointWeightedMass (n j) (ρ j) (adjointCutoff E R)
    Tendsto (fun R => limsup (fun j => adjointEventError (Ω j) (r j) (m R j)) atTop)
      atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ j in atTop,
      ∀ u : ι → ℂ, (∀ i ∈ Ω j, ‖u i‖ ≤ 1) →
      ‖(r j:ℂ) * ∑ i ∈ Ω j, u i - ∑ i ∈ Ω j, u i * (m R j i:ℂ)‖ < ε) ∧
    ∀ (T : ℕ → Finset ι), (∀ j, T j ⊆ Ω j) → ∀ b : ℝ, 0 < b →
      (∀ᶠ R in atTop, Tendsto (fun j => ∑ i ∈ Ω j, m R j i) atTop (𝓝 b)) →
      (∀ᶠ R in atTop, Lower (fun j => ∑ i ∈ T j, m R j i) (b/4)) →
      Tendsto (fun j => r j * (Ω j).card) atTop (𝓝 b) ∧
      Lower (fun j => r j * (T j).card) (b/4) ∧
      1/4 ≤ liminf (fun j => ((T j).card : ℝ) / (Ω j).card) atTop := by
  intro r m
  obtain ⟨hlim,hfix⟩ := adjoint_transfer_limits E C hK hf
  let cost := fun R j => adjointTransferCost E C R (K j) (f (K j))
  let err := fun R j => adjointEventError (Ω j) (r j) (m R j)
  have bound : ∀ᶠ R in atTop, ∀ᶠ j in atTop, err R j ≤ cost R j := by
    filter_upwards [rows] with R hr
    filter_upwards [hr] with j hj
    exact (adjoint_weighted_test (Ω j) (r j) (m R j) (cost R j)
      (adjoint_weighted_norm E c q hc hq hj)).1
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ R in atTop, ∀ᶠ j in atTop, cost R j < ε := by
    filter_upwards [hlim.eventually_lt_const he] with R hr
    exact (hfix R).eventually_lt_const hr
  refine ⟨?_,?_,?_⟩
  · have pos (R j) : 0 ≤ err R j := by
      simpa [err] using adjoint_event_le (Ω j) ∅ (r j) (m R j) (empty_subset _)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · filter_upwards [bound] with R hr
      apply le_limsup_of_le ((hfix R).isBoundedUnder_le.mono_le hr)
      intro a ha
      obtain ⟨j,hj⟩ := ha.exists
      exact (pos R j).trans hj
    filter_upwards [bound] with R hr
    exact (limsup_le_limsup hr
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall (pos R))).isCoboundedUnder_le
      (hfix R).isBoundedUnder_le).trans_eq (hfix R).limsup_eq
  · intro ε he
    filter_upwards [rows,small ε he] with R hr hs
    filter_upwards [hr,hs] with j hj h
    intro u hu
    exact ((adjoint_weighted_test (Ω j) (r j) (m R j) (cost R j)
      (adjoint_weighted_norm E c q hc hq hj)).2 u hu).trans_lt h
  · intro T sub b hb
    apply adjoint_event_quarter Ω T sub m r hb
    intro ε he
    filter_upwards [bound,small ε he] with R hr hs
    filter_upwards [hr,hs] with j hj h
    exact hj.trans_lt h

end QuadraticTwists.Hilbert.Hecke
