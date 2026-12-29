import HilbertHarmonicCarrierCount
import HilbertHarmonicCarrierPatch

/-! §29, lines 6978–6986. Count from the raw shell data and one
completed law on an occurring coefficient at each endpoint. Compare
the conditional distributions of ordinary and harmonic mass on all
disjoint subevents at once, with no dependence on their number. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
open QuadraticTwists.Moments Finset
variable {ι : Type}

/-- The error after conditioning on S and grouping into disjoint
cells costs at most twice the ambient error divided by the mass of S.
The cells need not exhaust S. -/
theorem harmonic_conditional_error (Y S : Finset ι) (sub : S ⊆ Y)
    (m : ι → ℝ) (r e : ℝ) (err : ∑ i ∈ Y, |r - m i| ≤ e)
    (pos : 0 < ∑ i ∈ S, m i)
    (U : Finset (Finset ι)) (inside : ∀ T ∈ U, T ⊆ S)
    (disj : (U : Set (Finset ι)).PairwiseDisjoint id) :
    let M := ∑ i ∈ S, m i
    ∑ T ∈ U, |(T.card:ℝ) / S.card - (∑ i ∈ T, m i) / M| ≤ 2 * e / M := by
  intro M
  have hs : S.Nonempty := by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at pos
  have hn : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have small : ∑ i ∈ S, |r - m i| ≤ e :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans err
  have diff : |M - S.card * r| ≤ e := by
    have h := (abs_sum_le_sum_abs _ _).trans small
    rw [abs_sub_comm]
    simpa only [M,sum_sub_distrib,sum_const,nsmul_eq_mul] using h
  let a := M / S.card
  have one : ∑ i ∈ S, |a - m i| ≤ 2*e := by
    have h : ∑ _ ∈ S, |a - r| ≤ e := by
      rw [sum_const,nsmul_eq_mul,← abs_of_pos hn,← abs_mul,mul_sub]
      rw [show (S.card:ℝ) * a = M by unfold a; field_simp]
      exact diff
    refine (sum_le_sum fun i (_ : i ∈ S) => abs_sub_le a r (m i)).trans ?_
    rw [sum_add_distrib,two_mul]
    exact add_le_add h small
  have inc : U.biUnion id ⊆ S := by
    intro i hi
    obtain ⟨T,hT,hi⟩ := mem_biUnion.mp hi
    exact inside T hT hi
  have allcells := (sum_le_sum_of_subset_of_nonneg inc
    (f:=fun i => |a - m i|) (fun _ _ _ => abs_nonneg _)).trans one
  rw [sum_biUnion disj] at allcells
  apply (le_div_iff₀ pos).mpr
  rw [sum_mul]
  refine (sum_le_sum ?_).trans allcells
  intro T _
  change _ ≤ ∑ i ∈ T, |a - m i|
  have aux (y : ℝ) : |y| * M = |y * M| := by rw [abs_mul,abs_of_pos (show 0 < M from pos)]
  rw [aux]
  refine le_trans (le_of_eq ?_) (abs_sum_le_sum_abs _ _)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  congr 1
  have hM : 0 < M := pos
  unfold a
  field_simp
  ring


omit [Countable F] in
theorem harmonic_conditional_limit (E : Finset P) (c : ℝ) (q : V → ℝ)
    (hc : 0 < c) (hq : ∀ v, 0 < q v) (C G : ℝ) (K : ℕ → ℝ)
    (hK : Tendsto K atTop atTop) (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (n : ℕ → V → ℕ) (Y : ℕ → Finset ι) (d : ℕ → ι → Finset P → ℂ)
    (rows : ∀ᶠ R in atTop, ∀ᶠ k in atTop,
      adjointWeightedNormRow E c q C G R (K k) (f (K k)) (n k) (Y k) (d k)) :
    ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ R in atTop, ∀ᶠ k in atTop,
      let w := adjointWeightedMass (n k) (d k) (adjointCutoff E R)
      ∀ S ⊆ Y k, δ ≤ ∑ i ∈ S, w i →
      ∀ U : Finset (Finset ι), (∀ T ∈ U, T ⊆ S) →
        (U : Set (Finset ι)).PairwiseDisjoint id →
        ∑ T ∈ U, |(T.card:ℝ) / S.card - (∑ i ∈ T, w i) / (∑ i ∈ S, w i)| < ε := by
  intro δ ε hd he
  obtain ⟨lim,fixR⟩ := adjoint_transfer_limits E C hK hf
  have pos : 0 < ε * δ / 2 := by positivity
  filter_upwards [rows,lim.eventually_lt_const pos] with R hr hr'
  filter_upwards [hr,(fixR R).eventually_lt_const hr'] with k hk hk'
  intro w S hs hδ U hU disj
  have hp := hd.trans_le hδ
  have bound := adjoint_weighted_norm E c q hc hq hk
  refine lt_of_le_of_lt (harmonic_conditional_error _ _ hs w _ _ bound hp U hU disj) ?_
  apply (div_lt_iff₀ hp).mpr
  exact lt_of_lt_of_le (by linarith only [hk'] :
    2 * adjointTransferCost E C R (K k) (f (K k)) < ε * δ)
    (mul_le_mul_of_nonneg_left hδ he.le)
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "I" => Ideal (𝓞 F)
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar
variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ)
    (adm : ℕ → ι → Prop)

variable
    (l : (FinitePlace F) → ℕ) (sg : (FinitePlace F) → Bool) (old : (FinitePlace F) → Option Bool) (lev : (FinitePlace F) → Option ℕ)
    (twist : ∀ w, (N w).D.Ω → (N w).D.Ω)
    (r c₀ : (FinitePlace F) → ℕ) (δ : ℕ → ℝ) (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (tests : ∀ w n, localTestConclusion (N w).D (D w).label (N w).h
      (twist w) (r w) (c₀ w) (harmonicJointRule E l sg old lev w) (δ n))
    (norm : ∀ w ∉ E, (N w).D.μ ((D w).family.levels 0) = 1)
    (compat : ∀ w ∈ E, ∃ x, harmonicWeakRegular (N w).D x ∧
      harmonicJointRule E l sg old lev w (twistPair (D w).label (twist w) x))
    (x : ∀ w, ι → (N w).D.Ω)
    (A Z : ι → ℂ → ℂ) (tw : ι → ι) (s₀ Y Ω : ℕ → Finset ι)
    (packet : harmonicIndexedPacket E l sg old lev adm
      (fun w i => (D w).label (x w i)) (fun w i => (D w).label (twist w (x w i)))
      A Z tw s₀ Y Ω)
    (L₀ : ℕ → ι → ℂ → ℂ)
    (hK : Tendsto (fun k => ∏ j, 2 * (h k j:ℝ)) atTop atTop)
local notation "carrier" => fun k => Finset.image tw (s₀ k)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "wt" => fun k j => 2*h k j-1
variable (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] (κ : ℝ)
local notation "C₀" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ
variable (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
local notation "occ" => harmonicCoefficientAt η ξ s N x h α W block
local notation "law" => harmonicCarrierCompleted E η ξ s N x h α block

/- The completed witness need only match one occurrence, which may
depend on the index and on the deletion set. -/
include v cover axis ha tests he ht norm compat packet hK in
theorem harmonic_carrier_uniform
    (inj : ∀ k, Set.InjOn tw (Y k : Set ι))
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (count : Tendsto (fun y : ℝ => ((awayIdeals (F:=F) ∅ y).card:ℝ) / y) atTop (𝓝 κ))
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ) (J : ℕ → ι → ℂ)
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (raw : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x h α W block D hh adm L₀ B k)
    (enlarged : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x h α W block D hh adm (L₁ R) B k)
    (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (smallMV : ∀ᶠ k in atTop, ∀ i ∈ carrier k, ∃ z, occ k i E z ∧
      law (fun _ _ _ => z) η₁ κ m μ E k i (L₀ k) (J k i))
    (bigMV : ∀ᶠ R in atTop, ∀ᶠ k in atTop, ∀ i ∈ carrier k,
      let U := adjointCutoff E R
      ∃ z, occ k i U z ∧ law (fun _ _ _ => z) η₁ κ m μ U k i (L₁ R k) (J k i))
    {Λ : Type} (level : P → ℝ) (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ) (family : ℝ → Finset Λ)
    (univLaw : ∀ Q u, u ∈ family Q ↔ cuspidal u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ conduct u ≤ Q)
    (analytic : ∀ u, cuspidal u → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (B : ℝ) (hB : 0 ≤ B)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        B * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (H₀ J₀ : ℝ) (lifts : ∀ᶠ k in atTop, adjointCarrierLift E level cuspidal central conduct
      full H₀ J₀ (h k) (carrier k) (α k) (J k)) :
    let K := fun k => ∏ j, 2 * (h k j:ℝ)
    let c := C₀
    let q := fun _ : V => Real.pi
    let scale := fun k => adjointFieldConstant c q / ∏ j, (2*(h k j:ℝ)-1)
    let b := ∏ w ∈ E, (N w).pl.real {z | harmonicJointRule E l sg old lev w
      (twistPair (D w).label (twist w) z)}
    let sign := fun k => (∏ j, (-1:ℝ)^(h k j)) * (∏ w ∈ E, labelSign (sg w)) = 1
    0 < κ ∧ 0 < c ∧ 0 < b ∧
    Tendsto (fun k => scale k * (Y k).card) atTop (𝓝 b) ∧
    (∃ (d : ℕ → ι → Finset P → ℂ) (C G : ℝ) (f : ℝ → ℝ), Tendsto f atTop (𝓝 0) ∧
      (∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
        let T := fun w hw => { N w with B := B w hw }
        ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (h k) (hh k)
          (fun w _ => x w) (α k) (L₁ R k) (fun i U => ‖d k i U‖^2)
          (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0)) ∧
      (∀ᶠ R in atTop, ∀ᶠ k in atTop,
        adjointWeightedNormRow E c q C G R (K k) (f (K k)) (wt k) (carrier k) (d k)) ∧
      ∀ δ' ε : ℝ, 0 < δ' → 0 < ε → ∀ᶠ R in atTop, ∀ᶠ k in atTop,
        let w := adjointWeightedMass (wt k) (d k) (adjointCutoff E R)
        ∀ S ⊆ carrier k, δ' ≤ ∑ i ∈ S, w i →
        ∀ U : Finset (Finset ι), (∀ T ∈ U, T ⊆ S) →
          (U : Set (Finset ι)).PairwiseDisjoint id →
          ∑ T ∈ U, |(T.card:ℝ) / S.card - (∑ i ∈ T, w i) / (∑ i ∈ S, w i)| < ε) ∧
    ((∀ᶠ k in atTop, sign k → ∀ i ∈ Ω k, Differentiable ℂ (Z i) ∧
      ∃ a₁ a₂ : P → ℂ, harmonicFullRay a₁ a₂ (Z i) ∧
      (∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1 ∧ a₁ w + a₂ w = (α k i w:ℂ)+(α k i w:ℂ)⁻¹ ∧ a₁ w * a₂ w = 1) ∧
      (∀ w ∈ E, ‖a₁ w‖ ≤ 1 ∧ ‖a₂ w‖ ≤ 1)) →
    ∀ H : ℕ → ℝ, Tendsto H atTop atTop →
    let U := harmonicFullEvent K H Y (fun _ i => A i (1/2))
    (∀ p : ℝ, p < 1/4 → ∀ᶠ k in atTop, sign k → p < ((U k).card:ℝ) / (Y k).card) ∧
    (∀ p : ℝ, p < b/4 → ∀ᶠ k in atTop, sign k → p < scale k * (U k).card) ∧
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ᶠ k in atTop, sign (φ k)) →
      1/4 ≤ liminf (fun k => ((U (φ k)).card:ℝ) / (Y (φ k)).card) atTop) := by
  intro K c q scale b sign
  obtain ⟨a,sel,zero,eq,large,base,_⟩ := harmonic_joint_shells E η v cover ξ s axis ha
    N x h α W block D hh adm L₀ sep L₁ raw enlarged
  have transfer (k i U L j)
      (witness : ∃ z, occ k i U z ∧ law (fun _ _ _ => z) η₁ κ m μ U k i L j) :
      law a η₁ κ m μ U k i L j := by
    obtain ⟨z,hz,B',φ,V₁,V₂,G,v₀,b',vec,rest⟩ := witness
    obtain ⟨cont,whit,unit,co,fac⟩ := vec
    exact ⟨B',φ,V₁,V₂,G,v₀,b',⟨cont,whit,unit,(eq k i U z hz).trans co,fac⟩,rest⟩
  have patch := harmonic_carrier_patch E η v cover ξ s axis ha N D x h hh α W block adm a
    η₁ κ m μ hm hμ l r tw s₀ bound sel zero L₀ L₁ large base J
    (smallMV.mono fun k sk i hi => transfer k i E _ _ (sk i hi))
    (bigMV.mono fun R hr => hr.mono fun k sk i hi => transfer k i _ _ _ (sk i hi))
  obtain ⟨hk,hc,hb,size,⟨d,C,G,f,hf,models,rows⟩,hit⟩ :=
    harmonic_carrier_count E η v cover ξ s axis ha N D h hh α adm l sg old lev twist r c₀
      δ he ht tests norm compat x A Z tw s₀ Y Ω packet a L₀ base hK η₁ κ inj bound count L₁ J
      (patch.imp_right fun ⟨g,start,_,_,sh⟩ => ⟨g,start,sh⟩)
      level cuspidal central conduct full family univLaw analytic B hB tz H₀ J₀ lifts
  exact ⟨hk,hc,hb,size,⟨d,C,G,f,hf,models,rows,harmonic_conditional_limit E c q hc
    (fun _ => Real.pi_pos) C G K hK f hf wt carrier d rows⟩,hit⟩

end QuadraticTwists.Hilbert.Hecke
