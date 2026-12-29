import HilbertHarmonicIntrinsicCount
import HilbertHarmonicUnsignedCount

/-! §30, 7043–7058. Assemble only the WW part of the growing shells.
The same field factor applies to each indexed prescription. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel

section Shell
local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)

variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar

variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (x : ∀ w, ι → (N w).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (D₀ : ∀ w, MixedFamily w (N w)) (hh₀ : ∀ k j, 2 ≤ H k j)
    (adm₀ : ℕ → ι → Prop) (L₀ : ℕ → ι → ℂ → ℂ)

include cover v axis ha in
theorem harmonic_unsigned_shells
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (base : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x H α₀ W block D₀ hh₀ adm₀ L₀ B k)
    (large : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x H α₀ W block D₀ hh₀ adm₀ (L₁ R) B k)
    (Ω : ℕ → Finset ι) (r c : P → ℕ)
    (event : ∀ k, ∀ i ∈ Ω k, adm₀ k i ∧
      (∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) ∧
      ∀ w, ((D₀ w).label (x w i)).1 ≤ max 2 (c w + 2*r w))
    :
    let occ := harmonicCoefficientAt η ξ s N x H α₀ W block
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    ∃ active : ℕ → ι → Prop, (∀ k i, active k i → adm₀ k i) ∧
      (∀ k, ∀ i ∈ Ω k, active k i) ∧
      ∃ cap : ℕ → ℕ, Tendsto cap atTop atTop ∧ ∀ᶠ R : ℝ in atTop, ∃ S : ℕ → Finset ι,
        (∀ k i, i ∈ S k ↔
          (active k i ∧ ∀ w, ((D₀ w).label (x w i)).1 ≤
            max (cap k) (max 2 (c w + 2*r w))) ∧
          ∀ w ∉ adjointCutoff E R, ((D₀ w).label (x w i)).1 = 0) ∧
        harmonicUnsignedTests N (fun w _ => x w) (adjointCutoff E R)
          (fun k => ∏ j, 2*(H k j:ℝ)) S
          (fun k i => adjointWeightedMass (fun j => 2*H k j-1) (a k) (adjointCutoff E R) i) := by
  intro occ
  obtain ⟨a,sel,zero,eq,models,_,_⟩ := harmonic_joint_shells E η v cover ξ s axis ha
    N x H α₀ W block D₀ hh₀ adm₀ L₀ sep L₁ base large
  refine ⟨a,sel,zero,eq,?_⟩
  let b := fun k i U => ‖a k i U‖^2
  let eligible := fun (U : Finset P) k i =>
    adm₀ k i ∧ ∀ w ∉ U, ((D₀ w).label (x w i)).1 = 0
  let bound := fun w => max 2 (c w + 2*r w)
  have cov (U : Finset P) (inc : E ⊆ U) (w : P)
      (hw : w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F)) : w ∈ U := inc (cover w hw)
  obtain ⟨t,ht⟩ := eventually_atTop.1 models
  let G := adjointCutoff E t
  have inc : E ⊆ G := subset_union_left
  let L := fun n : ℕ => L₁ (max t (n:ℝ))
  have shells (n : ℕ) : let U := adjointCutoff G (n:ℝ)
      ∀ B : ∀ w ∈ U, SpectralTest (N w).D (N w).h,
        let T := fun w hw => { N w with B := B w hw }
        ∀ᶠ k in atTop, harmonicCapShell U T η ξ s (H k) (hh₀ k)
          (fun w _ => x w) (α₀ k) (L n k) (b k) (eligible U k) := by
    unfold G
    rw [harmonic_cutoff_nested]
    exact ht _ (le_max_left _ _)
  let U := fun n : ℕ => adjointCutoff G (n:ℝ)
  let level := fun (_ : ℕ) i w => ((D₀ w).label (x w i)).1
  have sub (n) : E ⊆ U n := inc.trans subset_union_left
  have mono : Monotone U := by
    intro n l hnl w hw
    by_cases he : w ∈ G
    · exact show w ∈ U l from mem_union_left _ he
    have hq := ((adjoint_cutoff_mem G (n:ℝ) w).2.mp (mem_sdiff.mpr ⟨hw,he⟩)).2
    exact (mem_sdiff.mp ((adjoint_cutoff_mem G (l:ℝ) w).2.mpr
      ⟨he,hq.trans (by exact_mod_cast hnl)⟩)).1
  choose limit p growth _pos spec _reg packets using fun n =>
    harmonic_cap_families (U n) η v (cov _ (sub n)) ξ s axis ha N D₀ (fun w _ => x w)
      H hh₀ α₀ (L n) b (eligible (U n)) (shells n)
  obtain ⟨cap,active,hcap,subset,hit,select⟩ := harmonic_diagonal_selection U mono level bound
    Ω adm₀ p limit growth spec
  refine ⟨active,subset,fun k i hi => hit k i hi (event k i hi).1,cap,hcap,?_⟩
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (0:ℝ)] with R hr hR
  rw [← max_eq_right hr,← harmonic_cutoff_nested]
  change ∃ S : ℕ → Finset ι, (∀ k i, i ∈ S k ↔
    (active k i ∧ ∀ w, level k i w ≤ max (cap k) (bound w)) ∧
      ∀ w ∉ adjointCutoff G R, level k i w = 0) ∧
    harmonicUnsignedTests N (fun w _ => x w) (adjointCutoff G R)
      (fun k => ∏ j, 2*(H k j:ℝ)) S
      (fun k i => adjointWeightedMass (fun j => 2*H k j-1) (a k) (adjointCutoff G R) i)
  rw [harmonic_cutoff_floor G R hR]
  let n := ⌊R⌋₊
  obtain ⟨S,law,small,agree⟩ := select n
  refine ⟨S,law,?_,?_⟩
  · intro k i _
    change 0 ≤ adjointMass (b k i) (harmonicScale (H k)) (U n)
    apply div_nonneg (sq_nonneg _)
    unfold harmonicScale
    rw [mul_right_comm]
    exact (spectralDen_pos (U n) (fun j => 2*H k j-1)
      (fun j => (tt_row_weight (hh₀ k j)).1)).le
  intro B _ w main
  let T := fun v (_ : v ∈ U n) => { N v with B := B v }
  let DT : ∀ v hv, MixedFamily v (T v hv) := fun v _ =>
    ⟨(D₀ v).label,(D₀ v).x,(D₀ v).family,(D₀ v).unram⟩
  obtain ⟨j,hj⟩ := (shells n (fun v _ => B v)).exists
  obtain ⟨u,hu⟩ := (harmonic_cap_shell (U n) T η v (cov _ (sub n)) ξ s axis ha
    DT (H j) (hh₀ j) (fun w _ => x w) (α₀ j) (L n j) (b j) (eligible (U n) j) hj).1
  refine ⟨ttWWCost (U n) T (1/4),?_⟩
  filter_upwards [packets n (fun v _ => B v),small,agree,
    hcap.eventually (eventually_ge_atTop (Finset.univ.sup u))] with k pk hs ha' hk
  have pkt := harmonic_cap_transfer (U n) T η ξ s (H k) (hh₀ k) (fun w _ => x w)
    (α₀ k) (L n k) (b k) (p n k) (S k) pk (by
      intro i hi
      exact ⟨fun hip => ha' i hip (fun w =>
        (hu w _ (hi w)).trans ((Finset.le_sup (f:=u) (Finset.mem_univ w)).trans hk)),
        fun hS => hs hS⟩)
  have ww := harmonic_packet_ww (U n) T η v (cov _ (sub n)) ξ s axis ha (H k) (hh₀ k)
    (fun w _ => x w) (α₀ k) (L n k) (b k) (S k) pkt
  have scale : (∏ v ∈ U n, familyIntegral (U n) mixedTraceChar T v) = main := by
    refine prod_congr rfl fun v hv => ?_
    change v ∈ U n at hv
    unfold familyIntegral
    rw [dif_pos hv]
  have coeff : (fun i => ∏ v ∈ U n, if hv : v ∈ U n then (T v hv).B.A (x v i) else 1) =
      fun i => ∏ v ∈ U n, (B v).A (x v i) := by
    funext i
    refine prod_congr rfl fun v hv => ?_
    rw [dif_pos hv]
  rw [scale,coeff] at ww
  refine ⟨fun i => harmonicTraceCoeff (U n) (α₀ k i),?_,ww⟩
  intro i _
  simp only [harmonicTraceCoeff,wwEulerCoeff_one,Complex.one_re]

end Shell

theorem harmonic_intrinsic_unsigned {Λ Χ : Type}
    (H : ℕ → InfinitePlace F → ℕ) (hh₀ : ∀ k j, 2 ≤ H k j)
    (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
  (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w : FinitePlace F, MixedFamily w (L w))
  (x : ∀ w : FinitePlace F, ι → (L w).D.Ω)
  (E : Finset (FinitePlace F)) (t : ∀ v : FinitePlace F, (L v).D.Ω → (L v).D.Ω)
  (r c : (FinitePlace F) → ℕ) (γ : (FinitePlace F) → Bool) (e : (FinitePlace F) → Option Bool) (d : (FinitePlace F) → Option ℕ)
  (adm : ℕ → ι → Prop) (ρ : ℕ → Finset ι) (tw : ι → ι)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (hl : ∀ v ∉ E, c v = 0)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v : (FinitePlace F), (D v).label (x v (tw i)) = (D v).label (t v (x v i)))
    (hu : ∀ k i, adm k i → ∀ v ∉ E, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v (tw i)).1 = ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (t w (x w i))) k i)
    (compatible : ∀ v ∈ E, ∃ y, (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) y))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (hK : Tendsto (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) atTop atTop)
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha₀ : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))

    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (L₀ : ℕ → ι → ℂ → ℂ)
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (base : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ L x H α₀ W block D hh₀ adm L₀ B k)
    (large : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ L x H α₀ W block D hh₀ adm (L₁ R) B k)
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (HD HX HU : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (lifts : ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C M HD HX HU family full
      (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j))
    (models : ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (ρ j).image tw,
      ∀ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (L w).D (L w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s L H α₀ x W block a B E j (L₀ j) i φ Z₁ R₁ →
        harmonicRayPacket η ξ s L H α₀ x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ →
        adjointImageModel E ξ s L H α₀ η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂) :
    let c₁ := adjointFieldConstant
      (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
        (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : InfinitePlace F => Real.pi)
    let b := ∏ v ∈ E, (L v).pl.real {x | (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, (((fun (n : ℕ) (j : InfinitePlace F) => 2*H n j) n u:ℝ)-1))
    0 < c₁ ∧ 0 < b ∧ Tendsto (fun n => scal n * (ρ n).card) atTop (𝓝 b) := by
  intro c₁
  let K := fun n => ∏ j, 2*(H n j:ℝ)
  let Ω := fun n => (ρ n).image tw
  obtain ⟨bound,event,matchRows,selected⟩ := harmonic_indexed_carrier (F:=F) (ι:=ι) L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original
  obtain ⟨a,sel,_,_,active,sub,hit,cap,_,products⟩ := harmonic_unsigned_shells
    E η v cover ξ s axis ha₀ L x H α₀ W block D hh₀ adm L₀ sep L₁ base large Ω r c event
  let eligible := fun n i => active n i ∧ ∀ w, ((D w).label (x w i)).1 ≤
    max (cap n) (max 2 (c w + 2*r w))
  have select := selected eligible (fun n i hi => sub n i hi.1)
    (fun n i hi => ⟨hit n i hi,fun w => ((event n i hi).2.2 w).trans (le_max_right _ _)⟩)
  have size : ∀ᶠ j in atTop, (∏ u, (↑(2*H j u : ℕ) : ℝ)) = K j := by
    filter_upwards with j
    simp [K]
  obtain ⟨B₀,L₂,a',B,φ,Z',R,pos,ready,rows⟩ := adjoint_intrinsic_transport
    (F:=F) (ι:=ι) (Χ:=Χ) E η v cover ξ s axis ha₀ L D H hh₀ α₀ adm c r x tw ρ L₀ η₁
    W block m μ hm₁ hμ sep bound L₁ base large C M HD HX HU family full K size lifts
  specialize rows (by
    filter_upwards [ready,models] with cut hr hd
    filter_upwards [hr,hd] with j hj hj'
    intro i hi
    exact hj' i hi a' B _ _ _ _ _ _ (hj i hi).1 (hj i hi).2)
  refine ⟨pos,harmonic_unsigned_count L D (fun w _ => x w) E t (harmonicJointRule E c γ e d)
    r c data (harmonic_joint_fixed E c γ e d hl) compatible norm ?_ K hK Ω eligible
    (fun k i T => adjointWeightedMass (fun j => 2*H k j-1) (a k) T i) select products
    C M hc B₀ L₂ c₁ HD HX HU pos.le family full A ha analytic tz (fun n j => 2*H n j)
    (Χ:=Χ) ?_ ρ (fun _ => tw) (fun _ => ht.bijective) matchRows⟩
  · intro w hw' y
    simp only [harmonicJointRule,if_neg hw',twistPair]
  filter_upwards [rows] with cut hr
  filter_upwards [hr] with j hj
  exact hj (a j) (fun i _ U _ => sel j i U)

end QuadraticTwists.Hilbert.Hecke
