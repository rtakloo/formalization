import HilbertHarmonicGrowingCap
import HilbertHarmonicEitherSign

/-! §28, lines 6687–6710. At each fixed enlargement the same growing
conductor cap supplies the WW mass and the signed event rows. The
mass calculation requires neither a global sign nor a full ray. -/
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
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
    (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u μ)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    {ι : Type}

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "I" => Ideal (𝓞 F)
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar

include v cover axis ha in
theorem harmonic_packet_ww (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (b : ι → Finset P → ℝ) (S : Finset ι)
    (pkt : harmonicPacketAt E L η ξ s h hh component α Lfin b S) :
    let c := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    WW S₀ (∏ j, 2 * (h j:ℝ)) (∏ w ∈ E, familyIntegral E mixedTraceChar L w)
      (ttWWCost E L (1/4)) S (fun i => adjointMass (b i) (harmonicScale h) E * c i)
        (fun i => harmonicTraceCoeff E (α i)) := by
  intro c
  obtain ⟨p,hs,A,vol,M,powers,reg,supp,cusp,law,low,exh,dim,reps,data,hb⟩ := pkt
  have ww := tt_ww_sieve E L (tt_ww_packet E L η v cover ξ s axis ha h hh
    (component:=component) (p:=p) α (A:=A) vol (M:=M) powers reg supp law low exh dim reps
    (fun i hi => (data i hi).2.2.1))
  intro a ha' hu' hc
  rw [harmonic_supported_sum hs (fun i => adjointMass (b i) (harmonicScale h) E * c i *
    harmonicTraceCoeff E (α i) a) (by intro i hi; change c i = 0 at hi; simp [hi])]
  refine le_trans (le_of_eq ?_) (ww a ha' hu' hc)
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hz : c i = 0
  · unfold c at hz ⊢
    simp only [hz,mul_zero,zero_mul]
  unfold harmonicScale
  rw [adjoint_packet_mass E (fun j => 2*h j-1) (b i) _ (hb i hi hz)]

variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w)) (component : ∀ w, ℕ → ι → (N w).D.Ω)
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ) (Lfin : ℕ → ι → ℂ → ℂ)
    (b : ℕ → ι → Finset (FinitePlace F) → ℝ) (adm : ℕ → ι → Prop)

include v cover axis ha in
theorem harmonic_cap_ww (S : ℕ → Finset ι) (pos : ∀ k, ∀ i ∈ S k, 0 < b k i E)
    (packets : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicPacketAt E T η ξ s (h k) (hh k)
        (fun w _ => component w k) (α k) (Lfin k) (b k) (S k)) :
    harmonicMassRows N component E (fun k => ∏ j, 2 * (h k j:ℝ)) S
      (fun k i => adjointMass (b k i) (harmonicScale (h k)) E) := by
  refine ⟨?_,α,?_⟩
  · intro k i hi
    apply div_nonneg (pos k i hi).le
    unfold harmonicScale
    rw [mul_right_comm]
    exact (spectralDen_pos E (fun j => 2*h k j-1) (fun j => (tt_row_weight (hh k j)).1)).le
  intro B
  let T := fun w hw => { N w with B := B w hw }
  refine ⟨ttWWCost E T (1/4),?_⟩
  filter_upwards [packets B] with k pk
  exact harmonic_packet_ww E T η v cover ξ s axis ha (h k) (hh k)
    (fun w _ => component w k) (α k) (Lfin k) (b k) (S k) pk

open QuadraticTwists.Moments

/- At a fixed deletion set pass through the sieve and all three
mollifier estimates. Initial exceptional weights can be removed
from the packet without changing the lower bound. -/
omit [Countable F] in
theorem harmonic_cap_trace_lower {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    {Ω Ω' : ℕ → Finset ι} (eq : Ω' =ᶠ[atTop] Ω)
    {d : ℕ → ι → ℝ} {β : P → ℝ} {Z : ℕ → ι → ℂ}
    (tr : harmonicTraceData E (idealClassResidue F) K Ω' d β Z)
    (H : ℕ → ℝ) (hH : Tendsto H atTop atTop) :
    Lower (fun k => ∑ i ∈ harmonicFullEvent K H Ω Z k, d k i) ((∏ w ∈ E, β w)/4) := by
  obtain ⟨hd,hu,hκ,_,C,hC,count,_⟩ := ideal_class_count_normalized F
  unfold ttIdealCount at count
  obtain ⟨M,hM⟩ := ideal_mertens_of_count hκ hd hu hC count
  have typ := harmonic_trace_typical E hM hK tr
  have sm := harmonic_typical_cutoff E hκ hd hu hC count hM K hK Ω' d β Z typ
  have sh := harmonic_smooth_cutoff E hκ hd hu hC count hM K H hK hH Ω' d β Z sm
  have cut := harmonic_sharp_cutoff E hκ hd hu hC count hM K H hK Ω' d β Z sh
  have low := (harmonic_full_cutoff E K H Ω' d β Z hK hH cut).2
  intro p hp
  filter_upwards [low p hp,eq] with k hk heq
  unfold harmonicFullEvent at hk ⊢
  rw [heq] at hk
  exact hk

variable (E₀ : Finset (FinitePlace F)) (hE : E₀ ⊆ E)
    (twist : ∀ w, (N w).D.Ω → (N w).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c₀ : FinitePlace F → ℕ) (δ : ℕ → ℝ)
    (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (tests : ∀ w n, localTestConclusion (N w).D (D w).label (N w).h
      (twist w) (r w) (c₀ w) (Q w) (δ n))
    (norm : ∀ w ∉ E₀, (N w).D.μ ((D w).family.levels 0) = 1)
    (sph : ∀ w ∉ E₀, ∀ x, Q w (twistPair (D w).label (twist w) x) ↔ ((D w).label x).1 = 0)
    (Ω : ℕ → Finset ι)
    (packet : ∀ᶠ k in atTop, ∀ i, i ∈ Ω k ↔ adm k i ∧ ∀ w,
      Q w (twistPair (D w).label (twist w) (component w k i)))

/- The same finite truncation handles the entire prescription,
including spherical enlargement. Conductors on the event are bounded
by the support of the approximants, independently of their precision. -/
omit [Countable F] [IsTotallyReal F] in
include hE he ht tests sph packet in
theorem harmonic_cap_prescription (R : ℕ → ℕ) (S : ℕ → Finset ι)
    (hR : Tendsto R atTop atTop)
    (spec : ∀ᶠ k in atTop, ∀ i, i ∈ S k ↔ (adm k i ∧
      ∀ w ∉ E, ((D w).label (component w k i)).1 = 0) ∧
      ∀ w : E, ((D w.val).label (component w.val k i)).1 ≤ R k) :
    let T := fun k => (S k).filter (fun i => ∀ w ∉ E, ((D w).label (component w k i)).1 = 0)
    let U := fun k => (T k).filter (fun i => ∀ w, Q w
      (twistPair (D w).label (twist w) (component w k i)))
    T =ᶠ[atTop] S ∧ U =ᶠ[atTop] Ω ∧
    ∀ k, ∀ i ∈ U k, i ∈ T k ∧
      ∀ w ∈ E, ((D w).label (component w k i)).1 ≤ max 2 (c₀ w+2*r w) := by
  intro T U
  let R₀ := fun w => max 2 (c₀ w+2*r w)
  have bound (w : P) (x) (hx : Q w (twistPair (D w).label (twist w) x)) :
      ((D w).label x).1 ≤ R₀ w := by
    obtain ⟨_,_,sub,_⟩ := harmonic_local_limits w (N w) (D w) (mixed_trace_exact w)
      (twist w) (r w) (c₀ w) (Q w) δ he ht (tests w)
    exact sub hx
  refine ⟨?_,?_,?_⟩
  · filter_upwards [spec] with k hs
    exact Finset.filter_true_of_mem fun i hi => ((hs i).mp hi).1.2
  · filter_upwards [spec,packet,hR.eventually (eventually_ge_atTop (E.sup R₀))] with k hs hp hr
    ext i
    rw [hp]
    constructor
    · intro hi
      obtain ⟨hit,hq⟩ := Finset.mem_filter.mp hi
      exact ⟨((hs i).mp (Finset.mem_filter.mp hit).1).1.1,hq⟩
    rintro ⟨had,hq⟩
    have sp (w) (hw : w ∉ E) : ((D w).label (component w k i)).1 = 0 :=
      (sph w (mt (@hE w) hw) _).mp (hq w)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hs i).mpr ⟨⟨had,sp⟩,fun w =>
      (bound w.val _ (hq w.val)).trans ((Finset.le_sup (f:=R₀) w.property).trans hr)⟩,sp⟩,hq⟩
  intro k i hi
  obtain ⟨hit,hq⟩ := Finset.mem_filter.mp hi
  exact ⟨hit,fun w _ => bound w _ (hq w)⟩


/- For a fixed finite deletion set, choose one cap and one spherical
ambient family before the local prescription. The same families give the
mass limit for either sign and, with the additional sign and full-ray
inputs, the lower bound for the full central value. -/
include v cover axis ha in
theorem harmonic_cap_mass
    (models : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (h k) (hh k)
        (fun w _ => component w k) (α k) (Lfin k) (b k)
        (fun i => adm k i ∧ ∀ w ∉ E, ((D w).label (component w k i)).1 = 0))
    (hK : Tendsto (fun k => ∏ j, 2 * (h k j:ℝ)) atTop atTop) :
    let K := fun k => ∏ j, 2 * (h k j:ℝ)
    let d := fun k i => adjointMass (b k i) (harmonicScale (h k)) E
    ∃ (R : ℕ → ℕ) (T : ℕ → Finset ι), Tendsto R atTop atTop ∧
    (∀ᶠ k in atTop, ∀ i, i ∈ T k ↔ (adm k i ∧
      ∀ w ∉ E, ((D w).label (component w k i)).1 = 0) ∧
      ∀ w : E, ((D w.val).label (component w.val k i)).1 ≤ R k) ∧
    harmonicMassRows N component E K T d ∧
    ∀ (E₀ : Finset P), E₀ ⊆ E →
    ∀ (twist : ∀ w, (N w).D.Ω → (N w).D.Ω)
      (Q : P → JointLabel → Prop) (r c₀ : P → ℕ) (δ : ℕ → ℝ),
    (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
    (∀ w n, localTestConclusion (N w).D (D w).label (N w).h
      (twist w) (r w) (c₀ w) (Q w) (δ n)) →
    (∀ w ∉ E₀, (N w).D.μ ((D w).family.levels 0) = 1) →
    (∀ w ∉ E₀, ∀ x, Q w (twistPair (D w).label (twist w) x) ↔ ((D w).label x).1 = 0) →
    ∀ Ω : ℕ → Finset ι,
    (∀ᶠ k in atTop, ∀ i, i ∈ Ω k ↔ adm k i ∧ ∀ w,
      Q w (twistPair (D w).label (twist w) (component w k i))) →
    let β := fun w => (N w).pl.real {x | Q w (twistPair (D w).label (twist w) x)}
    Tendsto (fun k => ∑ i ∈ Ω k, d k i) atTop (𝓝 (∏ w ∈ E₀, β w)) ∧
    ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
      [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
      (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure],
    (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
    μ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) →
    ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) →
    ∀ u : Set (AdeleRing (𝓞 F) F)ˣ, IsAddFundamentalDomain (Additive Fˣ) u μ →
    ∀ (ε : ℝ) (σ : P → ℝ) (Z : ℕ → ι → ℂ),
    (∀ᶠ k in atTop, (∏ j, (-1:ℝ)^((2*h k j-1+1)/2)) = ε) →
    (∀ w ∈ E₀, ∀ x, Q w (twistPair (D w).label (twist w) x) →
      labelSign ((D w).label x).2 = σ w) →
    ε * (∏ w ∈ E₀, σ w) = 1 →
    (∀ᶠ k in atTop, ∀ i ∈ Ω k, ∃ (M : ℂ → ℂ) (a c : P → ℂ),
      Differentiable ℂ M ∧ harmonicFullRay a c M ∧ Z k i = M (1/2) ∧
      (∀ w ∉ E, a w + c w = (α k i w:ℂ)+(α k i w:ℂ)⁻¹ ∧ a w * c w = 1) ∧
      (∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖c w‖ ≤ 1)) →
    harmonicLocalRows N D component E (idealClassResidue F) ε K T Ω d Z ∧
    ∀ H : ℕ → ℝ, Tendsto H atTop atTop →
      Lower (fun k => ∑ i ∈ harmonicFullEvent K H Ω Z k, d k i) ((∏ w ∈ E₀, β w)/4) := by
  intro K d
  let sp := fun k i => ∀ w ∉ E, ((D w).label (component w k i)).1 = 0
  obtain ⟨R,S,hR,pos,spec,ray,pkt⟩ :=
    harmonic_cap_families E η v cover ξ s axis ha N D component h hh α Lfin b
      (fun k i => adm k i ∧ sp k i) models
  let T := fun k => (S k).filter (sp k)
  have hT : T =ᶠ[atTop] S := by
    filter_upwards [spec] with k hs
    exact Finset.filter_true_of_mem fun i hi => ((hs i).mp hi).1.2
  have posT (k) (i) (hi : i ∈ T k) := pos k i (Finset.mem_filter.mp hi).1
  have pktT (B : ∀ w ∈ E, SpectralTest (N w).D (N w).h) :
      let L := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicPacketAt E L η ξ s (h k) (hh k)
        (fun w _ => component w k) (α k) (Lfin k) (b k) (T k) := by
    filter_upwards [pkt B,hT] with k pk eq
    rw [eq]
    exact pk
  have ww := harmonic_cap_ww E η v cover ξ s axis ha N component h hh α Lfin b T posT pktT
  refine ⟨R,T,hR,?_,ww,?_⟩
  · filter_upwards [hT,spec] with k eq hs
    rw [eq]
    exact hs
  intro E₀ hE twist Q r c₀ δ he ht tests norm sph Ω packet β
  let U := fun k => (T k).filter (fun i => ∀ w, Q w
    (twistPair (D w).label (twist w) (component w k i)))
  have specU : U =ᶠ[atTop] Ω ∧ ∀ k, ∀ i ∈ U k, i ∈ T k ∧
      ∀ w ∈ E, ((D w).label (component w k i)).1 ≤ max 2 (c₀ w+2*r w) :=
    (harmonic_cap_prescription E N D component adm E₀ hE twist Q r c₀ δ he ht tests
      sph Ω packet R S hR spec).2
  let active := fun k i => i ∈ T k
  have amb (k i) : i ∈ T k ↔ active k i ∧ sp k i :=
    ⟨fun hi => ⟨hi,(Finset.mem_filter.mp hi).2⟩,And.left⟩
  have sel (k i) : i ∈ U k ↔ active k i ∧ ∀ w,
      Q w (twistPair (D w).label (twist w) (component w k i)) := Finset.mem_filter
  constructor
  · have lim := harmonic_either_sign_mass N D component E₀ twist Q r c₀ δ active
      mixed_trace_exact he ht tests norm sph hE hK amb sel ww
    refine lim.congr' ?_
    filter_upwards [specU.1] with k eq
    rw [eq]
  intro ν ρ _ _ μ _ mass hm hρ u hu ε σ Z phase hs sign fullRay
  have sub : ∀ᶠ k in atTop, ∀ i ∈ Ω k, i ∈ T k ∧
      ∀ w ∈ E, ((D w).label (component w k i)).1 ≤ max 2 (c₀ w+2*r w) := by
    filter_upwards [specU.1] with k eq
    rw [← eq]
    exact specU.2 k
  have eul := harmonic_packet_local_euler E Ω α Lfin Z
    ((sub.and ray).mono fun _ hk i hi => hk.2 i (Finset.mem_filter.mp (hk.1 i hi).1).1) fullRay
  have rows := harmonic_packet_rows E η ν ρ μ mass hm hρ v u hu cover ξ s axis ha N D component
    h hh α Lfin b T Ω Z ε phase (fun k i hi => (posT k i hi).le)
    (ray.mono fun _ hk i hi => (hk i (Finset.mem_filter.mp hi).1).2.2)
    (fun w => max 2 (c₀ w+2*r w)) sub eul pktT
  refine ⟨rows,?_⟩
  have rowsU : harmonicLocalRows N D component E (idealClassResidue F) ε K T U d Z := by
    obtain ⟨nn,a,Y,unit,law,tr⟩ := rows
    refine ⟨nn,a,Y,unit,?_,tr⟩
    filter_upwards [specU.1,law] with k eq hk
    rw [eq]
    exact hk
  have tr := harmonic_local_trace_data N D component E₀ twist Q r c₀ δ ε σ active
    mixed_trace_exact he ht tests norm sph hs sign hE amb sel rowsU
  have prodEq : (∏ w ∈ E, β w) = ∏ w ∈ E₀, β w :=
    (harmonic_spherical_enlarge E₀ N D norm
      (fun w => {x | Q w (twistPair (D w).label (twist w) x)}) sph).2.1 E hE
  rw [← prodEq]
  exact harmonic_cap_trace_lower E hK specU.1 tr

end QuadraticTwists.Hilbert.Hecke

