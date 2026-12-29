import HilbertHarmonicPacketShell
import HilbertHarmonicIncompleteEuler

/-! §28, v1 lines 6687–6710. Recover local conductor bounds from
the actual invariant spaces. A sequence of finite families with
growing conductor caps can serve all fixed tests, even though the
available packet and the threshold in weight may depend on the test.
The full L-function is fixed before taking any cutoff. -/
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

theorem harmonic_cap_diagonal (Good : ℕ → ℕ → Prop)
    (each : ∀ r, ∀ᶠ k in atTop, Good r k) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ᶠ k in atTop, Good (R k) k := by
  let R := fun k => Nat.findGreatest (fun r => Good r k) k
  refine ⟨R,tendsto_atTop.2 fun r => ?_,?_⟩
  · filter_upwards [each r,eventually_ge_atTop r] with k hk hr
    exact le_of_not_gt fun h => Nat.findGreatest_is_greatest h hr hk
  filter_upwards [each 0] with k hk
  exact Nat.findGreatest_spec («P»:=fun r => Good r k) (Nat.zero_le k) hk

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_cap_dim (D : ∀ w hw, MixedFamily w (L w hw))
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {p : Finset ι}
    (A : TraceLevels E mixedTraceChar L component p)
    (w : E) (σ : (L w.val w.property).D.Ω) :
    (Nontrivial (invariantSpace (L w.val w.property).D ((A.family w).levels (A.R w)) σ) ↔
      (A.label w σ).1 ≤ A.R w) ∧
    ((A.label w σ).1 ≤ A.R w → ((D w.val w.property).label σ).1 ≤ A.R w) := by
  let T := (D w.val w.property).family
  have he : (A.family w).levels (A.R w) = T.levels (A.R w) := by
    ext g
    exact ((A.family w).member _ g).trans (T.member _ g).symm
  letI := (A.family w).finite (A.R w) σ
  have hm := (A.family w).dim (A.R w) σ
  constructor
  · have hp : 0 < Module.finrank ℂ (invariantSpace (L w.val w.property).D ((A.family w).levels (A.R w)) σ) ↔ Nontrivial (invariantSpace (L w.val w.property).D ((A.family w).levels (A.R w)) σ) := Module.finrank_pos_iff
    rw [← hp,hm]
    omega
  rw [he,T.dim] at hm
  omega

omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
theorem harmonic_cap_transfer (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (b : ι → Finset P → ℝ) (p S : Finset ι)
    (packet : harmonicPacketAt E L η ξ s h hh component α Lfin b p)
    (hs : ∀ i, (∀ w : E, (L w.val w.property).B.A (component w.val w.property i) ≠ 0) →
      (i ∈ p ↔ i ∈ S)) :
    harmonicPacketAt E L η ξ s h hh component α Lfin b S := by
  obtain ⟨q,hq,rest⟩ := packet
  refine ⟨q,hq.trans ?_,rest⟩
  ext i
  rw [Finset.mem_filter,Finset.mem_filter]
  apply and_congr_left
  intro hi
  apply hs
  intro w hz
  exact hi (Finset.prod_eq_zero w.property (by rw [dif_pos w.property,hz]))

def harmonicCapShell (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (b : ι → Finset P → ℝ)
    (adm : ι → Prop) : Prop :=
  ∃ (p : Finset ι)
    (A : TraceLevels E mixedTraceChar L component p),
    (∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1) ∧
    A.wwLevel.FullSupport ∧
    (∀ i, i ∈ p ↔ adm i ∧ ∀ w : E, Nontrivial (invariantSpace
      (L w.val w.property).D ((A.family w).levels (A.R w)) (component w.val w.property i))) ∧
    (∀ i ∈ p, ∀ w : E, let D := (L w.val w.property).D
      let σ := component w.val w.property i
      ∀ (U : Subgroup D.G), IsOpen (U : Set D.G) →
      ∀ Q : Submodule ℂ (D.X σ), (∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q) →
        (∃ y ∈ invariantSpace D U σ, y ≠ 0 ∧ y ∈ Q) → invariantSpace D U σ ≤ Q) ∧
    ∃ cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)),
    cusp ≤ harmonicCuspSpace (finitePGLHaar F) η ξ s ∧
  let K := ∏ j, 2 * (h j:ℝ)
  let n := fun j => 2*h j-1
  let even : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh j)).2
  let sat := fun i (q : Places S₀ K) => 2 * (α i (goodPlace q) : ℂ).re
  let c := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
  ∃ M : PacketModel E mixedTraceChar L component p (fun _ => 0) sat η n
    (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)),
  M.AllPowers ∧
  ∃ regular : M.ρ = traceRight (finitePGLHaar F) η,
  KLOperatorLaw η cusp n even ∧
  ∃ low : ∀ i u, M.fixedVector A i u ∈ cusp,
  KLFixed η cusp (wwLevelIdeal E A.R) ≤ M.fixedSpan A ∧
  let vec := M.shellIn A regular (fun w => (mixed_prime_mem E w).mpr) low
  (∀ i ∈ p, ∃ (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
    (∀ w : P, TTPlaceRealization η (fun g => (ttFiniteInsert w g,1))
      (fun b => localClass (axisUnit b)) (mixedTraceChar w) (vec i).val (W w)) ∧
    (∀ j : V, TTPlaceRealization η (fun g : RealPGL => (1,Pi.mulSingle j g))
      (fun b : ℝ => localClass (axisUnit b)) charOne (vec i).val (R j)) ∧
    (∀ w (hw : w ∈ E) (y : (fieldAt w)ˣ) g,
      W w (localClass (mellinUnit y) * g) = whittakerAt w (L w hw) (component w hw i)
        ((L w hw).D.ρ (component w hw i) (originalEquiv w (L w hw) g)
          ((L w hw).h (component w hw i))) y.val) ∧
    (∀ w ∉ E, ‖(α i w:ℂ)‖ = 1) ∧
    (∀ w ∉ E, MixedSphericalTable w (W w) (α i w)) ∧
    (∀ j y hy, R j (mellinDiag y hy) = lowestWhittaker (h j) y) ∧
    (∀ j g θ, R j (g * realClass (klRotation θ)) =
      Complex.exp (θ * Complex.I) ^ (2*h j) * R j g) ∧
    Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) ∧
  ∀ reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal E A.R)),
  let ev := evaluation (KLFixed η cusp (wwLevelIdeal E A.R)) reps
  let φ := fun i z => ev z (vec i)
  let ρ := fun i => ttLineCoefficient E L ξ s (φ i)
  ∀ i ∈ p, c i ≠ 0 → b i E = ‖ρ i‖^2

include cover v axis ha in
theorem harmonic_cap_shell (D : ∀ w hw, MixedFamily w (L w hw))
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (b : ι → Finset P → ℝ) (adm : ι → Prop)
    (shell : harmonicCapShell E L η ξ s h hh component α Lfin b adm) :
    (∃ r : E → ℕ, ∀ w : E, ∀ σ, (L w.val w.property).B.A σ ≠ 0 →
      ((D w.val w.property).label σ).1 ≤ r w) ∧
    ∃ p : Finset ι, harmonicPacketAt E L η ξ s h hh component α Lfin b p ∧
    ∀ i, (∀ w : E, (L w.val w.property).B.A (component w.val w.property i) ≠ 0) →
      (i ∈ p ↔ adm i) ∧ (i ∈ p → 0 < b i E ∧ Differentiable ℂ (Lfin i) ∧
        MixedEulerRay E (α i) (Lfin i) ∧ ∀ w ∉ E, ‖(α i w : ℂ)‖ = 1) := by
  obtain ⟨p,A,vol,supp,occ,irr,cusp,inc,M,pow,reg,law,low,exh,models,coef⟩ := shell
  obtain ⟨reps,vectors,matchB⟩ := harmonic_packet_shell E L η v cover ξ s axis ha
    h hh component α Lfin p p A vol supp (fun _ _ => Iff.rfl) irr cusp inc M pow reg law low exh models
  obtain ⟨pkt,pos⟩ := matchB b (coef reps)
  refine ⟨⟨A.R,fun w σ hn => (harmonic_cap_dim E L D A w σ).2 (supp w σ hn)⟩,p,pkt,?_⟩
  intro i hi
  refine ⟨(occ i).trans (and_iff_left (fun w =>
    (harmonic_cap_dim E L D A w _).1.mpr (supp w _ (hi w)))),?_⟩
  intro hip
  have ht := (vectors i hip).1
  refine ⟨(pos i hip ?_).1,ht.1,ht.2.1,ht.2.2.1⟩
  exact Finset.prod_ne_zero_iff.mpr fun w hw => by rw [dif_pos hw]; exact hi ⟨w,hw⟩


variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w)) (component : ∀ w, ℕ → ι → (N w).D.Ω)
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ) (Lfin : ℕ → ι → ℂ → ℂ)
    (b : ℕ → ι → Finset (FinitePlace F) → ℝ) (adm : ℕ → ι → Prop)
    (models : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (h k) (hh k)
        (fun w _ => component w k) (α k) (Lfin k) (b k) (adm k))

include cover v axis ha models in
theorem harmonic_cap_families :
    let cond := fun k i (w : E) => ((D w.val).label (component w.val k i)).1
    ∃ (R : ℕ → ℕ) (S : ℕ → Finset ι), Tendsto R atTop atTop ∧
    (∀ k, ∀ i ∈ S k, 0 < b k i E) ∧
    (∀ᶠ k in atTop, ∀ i, i ∈ S k ↔ adm k i ∧ ∀ w, cond k i w ≤ R k) ∧
    (∀ᶠ k in atTop, ∀ i ∈ S k, Differentiable ℂ (Lfin k i) ∧
      MixedEulerRay E (α k i) (Lfin k i) ∧ ∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1) ∧
    (∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicPacketAt E T η ξ s (h k) (hh k)
        (fun w _ => component w k) (α k) (Lfin k) (b k) (S k)) := by
  intro cond
  let Good := fun r k : ℕ => ∃ t : Finset ι,
    (∀ i, i ∈ t ↔ adm k i ∧ ∀ w, cond k i w ≤ r) ∧
    ∀ i ∈ t, 0 < b k i E ∧ Differentiable ℂ (Lfin k i) ∧
      MixedEulerRay E (α k i) (Lfin k i) ∧ ∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1
  have each (r : ℕ) : ∀ᶠ k in atTop, Good r k := by
    choose U hU using fun w : P => harmonic_packet_cutoff w (N w) (D w)
      (mixed_trace_exact w) 0 r
    let T := fun w (_ : w ∈ E) => { N w with B := U w }
    let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
      ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
    filter_upwards [models (fun w _ => U w)] with k hk
    obtain ⟨_,p,_,hp⟩ := harmonic_cap_shell E T η v cover ξ s axis ha DT (h k) (hh k)
      (fun w _ => component w k) (α k) (Lfin k) (b k) (adm k) hk
    have active (i) (hi : ∀ w, cond k i w ≤ r) (w : E) :
        (U w.val).A (component w.val k i) ≠ 0 := by
      rw [hU,if_pos]
      · exact one_ne_zero
      simpa only [mul_zero,add_zero] using (hi w).trans (le_max_right 2 r)
    refine ⟨p.filter (fun i => ∀ w, cond k i w ≤ r),?_,?_⟩
    · intro i
      rw [Finset.mem_filter]
      exact and_congr_left fun hi => (hp i (active i hi)).1
    intro i hi
    obtain ⟨hip,hir⟩ := Finset.mem_filter.mp hi
    exact (hp i (active i hir)).2 hip
  obtain ⟨R,hR,hGood⟩ := harmonic_cap_diagonal Good each
  obtain ⟨k₀,hg⟩ := eventually_atTop.mp hGood
  choose! t ht using hg
  let S := fun k => if k₀ ≤ k then t k else ∅
  have spec : ∀ᶠ k in atTop, ∀ i, i ∈ S k ↔ adm k i ∧ ∀ w, cond k i w ≤ R k := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    simpa only [S,if_pos hk] using (ht k hk).1
  refine ⟨R,S,hR,?_,spec,?_,?_⟩
  · intro k i hi
    by_cases hk : k₀ ≤ k
    · rw [show S k = t k from if_pos hk] at hi
      exact ((ht k hk).2 i hi).1
    simp [S,hk] at hi
  · filter_upwards [eventually_ge_atTop k₀] with k hk
    intro i hi
    rw [show S k = t k from if_pos hk] at hi
    exact ((ht k hk).2 i hi).2
  intro B T
  let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
    ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
  have ready := fun k => harmonic_cap_shell E T η v cover ξ s axis ha DT (h k) (hh k)
    (fun w _ => component w k) (α k) (Lfin k) (b k) (adm k)
  obtain ⟨k',hk'⟩ := (models B).exists
  obtain ⟨r,hr⟩ := (ready k' hk').1
  filter_upwards [models B,spec,hR.eventually (eventually_ge_atTop (Finset.univ.sup r))]
    with k hk hS hlarge
  obtain ⟨p,hp,matchP⟩ := (ready k hk).2
  refine harmonic_cap_transfer E T η ξ s (h k) (hh k) (fun w _ => component w k)
    (α k) (Lfin k) (b k) p (S k) hp ?_
  intro i hi
  rw [(matchP i hi).1,hS]
  exact (and_iff_left fun w =>
    (hr w _ (hi w)).trans ((Finset.le_sup (f:=r) (Finset.mem_univ w)).trans hlarge)).symm

/- Compare the functions read from the shell with the family obtained
by clearing the local Euler polynomials of the full ray. This identifies
the functions on the whole plane, without division at the center. -/
include mass hm hρ cover v axis ha hu models in
theorem harmonic_growing_cap (ε : ℝ)
    (phase : ∀ᶠ k in atTop, (∏ j, (-1:ℝ)^((2*h k j-1+1)/2)) = ε)
    (Ω : ℕ → Finset ι) (Z : ℕ → ι → ℂ) (r : P → ℕ)
    (event : ∀ᶠ k in atTop, ∀ i ∈ Ω k, adm k i ∧
      ∀ w ∈ E, ((D w).label (component w k i)).1 ≤ r w)
    (fullRay : ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∃ (M : ℂ → ℂ) (a d : P → ℂ),
      Differentiable ℂ M ∧ harmonicFullRay a d M ∧ Z k i = M (1/2) ∧
      (∀ w ∉ E, a w + d w = (α k i w:ℂ)+(α k i w:ℂ)⁻¹ ∧ a w * d w = 1) ∧
      (∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)) :
    ∃ (R : ℕ → ℕ) (S : ℕ → Finset ι) (J : Finset P → ℕ → ι → ℂ → ℂ),
    Tendsto R atTop atTop ∧
    (∀ᶠ k in atTop, ∀ i, i ∈ S k ↔ adm k i ∧
      ∀ w ∈ E, ((D w).label (component w k i)).1 ≤ R k) ∧
    (∀ᶠ k in atTop, ∀ i ∈ Ω k, i ∈ S k ∧ 0 < b k i E ∧ J E k i = Lfin k i ∧
      ∀ T : Finset P, E ⊆ T → omittedEulerLaw T (J T k i (1/2)).re (Z k i) ∧
      ∀ z, J T k i z = Lfin k i z *
        ∏ w ∈ T \ E, harmonicEulerPoly w (α k i w) (α k i w:ℂ)⁻¹ z) ∧
    harmonicLocalRows N D component E (idealClassResidue F) ε
      (fun k => ∏ j, 2 * (h k j:ℝ)) S Ω
      (fun k i => adjointMass (b k i) (harmonicScale (h k)) E) Z := by
  obtain ⟨R,S,hR,pos,spec,ray,pkt⟩ :=
    harmonic_cap_families E η v cover ξ s axis ha N D component h hh α Lfin b adm models
  have sub : ∀ᶠ k in atTop, ∀ i ∈ Ω k, i ∈ S k ∧
      ∀ w ∈ E, ((D w).label (component w k i)).1 ≤ r w := by
    filter_upwards [event,spec,hR.eventually (eventually_ge_atTop (E.sup r))] with k he hs hr
    intro i hi
    obtain ⟨had,hc⟩ := he i hi
    exact ⟨(hs i).mpr ⟨had,fun w =>
      (hc w.val w.property).trans ((Finset.le_sup (f:=r) w.property).trans hr)⟩,hc⟩
  have unit : ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1 := (sub.and ray).mono fun _ hk i hi => (hk.2 i (hk.1 i hi).1).2.2
  obtain ⟨J,hJ⟩ := harmonic_incomplete_family E Ω α Z unit fullRay
  have eq : ∀ᶠ k in atTop, ∀ i ∈ Ω k, J E k i = Lfin k i := by
    filter_upwards [hJ,ray,sub] with k hj hr hs
    intro i hi
    have t := (hj i hi E (Finset.Subset.refl E)).1
    have u₀ := hr i (hs i hi).1
    exact mixed_ray_unique E (α k i) t.1 u₀.1 t.2.1 u₀.2.1
  refine ⟨R,S,J,hR,?_,?_,?_⟩
  · filter_upwards [spec] with k hs
    intro i
    rw [hs]
    exact and_congr_right fun _ =>
      ⟨fun t w hw => t ⟨w,hw⟩,fun t w => t w.val w.property⟩
  · filter_upwards [sub,hJ,eq] with k hs hj he
    intro i hi
    have ha' := (hs i hi).1
    refine ⟨ha',pos k i ha',he i hi,?_⟩
    intro T hT
    refine ⟨(hj i hi T hT).2.2.1,?_⟩
    rw [← he i hi]
    exact (hj i hi E (Finset.Subset.refl E)).2.2.2 T hT
  refine harmonic_packet_rows E η ν ρ μ mass hm hρ v u hu cover ξ s axis ha N D component h hh
    α Lfin b S Ω Z ε phase (fun k i hi => (pos k i hi).le)
    (ray.mono fun _ hk i hi => (hk i hi).2.2) r sub ?_ pkt
  filter_upwards [eq,hJ] with k he hj
  intro i hi
  rw [← he i hi]
  exact (hj i hi E (Finset.Subset.refl E)).2.1

end QuadraticTwists.Hilbert.Hecke
