import HilbertTTThreeRows
import HilbertHarmonicLocalQuarter

/-! §28, v1 lines 6595–6622 and 6687–6710. Fix a local test
before passing along a sequence of weights. The finite space may
depend on the test. Only the support of its multiplier needs to
agree with the ambient family. -/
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
set_option maxHeartbeats 2800000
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
local notation "f₀" => originalTests E mixedTraceChar L
local notation "I" => Ideal (𝓞 F)
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)

def harmonicScale (h : V → ℕ) := Real.sqrt (absDiscWW F) * ∏ j, projMass (2*h j-1)

def harmonicPacketAt (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (b : ι → Finset P → ℝ) (S : Finset ι) : Prop :=
  let K := ∏ j, 2 * (h j:ℝ)
  let n := fun j => 2*h j-1
  let even : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh j)).2
  let sat := fun i (q : Places S₀ K) => 2 * (α i (goodPlace q) : ℂ).re
  let c := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
  ∃ p : Finset ι, p.filter (fun i => c i ≠ 0) = S.filter (fun i => c i ≠ 0) ∧
  ∃ A : TraceLevels E mixedTraceChar L component p,
  (∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1) ∧
  ∃ M : PacketModel E mixedTraceChar L component p (fun _ => 0) sat η n
    (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)),
  M.AllPowers ∧
  ∃ regular : M.ρ = traceRight (finitePGLHaar F) η,
  A.wwLevel.FullSupport ∧
  ∃ cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)),
  KLOperatorLaw η cusp n even ∧
  ∃ low : ∀ i u, M.fixedVector A i u ∈ cusp,
  KLFixed η cusp (wwLevelIdeal E A.R) ≤ M.fixedSpan A ∧
  FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal E A.R)) ∧
  ∃ reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal E A.R)),
  let vec := M.shellIn A regular (fun w => (mixed_prime_mem E w).mpr) low
  let ev := evaluation (KLFixed η cusp (wwLevelIdeal E A.R)) reps
  let φ := fun i z => ev z (vec i)
  (∀ i ∈ p, TTSelectedWhittaker E L (fun w hw => component w hw i) (α i) ξ s (φ i) h (Lfin i)) ∧
  (∀ i ∈ p, c i ≠ 0 → b i E = ‖ttLineCoefficient E L ξ s (φ i)‖^2)

omit [IsTotallyReal F] [Countable F] [NumberField F] in
theorem harmonic_supported_sum {S p : Finset ι} {c : ι → ℝ}
    (hs : p.filter (fun i => c i ≠ 0) = S.filter (fun i => c i ≠ 0))
    (f : ι → ℝ) (hf : ∀ i, c i = 0 → f i = 0) :
    ∑ i ∈ S, f i = ∑ i ∈ p, f i := by
  have eq (T : Finset ι) : ∑ i ∈ T.filter (fun i => c i ≠ 0), f i = ∑ i ∈ T, f i :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i hi he =>
      hf i (by by_contra h; exact he (Finset.mem_filter.mpr ⟨hi,h⟩))
  rw [← eq S,← hs,eq]

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_supported_rows {S p : Finset ι} {c : ι → ℝ}
    (hs : p.filter (fun i => c i ≠ 0) = S.filter (fun i => c i ≠ 0))
    (m : ι → ℝ) (lam : ι → I → ℝ) (V₀ : ι → ℝ)
    (K X k B H W Z C : ℝ) (R : I → ℝ) :
    let w := fun i => m i * c i
    WW S₀ K B H p w lam →
    firstWtHyp S₀ K W Z p w (fun _ => 1) V₀ lam →
    sharpTTHyp S₀ X K k Z C p w V₀ lam R →
    WW S₀ K B H S w lam ∧ firstWtHyp S₀ K W Z S w (fun _ => 1) V₀ lam ∧
    sharpTTHyp S₀ X K k Z C S w V₀ lam R := by
  intro w ww wt tt
  refine ⟨?_,?_,?_⟩
  · intro a ha hu' hc
    rw [harmonic_supported_sum hs (fun i => w i * lam i a) (by intro i hi; simp [w,hi])]
    exact ww a ha hu' hc
  · intro a ha
    rw [harmonic_supported_sum hs (fun i => w i * 1 * (lam i a * V₀ i))
      (by intro i hi; simp [w,hi])]
    exact wt a ha
  · intro r hr
    rw [harmonic_supported_sum hs (fun i => w i * V₀ i ^ 2 * lam i (idealIndex r))
      (by intro i hi; simp [w,hi])]
    exact tt r hr

include v cover axis ha mass hm hρ hu in
theorem harmonic_packet_sequence (D : ∀ w hw, MixedFamily w (L w hw))
    (h : ℕ → V → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (component : ∀ w (hw : w ∈ E), ℕ → ι → (L w hw).D.Ω)
    (α : ℕ → ι → P → ℂˣ) (Lfin : ℕ → ι → ℂ → ℂ)
    (b : ℕ → ι → Finset P → ℝ) (S : ℕ → Finset ι) (ε : ℝ)
    (phase : ∀ᶠ k in atTop, (∏ j, (-1:ℝ)^((2*h k j-1+1)/2)) = ε)
    (packets : ∀ᶠ k in atTop, harmonicPacketAt E L η ξ s (h k) (hh k)
      (fun w hw => component w hw k) (α k) (Lfin k) (b k) (S k)) :
    let K := fun k => ∏ j, 2 * (h k j:ℝ)
    let κ := idealClassResidue F
    let V₀ := fun k i => (Lfin k i (1/2)).re
    let A := fun k i w => if hw : w ∈ E then (L w hw).B.A (component w hw k i) else 1
    let d := fun k i => adjointMass (b k i) (harmonicScale (h k)) E
    let w := fun k i => d k i * ∏ v ∈ E, A k i v
    let m := fun w => if hw : w ∈ E then ∫ x, (L w hw).B.A x ∂(L w hw).pl else 1
    let z := fun w => if hw : w ∈ E then
      ∫ x, (L w hw).B.A x * labelSign ((D w hw).label x).2 ∂(L w hw).pl else 1
    let plus := (∏ v ∈ E, m v) + ε * (∏ v ∈ E, z v)
    let f := fun k i => harmonicTraceCoeff E (α k i)
    (∃ H : ℝ, ∀ᶠ k in atTop, WW S₀ (K k) (∏ v ∈ E, m v) H (S k) (w k) (f k)) ∧
    (∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ k in atTop,
      firstWtHyp S₀ (K k) W plus (S k) (w k) (fun _ => 1) (V₀ k) (f k)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/3 → ∃ (H J e : ℝ) (C : ℕ → ℝ) (err : ℕ → I → ℝ),
      0 ≤ H ∧ 0 < e ∧ θ + e < 1/3 ∧ ∀ᶠ k in atTop, |C k| ≤ J ∧
      sharpTTHyp S₀ (K k^θ) (K k) (excludedResidue (removedPrimeIdeals E) κ)
        plus (C k) (S k) (w k) (V₀ k) (f k) (err k) ∧
      quarterBlocks S₀ (K k) H (e/2) (err k)) := by
  intro K κ V₀ A d w m z plus f
  obtain ⟨_,_,T,J,G,_,hT,hG,_,rows⟩ :=
    tt_three_rows (ι:=ι) E L η ν ρ μ mass hm hρ v u hu cover ξ s axis ha D
  choose C bound rb blocks row using fun k => rows (h k) (hh k)
  let err := fun k t =>
    (ttRegularRemainder E S₀ ρ f₀ ν (absDiscWW F) (zetaWW E) (h k) t).re
  let W := T ⟨1/10,by norm_num⟩
  have all (θ : ℝ) (hθ : 0 < θ) (ht : θ < 1/3) : ∀ᶠ k in atTop,
      WW S₀ (K k) (∏ v ∈ E, m v) (ttWWCost E L (1/4)) (S k) (w k) (f k) ∧
      firstWtHyp S₀ (K k) W plus (S k) (w k) (fun _ => 1) (V₀ k) (f k) ∧
      sharpTTHyp S₀ (K k^θ) (K k) (excludedResidue (removedPrimeIdeals E) κ)
        plus (C k) (S k) (w k) (V₀ k) (f k) (err k) := by
    filter_upwards [phase,packets] with k sign pkt
    obtain ⟨p,hs,levels,vol,M,powers,reg,supp,cusp,law,low,exh,dim,reps,data,hb⟩ := pkt
    have r := row k (component:=fun w hw => component w hw k) (p:=p)
      (α k) (Lfin k) (A:=levels) vol (M:=M) powers reg supp law low exh dim reps data
    have adj := r.2.2.2.2.2.2.2 θ hθ ht (b k) hb
    have hp : (∏ v ∈ E, m v) + (∏ j, (-1:ℝ)^((2*h k j-1+1)/2)) * (∏ v ∈ E, z v) = plus := by
      rw [sign]
    rw [← hp]
    exact harmonic_supported_rows E hs (d k) (f k) (V₀ k) (K k) (K k^θ)
      (excludedResidue (removedPrimeIdeals E) κ) (∏ v ∈ E, m v) (ttWWCost E L (1/4))
      W _ (C k) (err k) adj.2.1 adj.2.2.2.1 adj.2.2.2.2.2.1
  have base := all (1/4) (by norm_num) (by norm_num)
  refine ⟨⟨_,base.mono fun _ hk => hk.1⟩,⟨W,hT _,base.mono fun _ hk => hk.2.1⟩,?_⟩
  intro θ hθ ht
  let e := (1/3-θ)/2
  have he : 0 < e := by unfold e; linarith
  let δ : {x : ℝ // 0 < x} := ⟨e/2,half_pos he⟩
  refine ⟨G δ,J,e,C,err,hG _,he,by unfold e; linarith,?_⟩
  exact (all θ hθ ht).mono fun k hk => ⟨bound k,hk.2.2,blocks k δ⟩

omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
theorem harmonic_packet_value (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (b : ι → Finset P → ℝ) (S : Finset ι)
    (packet : harmonicPacketAt E L η ξ s h hh component α Lfin b S)
    (i : ι) (hi : i ∈ S)
    (active : ∀ w hw, (L w hw).B.A (component w hw i) = 1) :
    ((Lfin i (1/2)).re : ℂ) = Lfin i (1/2) := by
  obtain ⟨p,hs,_,_,_,_,_,_,_,_,_,_,_,_,data,_⟩ := packet
  have hp : i ∈ p := by
    have a : (∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1) = 1 :=
      Finset.prod_eq_one fun w hw => by rw [dif_pos hw,active]
    have e := Finset.ext_iff.mp hs i
    simp only [Finset.mem_filter] at e
    exact (e.mpr ⟨hi,a.trans_ne one_ne_zero⟩).1
  have t := data i hp
  apply Complex.conj_eq_iff_re.mp
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    mixed_ray_real E (α i) t.2.2.1 (Lfin i) t.1 t.2.1 (1/2)

include v cover axis ha mass hm hρ hu in
theorem harmonic_packet_rows
    (N : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w)) (component : ∀ w, ℕ → ι → (N w).D.Ω)
    (h : ℕ → V → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → P → ℂˣ) (Lfin : ℕ → ι → ℂ → ℂ)
    (b : ℕ → ι → Finset P → ℝ) (S Ω : ℕ → Finset ι) (Z : ℕ → ι → ℂ) (ε : ℝ)
    (phase : ∀ᶠ k in atTop, (∏ j, (-1:ℝ)^((2*h k j-1+1)/2)) = ε)
    (pos : ∀ k, ∀ i ∈ S k, 0 ≤ b k i E)
    (unit : ∀ᶠ k in atTop, ∀ i ∈ S k, ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (r : P → ℕ)
    (cond : ∀ᶠ k in atTop, ∀ i ∈ Ω k, i ∈ S k ∧
      ∀ w ∈ E, ((D w).label (component w k i)).1 ≤ r w)
    (localEuler : ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∃ a d : P → ℂ,
      (∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1) ∧
      Z k i = Lfin k i (1/2) * ∏ w ∈ E, goodEuler w (a w) (d w) (1/2))
    (packets : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let R := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicPacketAt E R η ξ s (h k) (hh k)
        (fun w _ => component w k) (α k) (Lfin k) (b k) (S k)) :
    harmonicLocalRows N D component E (idealClassResidue F) ε
      (fun k => ∏ j, 2 * (h k j:ℝ)) S Ω
      (fun k i => adjointMass (b k i) (harmonicScale (h k)) E) Z := by
  refine ⟨?_,α,fun k i => (Lfin k i (1/2)).re,unit,?_,?_⟩
  · intro k i hi
    apply div_nonneg (pos k i hi)
    unfold harmonicScale
    rw [mul_right_comm]
    exact (spectralDen_pos E (fun j => 2*h k j-1) (fun j => (tt_row_weight (hh k j)).1)).le
  · choose U hU using fun w : P => harmonic_packet_cutoff w (N w) (D w)
      (mixed_trace_exact w) 0 (r w)
    let R := fun w (_ : w ∈ E) => { N w with B := U w }
    filter_upwards [packets (fun w _ => U w),cond,localEuler] with k pk ck ek
    intro i hi _
    obtain ⟨a,d,had,hz⟩ := ek i hi
    have hc := ck i hi
    have eq := harmonic_packet_value E R η ξ s (h k) (hh k) (fun w _ => component w k)
      (α k) (Lfin k) (b k) (S k) pk i hc.1 (fun w hw => by
        change (U w).A _ = 1
        rw [hU,if_pos]
        simpa using (hc.2 w hw).trans (le_max_right 2 (r w)))
    exact ⟨a,d,had,by rw [eq]; exact hz⟩
  intro B
  let R := fun w hw => { N w with B := B w hw }
  let D' : ∀ w hw, MixedFamily w (R w hw) := fun w _ =>
    ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
  exact harmonic_packet_sequence E R η ν ρ μ mass hm hρ v u hu cover ξ s axis ha D'
    h hh (fun w _ => component w) α Lfin b S ε phase (packets B)

end QuadraticTwists.Hilbert.Hecke
