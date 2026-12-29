import HilbertTTPacketRow
import HilbertTTWhittakerPeriod
import HilbertTTNormCompact
import HilbertMixedFirstRow
import HilbertKLKernel
import HilbertPowerShell

/-! §§24 and 28, v1 lines 5455–5472, 5487–5519 and 6464–6475.
Realize both rows on the zero-exponent packet. Knightly–Li Prop. 4.1
enters through the common cuspidal operator law. The local input at
all powers follows the normalization of their Prop. 4.4. No identification
of a line with an operator image is needed at a zero multiplier. -/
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
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Y" => mellinClass F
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
    {κ : ℝ}

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "f₀" => originalTests E mixedTraceChar L
local notation "I" => Ideal (𝓞 F)
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)

include mass hm hρ v hu cover axis ha in
theorem tt_common_packet {ι : Type}
    (D : ∀ w hw, MixedFamily w (L w hw))
    (one : Module.finrank ℚ F = 1 → κ = 1)
    (coeff : 2 ≤ Module.finrank ℚ F → ∃ A : ℝ, 0 ≤ A ∧ ∀ m : ℕ, 1 ≤ m →
      |(↑(∑ k ∈ Finset.Icc 1 m, (idealNormFiber F k).card) : ℝ) - κ*m|
        ≤ A * (m : ℝ)^(1-1/(Module.finrank ℚ F : ℝ))) :
    let k := excludedResidue (removedPrimeIdeals E) κ
    let mass₀ := fun w => if hw : w ∈ E then ∫ x, (L w hw).B.A x ∂(L w hw).pl else 1
    let sign₀ := fun w => if hw : w ∈ E then
      ∫ x, (L w hw).B.A x * labelSign ((D w hw).label x).2 ∂(L w hw).pl else 1
    0 < k ∧ k = κ / zetaWW E ∧
    ∃ (T : {ε : ℝ // 0 < ε} → ℝ) (J : ℝ) (G : {ε : ℝ // 0 < ε} → ℝ), (∀ ε, 0 ≤ T ε) ∧ (∀ ε, 0 ≤ G ε) ∧
    ∀ h : V → ℕ, ∀ hh : ∀ j, 2 ≤ h j,
    let K := ∏ j, 2 * (h j:ℝ)
    let n := fun j => 2*h j-1
    let B := (∏ w ∈ E, mass₀ w) + (∏ j, (-1:ℝ)^((n j+1)/2)) * (∏ w ∈ E, sign₀ w)
    let R := ttRegularRemainder E S₀ ρ f₀ ν (absDiscWW F) (zetaWW E) h
    ∃ C : ℝ, |C| ≤ J ∧
    (∀ ε, quarterBlocks S₀ K (G ε) ε.val (fun m => (R m).re)) ∧
    let even : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh j)).2
    ∀ {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {p : Finset ι}
      (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ),
    let sat := fun i (q : Places S₀ K) => 2 * (α i (goodPlace q) : ℂ).re
    ∀ {A : TraceLevels E mixedTraceChar L component p}
      (vol : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
      {M : PacketModel E mixedTraceChar L component p (fun _ => 0) sat η n
        (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
      (_powers : M.AllPowers)
      (regular : M.ρ = traceRight (finitePGLHaar F) η)
      (_support : A.wwLevel.FullSupport)
      {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
      (_law : KLOperatorLaw η cusp n even)
      (low : ∀ i u, M.fixedVector A i u ∈ cusp)
      (_exhaust : KLFixed η cusp (wwLevelIdeal E A.R) ≤ M.fixedSpan A)
      (_dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal E A.R)))
      (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal E A.R))),
    let bad := fun w => (mixed_prime_mem E w).symm
    let vec := M.shellIn A regular (fun w => (bad w).mp) low
    let ev := evaluation (KLFixed η cusp (wwLevelIdeal E A.R)) reps
    let φ := fun i z => ev z (vec i)
    let a := fun i => ttLineCoefficient E L ξ s (φ i)
    let c := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    let central := fun i => Lfin i (1/2)
    let lam := fun i => harmonicTraceCoeff E (α i)
    (∀ i ∈ p, TTSelectedWhittaker E L (fun w hw => component w hw i) (α i) ξ s (φ i) h (Lfin i)) →
    (∀ ε : {x : ℝ // 0 < x}, generalWtHyp S₀ K ε.val (T ε) B p (fun i => spectralMass E n (a i) * c i) (fun _ => 1)
      (fun i => (central i).re) lam) ∧
    firstWtHyp S₀ K (T ⟨1/10,by norm_num⟩) B p (fun i => spectralMass E n (a i) * c i) (fun _ => 1)
      (fun i => (central i).re) lam ∧
    (∀ X : ℝ, X ≤ K → X^2 ≤ K →
      sharpTTHyp S₀ X K k B C p (fun i => spectralMass E n (a i) * c i)
        (fun i => (central i).re) lam (fun m => (R m).re)) ∧
    ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ b : ι → Finset P → ℝ,
      (∀ i ∈ p, c i ≠ 0 → b i E = ‖a i‖^2) →
      let w := fun i => adjointMass (b i) (Real.sqrt (absDiscWW F) * ∏ j, projMass (n j)) E * c i
      let X := K^θ
      (∀ ε : {x : ℝ // 0 < x}, generalWtHyp S₀ K ε.val (T ε) B p w (fun _ => 1) (fun i => (central i).re) lam) ∧
      firstWtHyp S₀ K (T ⟨1/10,by norm_num⟩) B p w (fun _ => 1) (fun i => (central i).re) lam ∧
      sharpTTHyp S₀ X K k B C p w (fun i => (central i).re) lam (fun m => (R m).re) ∧
      sharpSecond S₀ X p w (fun i => (central i).re) lam =
        2*k*(B*sharpQuadratic S₀ X (Real.log K) + C*idealHarmonic S₀ X) +
          squareTraceError S₀ X (sharpIdealX S₀ X) (fun m => (R m).re) := by
  intro k mass₀ sign₀
  have compact := tt_norm_one_compact (F:=F)
  obtain ⟨hk,hke,J,G,hG,tt⟩ := tt_packet_sharp_row E L η ν ρ μ mass hm hρ v compact u hu
    cover D one coeff
  choose T hT wt using fun ε : {x : ℝ // 0 < x} =>
    mixed_central_first_row (ι:=ι) v ν ρ μ mass hm hρ u hu ξ s axis ha
      E cover L D ε.property
  refine ⟨hk,hke,T,J,G,hT,hG,?_⟩
  intro h hh K n B R
  obtain ⟨C,hC,blocks,row⟩ := tt h hh
  refine ⟨C,hC,blocks,?_⟩
  intro even component p α Lfin sat A vol M powers regular support cusp law low exhaust
    dim reps bad vec ev φ a c central lam data
  let X := KLFixed η cusp (wwLevelIdeal E A.R)
  letI := dim
  have hn (j) : 3 ≤ n j := (tt_row_weight (hh j)).1
  let kl := fun j => tt_real_projector_integrable (η j) (hn j) (even j)
  have hk' : (∏ j, mixedWeights n j) = K := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have he : n j + 1 = 2*h j := by have := hh j; unfold n; omega
    unfold mixedWeights
    exact_mod_cast he
  have unit (i) (hi : i ∈ p) := (data i hi).2.2.1
  have ray (i) (hi : i ∈ p) := And.intro (data i hi).1 (data i hi).2.1
  have hl (i) (hi : i ∈ p) := tt_selected_whittaker E ν ρ μ mass hm hρ L
    (fun w hw => component w hw i) (α i) u hu ξ s (φ i) (evaluation_cont X reps (vec i))
    v compact cover h hh (Lfin i) (data i hi)
  have both (ε : {x : ℝ // 0 < x}) := wt ε n hn even K hk' p component α unit kl (levels:=A) vol («P»:=M) powers
    regular support law low exhaust dim reps Lfin (fun i hi _ => (hl i hi).1)
  have first := ((both ⟨1/10,by norm_num⟩).2 rfl).1
  let N := M.atPowers powers
  let Q := (N 0).canonicalPacket A regular (fun w => (bad w).mp) low exhaust
  let e := X.subtypeₗᵢ
  let op := fun r => (N r).restrictedOperator even kl regular A.wwLevel support hn law e (subtype_full X)
  have action := fun r => (N r).restricted_action even kl regular A.wwLevel support hn law e (subtype_full X)
  have kill := fun r => (N r).restricted_kill even kl regular A.wwLevel support hn law e (subtype_full X)
  have right := fun r => (N r).trace_convolution even kl regular
  have second := row (component:=component) (p:=p) α a Lfin unit ray (A:=A) vol N Q
    (fun _ _ _ => rfl) (stdOrthonormalBasis ℂ ↥X) op right action kill ev
    (evaluation_ae X reps) (evaluation_cont X reps)
    (fun i hi => (hl i hi).2.2.1) (fun i hi => (hl i hi).2.2.2)
  refine ⟨fun ε => (both ε).1,first,second.1,?_⟩
  intro θ hθ ht b hb w Y₀
  refine ⟨?_,?_,second.2 θ hθ ht b hb⟩
  · intro ε m hm'
    have hw (i) (hi : i ∈ p) : w i = spectralMass E n (a i) * c i := by
      unfold w
      by_cases hz : c i = 0
      · simp [hz]
      rw [adjoint_packet_mass E n (b i) (a i) (hb i hi hz)]
    refine le_trans (le_of_eq ?_) ((both ε).1 m hm')
    congr 2
    exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]; rfl
  exact mixed_first_packet_transfer E n p a c (fun i => (central i).re) α unit first
    p c (fun i => (central i).re) b α id (Set.injOn_id _) (by simp)
    (fun i hi hc => ⟨rfl,hb i hi hc,fun _ => ⟨rfl,unit i hi,fun _ => rfl⟩⟩)

end QuadraticTwists.Hilbert.Hecke
