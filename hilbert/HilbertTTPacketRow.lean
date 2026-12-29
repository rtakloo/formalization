import HilbertTTPacketFormula
import HilbertTTSharpRow
import HilbertIdealResidueCount
import HilbertTTRealIntegrable

/-! §§24 and 28, v1 lines 5455–5472 and 6464–6475. One common
invariant space and one family of torus periods for all Hecke tests.
The tensor realization is transported using the model vectors, so
the chosen line and its period do not depend on the ideal. -/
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
set_option maxHeartbeats 800000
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
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u μ)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    {κ : ℝ}

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "f₀" => originalTests E mixedTraceChar L
local notation "I" => Ideal (𝓞 F)
local notation "S₀" => mixedPrimeSet E

omit [IsTotallyReal F] [Countable F] in
theorem tt_original_smooth (w : E) : IsLocallyConstant ((f₀).test w.val) := by
  change IsLocallyConstant (if hw : w.val ∈ E then originalAt w.val (L w.val hw) else 0)
  rw [dif_pos w.property]
  let N := L w.val w.property
  exact N.B.smooth.1.comp_continuous (IsHomeomorph.homeomorph N.H.e N.homeo).continuous

omit [IsTotallyReal F] [Countable F] in
theorem tt_packet_to_sharp {ι : Type} (h : V → ℕ)
    (p : Finset ι) (a : ι → ℂ) (A : ι → ℝ) (α : ι → P → ℂˣ)
    (ha : ∀ i ∈ p, ∀ w ∉ E, ‖(α i w : ℂ)‖ = 1)
    (central : ι → ℂ) (real : ∀ i ∈ p, conj (central i) = central i)
    (C : ℂ) (R : I → ℂ) (B : ℝ) :
    let K := ∏ j, 2 * (h j:ℝ)
    let n := fun j => 2*h j-1
    let sat := fun i (q : Places S₀ K) => 2 * (α i (goodPlace q) : ℂ).re
    mixedBProduct E mixedTraceChar L false + archPhase n * mixedBProduct E mixedTraceChar L true =
      (B : ℂ) →
    (∀ m ∈ awayIdeals S₀ K, spectralSum E n p a (fun i => (A i:ℂ))
        (fun i => (Primes.basis (heckeExponents m) (sat i):ℂ) * central i ^ 2) =
      ttPacketMain E L κ h C K m + R m) →
    ∀ X : ℝ, X ≤ K → X^2 ≤ K →
      sharpTTHyp S₀ X K (excludedResidue (removedPrimeIdeals E) κ) B C.re p
        (fun i => spectralMass E n (a i) * A i) (fun i => (central i).re)
        (fun i => harmonicTraceCoeff E (α i)) (fun m => (R m).re) := by
  intro K n sat hb trace X hx hx2 r hr
  let m := idealIndex r
  have hmem : m ∈ awayIdeals S₀ K := by
    apply (awayIdeals_mem _).mpr
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ q.property.1),
      hr.trans hx2,?_⟩
    exact fun q hq => index_good r q hq (adjoint_base_primes E q hq).1 (adjoint_base_primes E q hq).2
  have eq : spectralSum E n p a (fun i => (A i:ℂ))
        (fun i => wwEulerCoeff E (fun w => (α i w:ℂ)) m * central i ^ 2) =
      ttPacketMain E L κ h C K m + R m := by
    rw [← trace m hmem]
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only
    rw [adjoint_packet_coeff E (sat i) (α i) (ha i hi) (fun _ => rfl) hmem]
  have re := congrArg Complex.re eq
  unfold ttPacketMain at re
  dsimp only at re
  rw [tt_sharp_real E n p a A α ha central real m,Complex.add_re,
    tt_sharp_divisor_extension hx r hmem,hb,
    show (Real.log (∏ j, 2 * (h j:ℝ)) : ℂ) - (Real.log (Ideal.absNorm m) : ℂ) / 2 =
      ((Real.log K - Real.log (Ideal.absNorm m) / 2 : ℝ) : ℂ) by
        rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat],
    tt_scaled_main_real] at re
  exact re

theorem tt_row_weight {h : ℕ} (hh : 2 ≤ h) : 3 ≤ 2*h-1 ∧ Even (2*h-1+1) :=
  ⟨by omega,h,by omega⟩

/- The constants are independent of the weight, packet and cutoff.
The bounded real constant depends on the weight alone for fixed data.
The period and decay assumptions are imposed solely on the lines of
the zero exponent model. The evaluation and basis are common. -/
include mass hm hρ v compact hu cover in
theorem tt_packet_sharp_row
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
    ∃ (J : ℝ) (G : {ε : ℝ // 0 < ε} → ℝ), (∀ ε, 0 ≤ G ε) ∧
    ∀ h : V → ℕ, ∀ hh : ∀ j, 2 ≤ h j,
    let K := ∏ j, 2 * (h j:ℝ)
    let n := fun j => 2*h j-1
    let B := (∏ w ∈ E, mass₀ w) + (∏ j, (-1:ℝ)^((n j+1)/2)) * (∏ w ∈ E, sign₀ w)
    let R := ttRegularRemainder E S₀ ρ f₀ ν (absDiscWW F) (zetaWW E) h
    ∃ C : ℝ, |C| ≤ J ∧
    (∀ ε, quarterBlocks S₀ K (G ε) ε.val (fun m => (R m).re)) ∧
    let even : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh j)).2
    let kl := fun j => tt_real_projector_integrable (η j)
      (tt_row_weight (hh j)).1 (even j)
    ∀ {ι β H : Type} [Fintype β] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {p : Finset ι}
      (α : ι → P → ℂˣ) (a : ι → ℂ) (Lfin : ι → ℂ → ℂ),
    (∀ i ∈ p, ∀ w ∉ E, ‖(α i w:ℂ)‖ = 1) →
    (∀ i ∈ p, Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) →
    let sat := fun i (q : Places S₀ K) => 2 * (α i (goodPlace q) : ℂ).re
    ∀ {A : TraceLevels E mixedTraceChar L component p}
      (vol : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
      {emb : H →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η)}
      (M : ∀ r : Places S₀ K → ℕ, PacketModel E mixedTraceChar L component p r sat η n
        (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
      (Q : PacketSpace (M 0) A emb)
      (_same : ∀ r i b, (M r).vector i b = (M 0).vector i b)
      (_basis : OrthonormalBasis β ℂ H) (op : (Places S₀ K → ℕ) → H →ₗ[ℂ] H)
      (_right : ∀ r, TraceConvolution (finitePGLHaar F) η
        (finitePGLTest r E f₀) n even ((M r).operator even kl))
      (action : ∀ r y, (M r).operator even kl (emb y) = emb (op r y))
      (_kill : ∀ r w, (∀ y, ⟪emb y,w⟫_ℂ = 0) → (M r).operator even kl w = 0)
      (evalAt : TraceQuotient F → H →ₗ[ℂ] ℂ)
      (_rep : ∀ y, ∀ᵐ z ∂traceVolume (finitePGLHaar F) η, emb y z = evalAt z y)
      (_evalCont : ∀ y, Continuous (fun z => evalAt z y)),
    let bad := fun w => (mixed_prime_mem E w).symm
    let line := (Q.toTraceTensor even kl (op 0) vol bad (action 0)).line
    let φ := fun i z => evalAt z (line i)
    let c := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    let dm := (μ.restrict u).map (fun y : U => (y : Y))
    let central := fun i => Lfin i (1/2)
    let lam := fun i => harmonicTraceCoeff E (α i)
    (∀ i ∈ p, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y,
      let t := mellinClassNorm (F:=F) y
      ‖φ i (mellinPoint (F:=F) y)‖ * max t t⁻¹ ≤ D) →
    (∀ i ∈ p, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) = a i * (spectralGamma h : ℂ) * central i) →
    (∀ X : ℝ, X ≤ K → X^2 ≤ K →
      sharpTTHyp S₀ X K k B C p (fun i => spectralMass E n (a i) * c i)
        (fun i => (central i).re) lam (fun m => (R m).re)) ∧
    ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ b : ι → Finset P → ℝ,
      (∀ i ∈ p, c i ≠ 0 → b i E = ‖a i‖^2) →
      let w := fun i => adjointMass (b i) (Real.sqrt (absDiscWW F) * ∏ j, projMass (n j)) E * c i
      let X := K^θ
      sharpTTHyp S₀ X K k B C p w (fun i => (central i).re) lam (fun m => (R m).re) ∧
      sharpSecond S₀ X p w (fun i => (central i).re) lam =
        2*k*(B*sharpQuadratic S₀ X (Real.log K) + C*idealHarmonic S₀ X) +
          squareTraceError S₀ X (sharpIdealX S₀ X) (fun m => (R m).re) := by
  intro k mass₀ sign₀
  obtain ⟨hd,_,hk,T,hT,count,deleted⟩ := ideal_count_normalized one coeff
  obtain ⟨J,_,_,packet⟩ := tt_packet_formula E L η ν ρ μ mass hm hρ v compact u hu cover hk hd hT count
  choose G hG blocks using
    fun ε : {ε : ℝ // 0 < ε} => tt_quarter_regular E ρ f₀ ν mass hρ (tt_original_smooth E L) ε.property
  refine ⟨(deleted E).1,(deleted E).2.1,J,G,hG,?_⟩
  intro h hh K n B R
  obtain ⟨C,hC,trace⟩ := packet h hh
  refine ⟨C.re,(Complex.abs_re_le_norm C).trans hC,fun ε =>
    tt_quarter_re R (blocks ε h hh).1,?_⟩
  intro even kl ι β H _ _ _ component p α a Lfin ha ray sat A vol emb M Q same basis op right
    action kill evalAt rep evalCont bad line φ c dm central lam decay period
  have real (i) (hi : i ∈ p) : conj (central i) = central i := by
    have t := mixed_ray_real E (α i) (ha i hi) (Lfin i) (ray i hi).1 (ray i hi).2 (1/2)
    simpa only [central,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using t
  have hb : mixedBProduct E mixedTraceChar L false +
      archPhase n * mixedBProduct E mixedTraceChar L true = (B : ℂ) :=
    (mixed_bplus_real E mixedTraceChar L n even (fun w _ => mixed_trace_exact w) D).1
  have row : ∀ X : ℝ, X ≤ K → X^2 ≤ K →
      sharpTTHyp S₀ X K k B C.re p (fun i => spectralMass E n (a i) * c i)
        (fun i => (central i).re) lam (fun m => (R m).re) := by
    refine tt_packet_to_sharp E L (κ:=κ) h p a c α ha central real C R B hb ?_
    intro m hm'
    obtain ⟨hm₀,hx,hcop⟩ := (awayIdeals_mem _).mp hm'
    let m₀ : I⁰ := ⟨m,mem_nonZeroDivisors_of_ne_zero hm₀⟩
    have cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m₀.val :=
      fun w hw => hcop _ ((mixed_prime_mem E w).mpr hw)
    let r := heckeExponents (S:=S₀) (K:=K) m
    let Qr : PacketSpace (M r) A emb :=
      ⟨Q.tensor,fun i hi t => (Q.realize i hi t).trans (same r _ _).symm,Q.total⟩
    have e : (Qr.toTraceTensor even kl (op r) vol bad (action r)).line = line := by
      unfold line FixedTensor.line FixedTensor.shell PacketSpace.toTraceTensor
      rfl
    have th := (trace K m₀ hx cop).2 even kl (ι:=ι) (β:=β) (H:=H)
      (component:=component) (l:=p) (xParam:=sat) (A:=A) vol (emb:=emb) (M:=M r) Qr basis
      (op r) (right r) (action r) (kill r) evalAt rep evalCont a central real
    dsimp only at th
    rw [e] at th
    exact th decay period
  refine ⟨row,?_⟩
  intro θ hθ hu' b hb' w X
  have tr := tt_sharp_packet E n h hh p a c (fun i => (central i).re) lam k B C.re (fun m => (R m).re) row θ hθ hu' b hb'
  exact ⟨tr,sharp_second_identity (X:=X) (adjoint_base_primes E) p w (fun i => (central i).re) lam K k B C.re (fun m => (R m).re)
    (fun i hi => harmonic_trace_index E (α i) (ha i hi)) tr⟩

end QuadraticTwists.Hilbert.Hecke
