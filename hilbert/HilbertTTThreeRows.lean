import HilbertIdealConeTiles
import HilbertTTCommonPacket
import HilbertWWCalibratedEstimate

/-! §§24–25, v1 lines 5455–5472 and 5576–5662.
WW and WT together with TT through K and the sharp TT row.
Compare the constants at the unit ideal. Use the
calibrated additive domain of that packet, with its specified Satake
parameters and Fourier coefficients. The real comparison follows
HilbertWWCalibratedEstimate but retains arbitrary positive epsilon. -/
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
set_option maxHeartbeats 4500000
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

def ttWWCost (ε : ℝ) : ℝ :=
  let t := traceTests E mixedTraceChar L
  let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
  let C := ∏ w ∈ E, max 1 (d w)
  let e := min ε (1/2) / 2
  wwCost (Fintype.card V) (C * divisorCost F e) (Ideal.absNorm (coverIdeal E t.fixed)) e

def ttWWRange {ι : Type} (K B : ℝ) (p : Finset ι) (w : ι → ℝ) (lam : ι → I → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ m ∈ awayIdeals S₀ K,
    |(∑ i ∈ p, w i * lam i m) - B * (if m = ⊤ then 1 else 0)| ≤
      ttWWCost E L ε * K^(-3+ε) * (Ideal.absNorm m:ℝ)^(3/2+ε)

omit [IsTotallyReal F] [Countable F] in
theorem tt_ww_sieve {ι : Type} {K B : ℝ} {p : Finset ι} {w : ι → ℝ} {lam : ι → I → ℝ}
    (bound : ttWWRange E L K B p w lam) :
    WW S₀ K B (ttWWCost E L (1/4)) p w lam := by
  intro m hm hx cop
  have hn : m ≠ 0 := by
    intro e
    norm_num [e] at hm
  exact bound (1/4) (by norm_num) m ((awayIdeals_mem _).mpr ⟨hn,hx,cop⟩)

include v cover axis ha in
theorem tt_ww_packet {ι : Type} :
    ∀ h : V → ℕ, ∀ hh : ∀ j, 2 ≤ h j,
    let K := ∏ j, 2 * (h j:ℝ)
    let n := fun j => 2*h j-1
    let even : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh j)).2
    ∀ {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {p : Finset ι}
      (α : ι → P → ℂˣ),
    let sat := fun i (q : Places S₀ K) => 2 * (α i (goodPlace q) : ℂ).re
    ∀ {A : TraceLevels E mixedTraceChar L component p}
      (_vol : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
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
    (∀ i ∈ p, ∀ w ∉ E, ‖(α i w : ℂ)‖ = 1) →
    ttWWRange E L K (∏ w ∈ E, familyIntegral E mixedTraceChar L w) p
      (fun i => spectralMass E n (a i) * c i) (fun i => harmonicTraceCoeff E (α i)) := by
  intro h hh K n even component p α sat A vol M powers regular support cusp law low exhaust
    dim reps bad vec ev φ a c unit ε he m hm'
  have hn (j) : 3 ≤ n j := (tt_row_weight (hh j)).1
  let kl := fun j => tt_real_projector_integrable (η j) (hn j) (even j)
  have weight : ∏ j, ((n j:ℝ)+1) = K := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have e : n j + 1 = 2*h j := by have := hh j; unfold n; omega
    exact_mod_cast e
  have hv : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
  have hbad := mixed_different_support E cover
  obtain ⟨hm₀,hx,hcop⟩ := (awayIdeals_mem _).mp hm'
  have hl : 1 ≤ (Ideal.absNorm m:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hm₀)
  have H := (ww_real_estimate («P»:=M) (levels:=A) v n hn even weight he E bad
    ξ s axis hv p L component α unit (fun _ _ _ => rfl) kl vol powers regular support
    law low exhaust dim reps hbad (ha.trans (mixed_different_mass E hbad).symm)
    m hl hx (fun w hw => hcop _ ((bad w).mp hw))).2
  have hd : Fintype.card V = Module.finrank ℚ F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,IsTotallyReal.finrank F]
  have H' := (Complex.abs_re_le_norm _).trans H
  simp only [Complex.sub_re,Complex.ofReal_re,spectralSum,Complex.re_sum,
    ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at H'
  unfold ttWWCost a ttLineCoefficient spectralExp
  rw [← hd]
  exact H'

/- The sharp mollifier row does not see prime indices above √K.
Compare its constant at the unit ideal, then use the untruncated
Hecke indexing set through K for the full trace statement. -/
omit [IsTotallyReal F] [Countable F] in
theorem tt_sharp_constant_unique {ι : Type} {K k B C C' : ℝ} {p : Finset ι}
    {w t : ι → ℝ} {lam : ι → I → ℝ} {R : I → ℝ}
    (hk : 0 < k)
    (h : sharpTTHyp S₀ 1 K k B C p w t lam R)
    (h' : sharpTTHyp S₀ 1 K k B C' p w t lam R) : C = C' := by
  let r : Places S₀ 1 → ℕ := 0
  have hr : (Ideal.absNorm (idealIndex r):ℝ) ≤ (1:ℝ)^2 := by
    simp [idealIndex,r]
  have eq := (h r hr).symm.trans (h' r hr)
  simp [idealIndex,r,tau] at eq
  exact eq.resolve_right hk.ne'

def ttFullRange {ι : Type} (K k B C : ℝ) (p : Finset ι) (w t : ι → ℝ)
    (lam : ι → I → ℝ) (R : I → ℝ) :=
  ∀ m ∈ awayIdeals S₀ K,
    ∑ i ∈ p, w i * t i ^ 2 * lam i m =
      2*k*tau (heckeExponents (S:=S₀) (K:=K) m) / √(Ideal.absNorm m:ℝ) *
        (B*(Real.log K - Real.log (Ideal.absNorm m:ℝ)/2) + C) + R m

omit [IsTotallyReal F] [Countable F] in
theorem tt_real_full_packet {ι : Type} (h : V → ℕ)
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
    ttFullRange E K (excludedResidue (removedPrimeIdeals E) κ) B C.re p
      (fun i => spectralMass E n (a i) * A i) (fun i => (central i).re)
      (fun i => harmonicTraceCoeff E (α i)) (fun m => (R m).re) := by
  intro K n sat hb trace m hmem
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
    hb,
    show (Real.log (∏ j, 2 * (h j:ℝ)) : ℂ) - (Real.log (Ideal.absNorm m) : ℂ) / 2 =
      ((Real.log K - Real.log (Ideal.absNorm m) / 2 : ℝ) : ℂ) by
        rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat],
    tt_scaled_main_real] at re
  exact re


include mass hm hρ v hu cover axis ha in
theorem tt_three_rows {ι : Type}
    (D : ∀ w hw, MixedFamily w (L w hw)) :
    let κ := idealClassResidue F
    let k := excludedResidue (removedPrimeIdeals E) κ
    let mass₀ := fun w => if hw : w ∈ E then ∫ x, (L w hw).B.A x ∂(L w hw).pl else 1
    let sign₀ := fun w => if hw : w ∈ E then
      ∫ x, (L w hw).B.A x * labelSign ((D w hw).label x).2 ∂(L w hw).pl else 1
    0 < k ∧ k = κ / zetaWW E ∧
    ∃ (T : {ε : ℝ // 0 < ε} → ℝ) (J : ℝ) (G H : {ε : ℝ // 0 < ε} → ℝ),
    (∀ ε, 0 ≤ T ε) ∧ (∀ ε, 0 ≤ G ε) ∧ (∀ ε, 0 ≤ H ε) ∧
    ∀ h : V → ℕ, ∀ hh : ∀ j, 2 ≤ h j,
    let K := ∏ j, 2 * (h j:ℝ)
    let n := fun j => 2*h j-1
    let B := (∏ w ∈ E, mass₀ w) + (∏ j, (-1:ℝ)^((n j+1)/2)) * (∏ w ∈ E, sign₀ w)
    let R := ttRegularRemainder E S₀ ρ f₀ ν (absDiscWW F) (zetaWW E) h
    ∃ C : ℝ, |C| ≤ J ∧
    (∀ ε, ∀ m ∈ awayIdeals S₀ K,
      ‖R m‖ ≤ H ε * K^(-(1:ℝ)/2) * (Ideal.absNorm m:ℝ)^((1:ℝ)/2 + ε.val)) ∧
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
    (∀ i ∈ p, ∀ X : ℝ, ∀ r : Places S₀ X → ℕ,
      lam i (idealIndex r) = Primes.basis r (fun q => lam i q.val)) ∧
    ttWWRange E L K (∏ w ∈ E, mass₀ w) p (fun i => spectralMass E n (a i) * c i) lam ∧
    WW S₀ K (∏ w ∈ E, mass₀ w) (ttWWCost E L (1/4)) p (fun i => spectralMass E n (a i) * c i) lam ∧
    (∀ ε : {x : ℝ // 0 < x}, generalWtHyp S₀ K ε.val (T ε) B p (fun i => spectralMass E n (a i) * c i) (fun _ => 1)
      (fun i => (central i).re) lam) ∧
    firstWtHyp S₀ K (T ⟨1/10,by norm_num⟩) B p (fun i => spectralMass E n (a i) * c i) (fun _ => 1)
      (fun i => (central i).re) lam ∧
    ttFullRange E K k B C p (fun i => spectralMass E n (a i) * c i)
      (fun i => (central i).re) lam (fun m => (R m).re) ∧
    (∀ X : ℝ, X ≤ K → X^2 ≤ K →
      sharpTTHyp S₀ X K k B C p (fun i => spectralMass E n (a i) * c i)
        (fun i => (central i).re) lam (fun m => (R m).re)) ∧
    ∀ θ : ℝ, 0 < θ → θ < 1/3 → ∀ b : ι → Finset P → ℝ,
      (∀ i ∈ p, c i ≠ 0 → b i E = ‖a i‖^2) →
      let w := fun i => adjointMass (b i) (Real.sqrt (absDiscWW F) * ∏ j, projMass (n j)) E * c i
      let X := K^θ
      ttWWRange E L K (∏ w ∈ E, mass₀ w) p w lam ∧
      WW S₀ K (∏ w ∈ E, mass₀ w) (ttWWCost E L (1/4)) p w lam ∧
      (∀ ε : {x : ℝ // 0 < x}, generalWtHyp S₀ K ε.val (T ε) B p w (fun _ => 1) (fun i => (central i).re) lam) ∧
      firstWtHyp S₀ K (T ⟨1/10,by norm_num⟩) B p w (fun _ => 1) (fun i => (central i).re) lam ∧
      ttFullRange E K k B C p w (fun i => (central i).re) lam (fun m => (R m).re) ∧
      sharpTTHyp S₀ X K k B C p w (fun i => (central i).re) lam (fun m => (R m).re) ∧
      sharpSecond S₀ X p w (fun i => (central i).re) lam =
        2*k*(B*sharpQuadratic S₀ X (Real.log K) + C*idealHarmonic S₀ X) +
          squareTraceError S₀ X (sharpIdealX S₀ X) (fun m => (R m).re) := by
  intro κ k mass₀ sign₀
  obtain ⟨one,coef⟩ := ideal_cone_unconditional F
  obtain ⟨hk,hke,T,J,G,hT,hG,rows⟩ :=
    tt_common_packet (ι:=ι) E L η ν ρ μ mass hm hρ v u hu cover ξ s axis ha D one (fun _ => coef)
  obtain ⟨hd,_,hk₀,D₀,hD₀,count,_⟩ := ideal_count_normalized (F:=F) one (fun _ => coef)
  obtain ⟨_,H,hH,full⟩ := tt_whittaker_packet E ν ρ μ mass hm hρ L u hu ξ s v
    (tt_norm_one_compact (F:=F)) cover η hk₀ hd hD₀ count
  refine ⟨hk,hke,T,J,G,H,hT,hG,hH,?_⟩
  intro h hh K n B R
  obtain ⟨C,hC,blocks,row⟩ := rows h hh
  obtain ⟨C₀,_,trace⟩ := full h hh
  refine ⟨C,hC,?_,blocks,?_⟩
  · intro ε m hm'
    have hc₀ := (awayIdeals_mem _).mp hm'
    have hm₀ := hc₀.1
    have hx := hc₀.2.1
    have hcop := hc₀.2.2
    let m₀ : I⁰ := ⟨m,mem_nonZeroDivisors_of_ne_zero hm₀⟩
    exact (trace K m₀ hx (fun w hw => hcop _ ((mixed_prime_mem E w).mpr hw))).1 ε
  intro even component p α Lfin sat A vol M powers regular support cusp law low exhaust
    dim reps bad vec ev φ a c central lam data
  have unit (i) (hi : i ∈ p) := (data i hi).2.2.1
  have ww := tt_ww_packet E L η v cover ξ s axis ha h hh (component:=component) (p:=p)
    α (A:=A) vol (M:=M) powers regular support law low exhaust dim reps unit
  have rest := row (component:=component) (p:=p) α Lfin (A:=A) vol (M:=M) powers regular
    support law low exhaust dim reps data
  let Z := KLFixed η cusp (wwLevelIdeal E A.R)
  letI := dim
  have hn (j) : 3 ≤ n j := (tt_row_weight (hh j)).1
  let kl := fun j => tt_real_projector_integrable (η j) (hn j) (even j)
  have tr : ∀ m ∈ awayIdeals S₀ K, spectralSum E n p a (fun i => (c i:ℂ))
        (fun i => (Primes.basis (heckeExponents m) (sat i):ℂ) * central i ^ 2) =
      ttPacketMain E L κ h C₀ K m + R m := by
    intro m hm'
    have hc₀ := (awayIdeals_mem _).mp hm'
    have hm₀ := hc₀.1
    have hx := hc₀.2.1
    have hcop := hc₀.2.2
    let m₀ : I⁰ := ⟨m,mem_nonZeroDivisors_of_ne_zero hm₀⟩
    have cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m₀.val :=
      fun w hw => hcop _ ((bad w).mp hw)
    let r := heckeExponents (S:=S₀) (K:=K) m
    let N := M.atPowers powers r
    let Q := N.canonicalPacket A regular (fun w => (bad w).mp) low exhaust
    let e := Z.subtypeₗᵢ
    let op := N.restrictedOperator even kl regular A.wwLevel support hn law e (subtype_full Z)
    have action := N.restricted_action even kl regular A.wwLevel support hn law e (subtype_full Z)
    have kill := N.restricted_kill even kl regular A.wwLevel support hn law e (subtype_full Z)
    have right := N.trace_convolution even kl regular
    exact (trace K m₀ hx cop).2 (component:=component) (l:=p) (α₀:=α) (levels:=A) vol
      (M:=N) Q (stdOrthonormalBasis ℂ ↥Z) op right action kill ev (evaluation_ae Z reps)
      (evaluation_cont Z reps) Lfin data
  have real (i) (hi : i ∈ p) : conj (central i) = central i := by
    have t := mixed_ray_real E (α i) (unit i hi) (Lfin i) (data i hi).1 (data i hi).2.1 (1/2)
    simpa only [central,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using t
  have hb₀ : mixedBProduct E mixedTraceChar L false +
      archPhase n * mixedBProduct E mixedTraceChar L true = (B : ℂ) :=
    (mixed_bplus_real E mixedTraceChar L n even (fun w _ => mixed_trace_exact w) D).1
  have hK : 1 ≤ K := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod (s:=Finset.univ)
      (f:=fun _ : V => (1:ℝ)) (g:=fun j => 2*(h j:ℝ))
      (fun _ _ => zero_le_one) (fun j _ => by
        have hj : 2 ≤ (h j:ℝ) := by exact_mod_cast hh j
        change (1:ℝ) ≤ 2*(h j:ℝ)
        linarith)
  have hK' : (1:ℝ)^2 ≤ K := by simpa using hK
  have eqC : C = C₀.re := tt_sharp_constant_unique E hk (rest.2.2.1 1 hK hK')
    (tt_packet_to_sharp E L (κ:=κ) h p a c α unit central real C₀ R B hb₀ tr 1 hK hK')
  have full₀ := tt_real_full_packet E L (κ:=κ) h p a c α unit central real C₀ R B hb₀ tr
  rw [← eqC] at full₀
  refine ⟨fun i hi _ => harmonic_trace_index E (α i) (unit i hi),ww,tt_ww_sieve E L ww,
    rest.1,rest.2.1,full₀,rest.2.2.1,?_⟩
  intro θ hθ ht b hb w X
  have hw (i) (hi : i ∈ p) : w i = spectralMass E n (a i) * c i := by
    unfold w
    by_cases hz : c i = 0
    · simp [hz]
    rw [adjoint_packet_mass E n (b i) (a i) (hb i hi hz)]
  have ww' : ttWWRange E L K (∏ w ∈ E, mass₀ w) p w lam := by
    intro ε he m hm'
    refine le_trans (le_of_eq ?_) (ww ε he m hm')
    congr 2
    exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]
  have other := rest.2.2.2 θ hθ ht b hb
  refine ⟨ww',tt_ww_sieve E L ww',other.1,other.2.1,?_,other.2.2⟩
  intro m hm'
  exact Eq.trans (Finset.sum_congr rfl fun i hi => by rw [hw i hi]) (full₀ m hm')

end QuadraticTwists.Hilbert.Hecke
