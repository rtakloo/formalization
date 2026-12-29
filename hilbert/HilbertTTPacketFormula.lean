import HilbertTTPacketTriangle
import HilbertTTTrianglePoisson
import HilbertTTZeta
import HilbertTTTraceSeparate
import HilbertTTRadialDilation

/-! §§24, 26, v1 lines 5455–5472, 5843–5865 and 5970–5988.
The TT row of Takloo-Bighash's trace proposition for a realized packet.
Compare the two limits on one fundamental domain and one first-torus
cutoff. All exceptional products are differentiated without division
by their values. The bounded constant is chosen before the ideal. -/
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
set_option maxHeartbeats 2400000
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
    {κ δ D : ℝ} (hk : 0 < κ) (hd : 0 < δ) (hc : 0 ≤ D)
    (count : ∀ y : ℝ, 1 ≤ y → |ttIdealCount F y - κ*y| ≤ D*y^(1-δ))

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "f₀" => originalTests E mixedTraceChar L

def ttPacketMain (κ : ℝ) (h : V → ℕ) (C : ℂ) (X : ℝ) (m : Ideal (𝓞 F)) : ℂ :=
  let n := fun j => 2*h j-1
  let t := (tau (heckeExponents (S := mixedPrimeSet E) (K := X) m) : ℂ)
  let K := ∏ j, 2 * (h j : ℝ)
  let B := mixedBProduct E mixedTraceChar L false + archPhase n * mixedBProduct E mixedTraceChar L true
  2 * (excludedResidue (removedPrimeIdeals E) κ : ℂ) * (t / Real.sqrt (Ideal.absNorm m)) *
    (B * ((Real.log K : ℂ) - (Real.log (Ideal.absNorm m) : ℂ) / 2) + C)

include mass hm hρ compact hu cover hk hd hc count in
theorem tt_unfolded_uniform :
    ∃ M : ℝ, ∀ h : V → ℕ, (∀ j, 2 ≤ h j) →
      ∃ C : ℂ, ‖C‖ ≤ M ∧ ∀ X : ℝ, ∀ m ∈ awayIdeals (mixedPrimeSet E) X,
      let n := fun j => 2*h j-1
      let r := heckeExponents (S:=mixedPrimeSet E) (K:=X) m
      let b := fun x => ttTriangularSum n r E f₀ μ x false + ttTriangularSum n r E f₀ μ x true
      let γ := fun T => (μ.restrict u).restrict (ttFirstBand (F:=F) T)
      Tendsto (fun T => (∫ x, b x ∂γ T) / ((spectralDen E n * spectralGamma h ^ 2 : ℝ) : ℂ))
        atTop (𝓝 (ttPacketMain E L κ h C X m)) := by
  let W := ttExceptionalQuotient E mixedTraceChar L ν false
  let Z := ttZetaRegular F κ
  have he := tt_exceptional_quotient E mixedTraceChar L ν (fun w _ => mass w) false
  obtain ⟨M,bound⟩ := tt_radial_uniform E W Z mixedTraceChar L (mixed_different_support E cover)
    (fun i j w => (he i j w).1.differentiableAt) (fun i j w => (he i j w).2)
    κ hk (tt_zeta_zero F κ) (tt_zeta_deriv hd hc count).differentiableAt
  refine ⟨M,?_⟩
  intro h hh
  let n := fun j => 2*h j-1
  have hn (j : V) : 3 ≤ n j := by have := hh j; unfold n; omega
  have hn' (j : V) : n j+1=h j+h j := by have := hh j; unfold n; omega
  obtain ⟨C,hC,lim⟩ := bound n h hn hn'
  refine ⟨C,hC,?_⟩
  intro X m ha n' r b γ
  obtain ⟨ξ,hξ,hσ,cal⟩ := tt_trace_finite_exists F
  have sep := fun x => (tt_trace_separate (F:=F) x).mp
  have scale := fun z => tt_radial_dilation z ξ
  obtain ⟨ha₀,hx,_⟩ := (awayIdeals_mem _).mp ha
  have ht (i j : Bool) := (tt_band_direct_data μ hu compact E L ν mass cover ξ cal sep scale
    ha₀ h hh i).2 j
  have hf := tt_orbit_radial_factorization μ hu E L ν mass cover ρ hm hρ compact ha h hh Z
    (tt_zeta_ray hd hc count)
  have hb : 0 < 2/(Fintype.card V:ℝ) := by positivity
  have hl := (lim X m ha (ttBandAverage μ E L ν u m h) (ttBandResidue μ E L ν u m h)
    _ _ zero_lt_one hb ht hf).2
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have eq (i : Bool) := (tt_tri_band_direct E L ν mass ρ hρ μ hm h hh ha₀ hx i u hu).1
  have eb : b = fun x => ttBandDirect E L ν m h false x + ttBandDirect E L ν m h true x := by
    rw [← eq false,← eq true]
  rw [eb]
  exact (tt_direct_window_both μ hu compact E L ν mass cover ρ hm hρ ξ cal sep scale ha h hh hT).2.symm


/- The regular-orbit constants are selected for every ε before choosing
the weight, and the Laurent constant before X, m and the packet. -/
include mass hm hρ v compact hu cover hk hd hc count in
theorem tt_packet_formula :
    ∃ (M₀ : ℝ) (A₀ : {ε : ℝ // 0 < ε} → ℝ), (∀ ε, 0 ≤ A₀ ε) ∧
    ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → ∃ C₀ : ℂ, ‖C₀‖ ≤ M₀ ∧
    ∀ (X : ℝ) (m : (Ideal (𝓞 F))⁰), (Ideal.absNorm m.val:ℝ) ≤ X →
    (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m.val) →
    let n₀ := fun j => 2*h j-1
    let r₀ := heckeExponents (S:=mixedPrimeSet E) (K:=X) m.val
    let R := ttRegularRemainder E (mixedPrimeSet E) ρ f₀ ν (absDiscWW F) (zetaWW E) h m.val
    let K₀ := ∏ j, 2 * (h j : ℝ)
    (∀ ε, ‖R‖ ≤ A₀ ε * K₀^(-(1:ℝ)/2) * (Ideal.absNorm m.val:ℝ)^((1:ℝ)/2 + ε.val)) ∧
    ∀ (even : ∀ j, Even (n₀ j+1)) (kl : ∀ j, Integrable (realTestPGL (n₀ j) (even j)) (η j))
    {ι β H : Type} [Fintype β]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {xParam : ι → Places (mixedPrimeSet E) X → ℝ}
    {A : TraceLevels E mixedTraceChar L component l}
    (vol : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
    {emb : H →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η)}
    {M : PacketModel E mixedTraceChar L component l r₀ xParam η n₀
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (Q : PacketSpace M A emb)
    (_basis : OrthonormalBasis β ℂ H) (op : H →ₗ[ℂ] H)
    (_right : TraceConvolution (finitePGLHaar F) η
      (finitePGLTest r₀ E (originalTests E mixedTraceChar L)) n₀ even (M.operator even kl))
    (action : ∀ y, M.operator even kl (emb y) = emb (op y))
    (_kill : ∀ w, (∀ y, ⟪emb y,w⟫_ℂ = 0) → M.operator even kl w = 0)
    (evalAt : TraceQuotient F → H →ₗ[ℂ] ℂ)
    (_rep : ∀ y, ∀ᵐ z ∂traceVolume (finitePGLHaar F) η, emb y z = evalAt z y)
    (_evalCont : ∀ y, Continuous (fun z => evalAt z y))
    (a C : ι → ℂ) (_hC : ∀ i ∈ l, conj (C i) = C i),
    let bad := fun w => (mixed_prime_mem E w).symm
    let line := (Q.toTraceTensor even kl op vol bad action).line
    let φ := fun i z => evalAt z (line i)
    let c := fun i => ((∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1 : ℝ) : ℂ)
    let lam := fun i => (Primes.basis r₀ (xParam i) : ℂ)
    let dm := (μ.restrict u).map (fun y : U => (y : Y))
    (∀ i ∈ l, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y,
      let t := mellinClassNorm (F:=F) y
      ‖φ i (mellinPoint (F:=F) y)‖ * max t t⁻¹ ≤ D) →
    (∀ i ∈ l, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) = a i * (spectralGamma h : ℂ) * C i) →

    spectralSum E n₀ l a c (fun i => lam i * C i ^ 2) =
      ttPacketMain E L κ h C₀ X m.val + R := by
  obtain ⟨M₀,hM⟩ := tt_unfolded_uniform E L ν ρ μ mass hm hρ compact u hu cover hk hd hc count
  choose A₀ hA hreg using
    (fun ε : {ε : ℝ // 0 < ε} => tt_absolute_regular E f₀ ε.property)
  refine ⟨M₀,A₀,hA,?_⟩
  intro h hh
  obtain ⟨C₀,hC₀,lim⟩ := hM h hh
  refine ⟨C₀,hC₀,?_⟩
  intro X m hx cop n₀ r₀ R K₀
  refine ⟨fun ε => (hreg ε ρ hρ ν mass h hh m cop).2.2.2.2.2,?_⟩
  intro even kl ι β H _ _ _ component l xParam A vol emb M Q basis op right action kill
    evalAt rep evalCont a C hC bad line φ c lam dm decay hT
  have ha : m.val ∈ awayIdeals (mixedPrimeSet E) X := by
    refine (awayIdeals_mem _).mpr ⟨nonZeroDivisors.coe_ne_zero m,hx,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact cop w hw
  have hs := (tt_space_triangle E L η ν ρ μ mass hm hρ v compact u hu X m hx cop h hh even kl
    vol Q basis op right action kill evalAt rep evalCont a C hC decay hT).2
  exact sub_eq_iff_eq_add.mp (tendsto_nhds_unique hs (lim X m.val ha))

end QuadraticTwists.Hilbert.Hecke
