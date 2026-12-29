import HilbertHarmonicTotallyRealQuarter
import HilbertHarmonicUnsignedShell
import HilbertHarmonicUniformCounts
import HilbertHarmonicPowerDensity
import HilbertMixedAxisDomains
import HilbertMixedHaarExistence

/-! §29, lines 6978–6985. The same paired image data give the unsigned
count on the entire original family and the signed lower bound on the
central-value event. Neither the family nor the event varies with the cutoff. -/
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
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
variable (G : ι → ℂ → ℂ)
local notation "inc" => (fun T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i))

local notation "W₀" => (fun k => harmonicLevelSum η (n₀ k))

/-- The lift family, raw rows and one pair of image witnesses are shared
between both signs and every choice of divergent threshold. -/
theorem harmonic_paired_main {Λ Χ : Type}
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r c : P → ℕ) (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (ρ : ℕ → Finset ι) (tw : ι → ι)
    (data : ∀ w, harmonicRelativeInput w (L w) (D w) (t w) (r w))
    (hl : ∀ w ∉ E, c w = 0)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (hu : ∀ k i, adm k i → ∀ w ∉ E, ((D w).label (x w (tw i))).1 = ((D w).label (x w i)).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
      (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (compatible : ∀ v ∈ E, ∃ y, (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) y))
    (hK : Tendsto (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) atTop atTop)
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha₀ : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (sep : ∀ (_ : ℕ) i j, j ≠ i → ∀ y ∈ Q i, ∀ z ∈ Q j, ⟪y,z⟫_ℂ = 0)
    (base : ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw E η ξ L x H α₀ W₀ (fun _ => Q) D hh₀ adm (inc E) B k)
    (large : ∀ᶠ cut in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E cut) η ξ L x H α₀ W₀ (fun _ => Q) D hh₀ adm
        (inc (adjointCutoff E cut)) B k)
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (HD HX HU : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (series : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (lifts : ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C M HD HX HU family full
      (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j))
    (paired : ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (ρ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (L w).D (L w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s L H α₀ x W₀ (fun _ => Q) a B E j (inc E j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s L H α₀ x W₀ (fun _ => Q) a B (adjointCutoff E cut) j (inc (adjointCutoff E cut) j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s L H α₀ η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂) :
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let phase := fun k => (∏ j, (-1:ℝ)^(H k j)) * (∏ w ∈ E, labelSign (γ w))
    let positive := fun k => phase k = 1
    let c₁ := adjointFieldConstant
      (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
        (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : InfinitePlace F => Real.pi)
    let b := ∏ v ∈ E, (L v).pl.real {x | (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, ((↑(2*H n u:ℕ):ℝ)-1))
    0 < c₁ ∧ 0 < b ∧ Tendsto (fun n => scal n * (ρ n).card) atTop (𝓝 b) ∧
    (∀ᶠ n in atTop, (ρ n).Nonempty ∧
      b / 2 * (1 / 2 : ℝ) ^ Module.finrank ℚ F / c₁ * K n ≤ (ρ n).card ∧
        ((ρ n).card:ℝ) ≤ 2*b / c₁ * K n) ∧
    let Z := fun (_ : ℕ) i => G (tw i) (1/2)
    (∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
      harmonicEligibleDensity positive (1/4) ρ (harmonicFullEvent K (h₀ ∘ K) ρ Z)) ∧
    (∀ ε : ℝ, 0 < ε → harmonicLogDensity positive (1/4) ρ Z K ε) ∧
    (∀ q : ℝ, q < 1/4 → ∀ᶠ k in atTop, positive k →
      0 < (ρ k).card ∧ q * ((ρ k).card : ℝ) <
        (((ρ k).filter fun i => G (tw i) (1/2) ≠ 0).card : ℝ)) ∧
    ∀ h : ℕ → ℝ, Tendsto h atTop atTop → ∀ f : ℕ → ℕ, StrictMono f →
      (∀ᶠ n in atTop, positive (f n)) →
      Lower (fun n => scal (f n) * (harmonicFullEvent K h ρ Z (f n)).card) (b/4) := by
  intro K phase positive c₁ b scal
  have hp := fun k i hi w => congrArg (D w).label (classes k i hi w)
  let L₁ := fun cut => inc (adjointCutoff E cut)
  have models := adjoint_paired_model E η ξ s L x H α₀ W₀ (fun _ => Q) η₁ m μ
    sep (inc E) L₁ ρ tw paired
  obtain ⟨pos,hb,lim⟩ := harmonic_intrinsic_unsigned (Χ:=Χ) H hh₀ L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original compatible (fun w _ => harmonic_kirillov_mass w (Y₀ w) (D w))
    hK η v cover ξ s axis ha₀ α₀ W₀ (fun _ => Q) η₁ m μ hm₁ hμ
    (inc E) sep L₁ base large C M hc HD HX HU family full A ha series tz lifts models
  have bounds := (harmonic_uniform_bounds H hh₀ ρ b c₁ hb pos.le lim).2
  have size : ∀ᶠ n in atTop, (ρ n).Nonempty ∧
      b / 2 * (1 / 2 : ℝ) ^ Module.finrank ℚ F / c₁ * K n ≤ (ρ n).card ∧
        ((ρ n).card:ℝ) ≤ 2*b / c₁ * K n := by
    filter_upwards [bounds,hK.eventually (eventually_gt_atTop 0)] with n hn hk
    refine ⟨Finset.card_pos.mp ?_,hn⟩
    have lower : 0 < b / 2 * (1 / 2 : ℝ) ^ Module.finrank ℚ F / c₁ * K n :=
      mul_pos (div_pos (mul_pos (half_pos hb) (by positivity)) pos) hk
    exact_mod_cast lower.trans_le hn.1
  refine ⟨pos,hb,lim,size,?_⟩
  intro Z
  obtain ⟨_,hit,_⟩ := harmonic_indexed_carrier L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original
  have sel (k i) (hi : i ∈ ρ k) := hit k (tw i) (mem_image_of_mem tw hi)
  have rays := (harmonic_class_packet L D x E ρ tw adm (fun _ => G) analytic
    (fun k i hi => ⟨(sel k i hi).1,(sel k i hi).2.1⟩)).1
  obtain ⟨ν,ρ₀,μ₀,_,hν,hρ,hμ₀,_,mass,hr,hm,_⟩ := mixed_haar_exists F
  obtain ⟨u,_,domain⟩ := (mixed_axis_domains F).1
  letI := hν
  letI := hρ
  letI := hμ₀
  have event (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) (f : ℕ → ℕ) (hf : StrictMono f)
      (sign : ∀ᶠ n in atTop, positive (f n)) :
      Lower (fun n => scal (f n) * (harmonicFullEvent K h ρ Z (f n)).card) (b/4) ∧
      1/4 ≤ liminf (fun n => ((harmonicFullEvent K h ρ Z (f n)).card:ℝ) /
        (ρ (f n)).card) atTop := by
    obtain ⟨_,_,_,_,_,_,_,lower,ratio⟩ :=
      harmonic_positive_subsequence (Χ:=Χ) H hh₀ L D x E t r c γ e d adm ρ tw
        data hl ht hw hp hu original compatible (fun w _ => harmonic_kirillov_mass w (Y₀ w) (D w))
        h hK hh (fun _ i => G i (1/2)) Z (fun _ _ _ => rfl)
        η ν ρ₀ μ₀ mass hm hr v u (domain μ₀) cover ξ s axis ha₀ α₀ W₀ (fun _ => Q) η₁ m μ hm₁ hμ
        (inc E) sep L₁ base large rays C M hc HD HX HU family full A ha series tz lifts paired f hf sign
    exact ⟨lower,ratio⟩
  have bound (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) (g : ℕ → ℕ) (hg : StrictMono g)
      (ok : ∀ j, positive (g j)) :=
    (event h hh g hg (Eventually.of_forall ok)).2
  have power := harmonic_power_density positive (1/4) ρ Z K hK bound
  refine ⟨fun h₀ h₀t => harmonic_eligible_density positive _ ρ _
    (bound (h₀ ∘ K) (h₀t.comp hK)),power,?_,fun h hh f hf hs => (event h hh f hf hs).1⟩
  intro q hq
  have lower := (power 1 zero_lt_one).2.2 (1/4-q) (sub_pos.mpr hq)
  filter_upwards [size,lower] with k hk hl
  intro eligible
  have hn := Finset.card_pos.mpr hk.1
  have h := hl eligible
  rw [sub_sub_cancel] at h
  have hn' : 0 < ((ρ k).card:ℝ) := by exact_mod_cast hn
  exact ⟨hn,(lt_div_iff₀ hn').mp h⟩

end QuadraticTwists.Hilbert.Hecke
