import HilbertHarmonicOriginalCount
import HilbertHarmonicDiagonalCap
import HilbertHarmonicIndexedTwist
import HilbertAdjointIntrinsicAmbient

/-! Lines 5057–5069. The original sign prescription determines precisely the
image on which the growing caps and the adjoint endpoints are needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F ι : Type} [Field F] [NumberField F]
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_image_equivalence {V : Type} (E : Finset V) (c : V → ℕ)
    (η : V → Bool) (e : V → Option Bool) (d : V → Option ℕ)
    (adm : ℕ → ι → Prop) (A₀ T₀ : V → ι → LocalLabel) (ρ : ℕ → Finset ι) (tw : ι → ι)
    (hl : ∀ v ∉ E, c v = 0)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v : V, A₀ v (tw i) = T₀ v i)
    (hu : ∀ k i, adm k i → ∀ v ∉ E, (A₀ v (tw i)).1 = (A₀ v i).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c η e d adm A₀ T₀ k i) :
    (∀ k i, i ∈ ρ k ↔ tw i ∈ (ρ k).image tw) ∧
    ∀ k i, i ∈ (ρ k).image tw ↔ harmonicSelected E c η e d adm A₀ T₀ k i := by
  have matchRows (k : ℕ) (i : ι) : i ∈ ρ k ↔ tw i ∈ (ρ k).image tw :=
    ⟨fun hi => mem_image_of_mem tw hi,fun h => by
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      rw [← ht.injective eq]; exact hj⟩
  have selected (k : ℕ) (i : ι) : i ∈ (ρ k).image tw ↔ harmonicSelected E c η e d adm A₀ T₀ k i := by
    rw [← ht i, ← matchRows, original]
    exact harmonic_index_change E c η e d adm A₀ T₀ hl tw ht hw hp hu k (tw i)
  exact ⟨matchRows,selected⟩

theorem harmonic_indexed_carrier
    (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
  (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w : FinitePlace F, MixedFamily w (L w))
  (x : ∀ w : FinitePlace F, ι → (L w).D.Ω)
  (E : Finset (FinitePlace F)) (t : ∀ v : FinitePlace F, (L v).D.Ω → (L v).D.Ω)
  (r c : (FinitePlace F) → ℕ) (η : (FinitePlace F) → Bool) (e : (FinitePlace F) → Option Bool) (d : (FinitePlace F) → Option ℕ)
  (adm : ℕ → ι → Prop) (ρ : ℕ → Finset ι) (tw : ι → ι)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (hl : ∀ v ∉ E, c v = 0)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v : (FinitePlace F), (D v).label (x v (tw i)) = (D v).label (t v (x v i)))
    (hu : ∀ k i, adm k i → ∀ v ∉ E, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v (tw i)).1 = ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c η e d adm (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (t w (x w i))) k i) :
    adjointCarrierBound E c r adm (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) tw ρ ∧
    (∀ k, ∀ i ∈ (fun (n : ℕ) => Finset.image tw (ρ n)) k, adm k i ∧ (∀ w ∉ E, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) w i).1 = 0) ∧
      ∀ w, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) w i).1 ≤ max 2 (c w + 2*r w)) ∧
    (∀ k i, i ∈ ρ k ↔ tw i ∈ (fun (n : ℕ) => Finset.image tw (ρ n)) k) ∧
    ∀ active : ℕ → ι → Prop, (∀ k i, active k i → adm k i) →
      (∀ k, ∀ i ∈ (fun (n : ℕ) => Finset.image tw (ρ n)) k, active k i) →
      ∀ k i, i ∈ (fun (n : ℕ) => Finset.image tw (ρ n)) k ↔ active k i ∧ ∀ v, (harmonicJointRule E c η e d) v (twistPair (D v).label (t v) (x v i)) := by
  have hall := harmonic_image_equivalence (V:=FinitePlace F) (ι:=ι) E c η e d adm (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (t w (x w i))) ρ tw hl ht hw hp hu original
  have hit (k : ℕ) (i : ι) (hi : i ∈ (fun (n : ℕ) => Finset.image tw (ρ n)) k) : adm k i ∧ (∀ w ∉ E, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) w i).1 = 0) ∧
      ∀ w, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) w i).1 ≤ max 2 (c w + 2*r w) := by
    have hsel := (hall.2 k i).mp hi
    have q := hsel.2
    refine ⟨hsel.1,fun w hw' => ?_,fun w => ?_⟩
    · simpa only [harmonicJointRule,if_neg hw'] using q w
    have hseq := harmonic_relative_sequence (F:=F) w (L w) (D w) (t w) (r w) (c w)
      ((harmonicJointRule E c η e d) w) (data w) (harmonic_joint_fixed E c η e d hl w)
    exact hseq.choose_spec.choose_spec.2.1 (show (harmonicJointRule E c η e d) w (twistPair (D w).label (t w) (x w i)) from q w)
  refine ⟨?_,hit,hall.1,?_⟩
  · intro k i hi
    obtain ⟨a,o,b⟩ := hit k i hi
    exact ⟨⟨a,o⟩,fun w _ => b w⟩
  intro active sub keep k i
  exact ⟨fun h => ⟨keep k i h,((hall.2 k i).mp h).2⟩,
    fun h => (hall.2 k i).mpr ⟨sub k i h.1,h.2⟩⟩


variable (H : ℕ → InfinitePlace F → ℕ) (b₀ : ℕ → ι → Finset (FinitePlace F) → ℝ)

theorem harmonic_indexed_count [IsTotallyReal F] {Λ Χ : Type}
    (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
  (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w : FinitePlace F, MixedFamily w (L w))
  (x : ∀ w : FinitePlace F, ι → (L w).D.Ω)
  (E : Finset (FinitePlace F)) (t : ∀ v : FinitePlace F, (L v).D.Ω → (L v).D.Ω)
  (r c : (FinitePlace F) → ℕ) (η : (FinitePlace F) → Bool) (e : (FinitePlace F) → Option Bool) (d : (FinitePlace F) → Option ℕ)
  (adm : ℕ → ι → Prop) (ρ : ℕ → Finset ι) (tw : ι → ι)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (hl : ∀ v ∉ E, c v = 0)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v : (FinitePlace F), (D v).label (x v (tw i)) = (D v).label (t v (x v i)))
    (hu : ∀ k i, adm k i → ∀ v ∉ E, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v (tw i)).1 = ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c η e d adm (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (t w (x w i))) k i)
    (compatible : ∀ v ∈ E, ∃ y, (harmonicJointRule E c η e d) v (twistPair (D v).label (t v) y))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (ε : ℝ) (sign : ε * (∏ v ∈ E, labelSign (η v)) = 1)
    (h : ℕ → ℝ) (hK : Tendsto (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) atTop atTop) (hh : Tendsto h atTop atTop)
    (Z W : ℕ → ι → ℂ) (central : ∀ n, ∀ i ∈ ρ n, Z n (tw i) = W n i)
    (traces : ∃ active : ℕ → ι → Prop, (∀ k i, active k i → adm k i) ∧
      (∀ k, ∀ i ∈ (fun (n : ℕ) => Finset.image tw (ρ n)) k, active k i) ∧
      ∃ cap : ℕ → ℕ, Tendsto cap atTop atTop ∧ ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ k i, i ∈ s k ↔
        (active k i ∧ ∀ v, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1 ≤ max (cap k) (max 2 (c v + 2*r v))) ∧
        ∀ v ∉ adjointCutoff E R, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1 = 0) ∧
      harmonicLocalRows L D (fun w _ => x w) (adjointCutoff E R) (idealClassResidue F) ε (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) s (fun (n : ℕ) => Finset.image tw (ρ n))
        (fun k i => (fun (n : ℕ) (i : ι) (U : Finset (FinitePlace F)) => adjointMass (F:=F) (b₀ n i) (harmonicScale (F:=F) (H n)) U) k i (adjointCutoff E R)) Z)
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (B L₀ c₁ HD HX HU : ℝ) (hc₀ : 0 ≤ c₁)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (rows : ∀ᶠ cut in atTop, ∀ᶠ j in atTop,
      adjointSignedEndpointRow (Χ:=Χ) E C M B L₀ c₁ HD HX HU
        family full ((fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) j) ((fun (n : ℕ) (j : InfinitePlace F) => 2*H n j) j) ((fun (n : ℕ) => Finset.image tw (ρ n)) j) ((fun (n : ℕ) (i : ι) (U : Finset (FinitePlace F)) => adjointMass (F:=F) (b₀ n i) (harmonicScale (F:=F) (H n)) U) j) cut) :
    let b := ∏ v ∈ E, (L v).pl.real {x | (harmonicJointRule E c η e d) v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, (((fun (n : ℕ) (j : InfinitePlace F) => 2*H n j) n u:ℝ)-1))
    let lo := b * (3 / 4) ^ Fintype.card (InfinitePlace F) / (2 * c₁)
    let hi := 2 * b / c₁
    let T := harmonicFullEvent (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) h (fun (n : ℕ) => Finset.image tw (ρ n)) Z
    let U := harmonicFullEvent (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) h ρ W
    0 < b ∧ 0 < c₁ ∧ 0 < lo ∧ 0 < hi ∧
    Tendsto (fun n => scal n * (ρ n).card) atTop (𝓝 b) ∧
    (∀ᶠ n in atTop, lo * (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) n ≤ ((ρ n).card:ℝ) ∧ ((ρ n).card:ℝ) ≤ hi * (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) n) ∧
    (∀ n i, i ∈ U n ↔ tw i ∈ T n) ∧
    Lower (fun n => scal n * (U n).card) (b/4) ∧
    1/4 ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop := by
  obtain ⟨_,_,matchRows,packet⟩ := harmonic_indexed_carrier (F:=F) (ι:=ι) L D x E t r c η e d adm ρ tw
    data hl ht hw hp hu original
  obtain ⟨active,sub,keep,tr⟩ := traces
  refine harmonic_original_count (F:=F) (Χ:=Χ) L D (fun w _ => x w) E t (harmonicJointRule E c η e d) r c data
    (harmonic_joint_fixed E c η e d hl) compatible norm ?_ ε (fun v => labelSign (η v)) sign ?_
    (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) h hK hh (fun (n : ℕ) => Finset.image tw (ρ n)) Z active (fun (n : ℕ) (i : ι) (U : Finset (FinitePlace F)) => adjointMass (F:=F) (b₀ n i) (harmonicScale (F:=F) (H n)) U) (packet active sub keep) tr C M hc B L₀ c₁ HD HX HU hc₀
    family full A ha analytic tz (fun (n : ℕ) (j : InfinitePlace F) => 2*H n j) rows ρ W (fun _ => tw) (fun _ => ht) matchRows central
  · intro v hv y
    simp only [harmonicJointRule,if_neg hv,twistPair]
  intro v hv y hy
  rw [harmonicJointRule,if_pos hv] at hy
  exact congrArg labelSign hy.2.1

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable [IsTotallyReal F] [Countable F]

local notation "V" => InfinitePlace F
variable   (η₀ : InfinitePlace F → Measure RealPGL) [∀ j, (η₀ j).IsHaarMeasure]
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu₀ : IsAddFundamentalDomain (Additive Fˣ) u μ)

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "I" => Ideal (𝓞 F)

open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar


include mass hm hρ₀ v axis ha hu₀ in
theorem harmonic_indexed_shells
    (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
  (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w : FinitePlace F, MixedFamily w (L w))
  (x : ∀ w : FinitePlace F, ι → (L w).D.Ω)
  (E : Finset (FinitePlace F)) (t : ∀ v : FinitePlace F, (L v).D.Ω → (L v).D.Ω)
  (r c : (FinitePlace F) → ℕ) (η : (FinitePlace F) → Bool) (e : (FinitePlace F) → Option Bool) (d : (FinitePlace F) → Option ℕ)
  (adm : ℕ → ι → Prop) (ρ : ℕ → Finset ι) (tw : ι → ι)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (hl : ∀ v ∉ E, c v = 0)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v : (FinitePlace F), (D v).label (x v (tw i)) = (D v).label (t v (x v i)))
    (hu : ∀ k i, adm k i → ∀ v ∉ E, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v (tw i)).1 = ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c η e d adm (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (t w (x w i))) k i)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (α : ℕ → ι → (FinitePlace F) → ℂˣ) (Lfin : ℕ → ℕ → ι → ℂ → ℂ)
    (ε : ℝ) (phase : ∀ᶠ k in atTop, (∏ j, (-1:ℝ)^((2*H k j-1+1)/2)) = ε)
    (Z : ℕ → ι → ℂ)
    (pos : ∀ k i T, 0 ≤ b₀ k i T)
    (models : ∀ n : ℕ, let U := adjointCutoff E (n:ℝ)
      ∀ B : ∀ w ∈ U, SpectralTest (L w).D (L w).h,
        let T := fun w hw => { L w with B := B w hw }
        ∀ᶠ k in atTop, harmonicCapShell U T η₀ ξ s (H k) (hh₀ k)
          (fun w _ => x w) (α k) (Lfin n k) (b₀ k)
          (fun i => adm k i ∧ ∀ w ∉ U, ((D w).label (x w i)).1 = 0))
    (euler : ∀ n : ℕ, let U := adjointCutoff E (n:ℝ)
      ∀ᶠ k in atTop, ∀ i ∈ (fun (n : ℕ) => Finset.image tw (ρ n)) k, ∃ a d : (FinitePlace F) → ℂ,
        (∀ w ∈ U, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1) ∧
        Z k i = Lfin n k i (1/2) * ∏ w ∈ U, goodEuler w (a w) (d w) (1/2)) :
    adjointCarrierBound E c r adm (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) tw ρ ∧
    ∃ active : ℕ → ι → Prop, (∀ k i, active k i → adm k i) ∧
      (∀ k, ∀ i ∈ (fun (n : ℕ) => Finset.image tw (ρ n)) k, active k i) ∧
      ∃ cap : ℕ → ℕ, Tendsto cap atTop atTop ∧ ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ k i, i ∈ s k ↔
        (active k i ∧ ∀ v, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1 ≤ max (cap k) (max 2 (c v + 2*r v))) ∧
        ∀ v ∉ adjointCutoff E R, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1 = 0) ∧
      harmonicLocalRows L D (fun w _ => x w) (adjointCutoff E R) (idealClassResidue F) ε (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) s (fun (n : ℕ) => Finset.image tw (ρ n))
        (fun k i => (fun (n : ℕ) (i : ι) (U : Finset (FinitePlace F)) => adjointMass (F:=F) (b₀ n i) (harmonicScale (F:=F) (H n)) U) k i (adjointCutoff E R)) Z := by
  obtain ⟨bound,event,_⟩ := harmonic_indexed_carrier (F:=F) (ι:=ι) L D x E t r c η e d adm ρ tw
    data hl ht hw hp hu original
  exact ⟨bound,harmonic_diagonal_rows (F:=F) E η₀ ν ρ₀ μ mass hm hρ₀ v u hu₀ cover ξ s axis ha
    L D (fun w _ => x w) H hh₀ α Lfin b₀ adm ε phase (fun (n : ℕ) => Finset.image tw (ρ n)) Z r c event pos models euler⟩

end QuadraticTwists.Hilbert.Hecke
