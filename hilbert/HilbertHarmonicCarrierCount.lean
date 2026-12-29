import HilbertAdjointCarrierJoint
import HilbertHarmonicCarrierGood
import HilbertMixedAxisDomains
import HilbertMixedHaarExistence

/-! §29, lines 6978–6986. Detect nonempty packets using the original
base models before choosing a good system. Transfer a single product
patch to the ordinary count, retaining the whole ambient row for
unions of prescriptions. -/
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
open QuadraticTwists.Moments Finset
variable {ι : Type}
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "I" => Ideal (𝓞 F)
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar
variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ)
    (adm : ℕ → ι → Prop)

variable
    (l : (FinitePlace F) → ℕ) (sg : (FinitePlace F) → Bool) (old : (FinitePlace F) → Option Bool) (lev : (FinitePlace F) → Option ℕ)
    (twist : ∀ w, (N w).D.Ω → (N w).D.Ω)
    (r c₀ : (FinitePlace F) → ℕ) (δ : ℕ → ℝ) (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (tests : ∀ w n, localTestConclusion (N w).D (D w).label (N w).h
      (twist w) (r w) (c₀ w) (harmonicJointRule E l sg old lev w) (δ n))
    (norm : ∀ w ∉ E, (N w).D.μ ((D w).family.levels 0) = 1)
    (compat : ∀ w ∈ E, ∃ x, harmonicWeakRegular (N w).D x ∧
      harmonicJointRule E l sg old lev w (twistPair (D w).label (twist w) x))
    (x : ∀ w, ι → (N w).D.Ω)
    (A Z : ι → ℂ → ℂ) (tw : ι → ι) (s₀ Y Ω : ℕ → Finset ι)
    (packet : harmonicIndexedPacket E l sg old lev adm
      (fun w i => (D w).label (x w i)) (fun w i => (D w).label (twist w (x w i)))
      A Z tw s₀ Y Ω)
    (a : ℕ → ι → Finset (FinitePlace F) → ℂ)
    (L₀ : ℕ → ι → ℂ → ℂ)
    (base : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (h k) (hh k)
        (fun w _ => x w) (α k) (L₀ k) (fun i U => ‖a k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0))
    (hK : Tendsto (fun k => ∏ j, 2 * (h k j:ℝ)) atTop atTop)

include v cover axis ha tests he ht norm compat packet base hK in
theorem harmonic_carrier_nonempty :
    ∀ᶠ k in atTop, (Ω k).Nonempty ∧ (Y k).Nonempty ∧ ((s₀ k).image tw).Nonempty := by
  let Q := harmonicJointRule E l sg old lev
  let b := ∏ w ∈ E, (N w).pl.real {z | Q w (twistPair (D w).label (twist w) z)}
  have hb : 0 < b := prod_pos (harmonic_compatible_family N D E twist Q r c₀ δ
    mixed_trace_exact ht tests compat)
  have sph (w) (hw : w ∉ E) (z) :
      Q w (twistPair (D w).label (twist w) z) ↔ ((D w).label z).1 = 0 := by
    simp only [Q,harmonicJointRule,if_neg hw,twistPair]
  have lim := ((harmonic_cap_mass E η v cover ξ s axis ha N D (fun w _ => x w)
    h hh α L₀ (fun k i U => ‖a k i U‖^2) adm base hK).choose_spec.choose_spec.2.2.2 E
    (Subset.refl _) twist Q r c₀ δ he ht tests norm sph Ω (Eventually.of_forall packet.2.1)).1
  filter_upwards [lim.eventually (lt_mem_nhds hb)] with k hk
  have ho : (Ω k).Nonempty := by
    by_contra h₀
    simp [Finset.not_nonempty_iff_eq_empty.mp h₀] at hk
  obtain ⟨sub,card⟩ := packet.2.2.2.2.1 k
  have hy := Finset.card_pos.mp (card.symm ▸ Finset.card_pos.mpr ho : 0 < (Y k).card)
  exact ⟨ho,hy,(hy.mono sub).image tw⟩

/-- An absolute lower count, allowing the sign condition only
along part of the sequence. -/
theorem harmonic_carrier_absolute (Y U : ℕ → Finset ι) (sign : ℕ → Prop)
    (scale : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (size : Tendsto (fun k => scale k * (Y k).card) atTop (𝓝 b))
    (low : ∀ p : ℝ, p < 1/4 → ∀ᶠ k in atTop, sign k → p < ((U k).card:ℝ) / (Y k).card) :
    ∀ p : ℝ, p < b/4 → ∀ᶠ k in atTop, sign k → p < scale k * (U k).card := by
  intro p hp
  obtain ⟨r,pr,hr⟩ := exists_between (show p/b < 1/4 by
    rw [div_lt_iff₀ hb]; linarith)
  filter_upwards [low r hr,size.eventually (lt_mem_nhds hb),
    (size.const_mul r).eventually (lt_mem_nhds ((div_lt_iff₀ hb).mp pr))] with k hk pos h
  intro hs
  have ne : ((Y k).card:ℝ) ≠ 0 := right_ne_zero_of_mul (ne_of_gt pos)
  apply lt_trans h
  convert mul_lt_mul_of_pos_right (hk hs) pos using 1
  field_simp
  ring

local notation "carrier" => fun k => Finset.image tw (s₀ k)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "wt" => fun k j => 2*h k j-1
variable (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] (κ : ℝ)
local notation "C₀" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ

include v cover axis ha tests he ht norm compat packet base hK in
theorem harmonic_carrier_count
    (inj : ∀ k, Set.InjOn tw (Y k : Set ι))
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (count : Tendsto (fun y : ℝ => ((awayIdeals (F:=F) ∅ y).card:ℝ) / y) atTop (𝓝 κ))
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ) (J : ℕ → ι → ℂ)
    (patch : (∀ᶠ k in atTop, carrier k = ∅) ∨
      ∃ g : ℕ → ι → ∀ w : P, w ∉ E → AdjointGoodData w,
      let b := fun j i => adjointEdgeProduct E (g j i) (a j i E)
      let d := harmonicCapPatch carrier a b
      (∀ᶠ k in atTop, ∀ i ∈ carrier k,
        (∀ w (hw : w ∉ E), ‖(α k i w:ℂ)‖ = 1 ∧ (g k i w hw).α = α k i w) ∧
        ((J k i).re:ℂ) = J k i ∧
        adjointEndpointNorm E (g k i) C₀ (fun _ => Real.pi) (wt k) (J k i) E
          (Finset.Subset.refl _) mixedTraceChar dF (fun w _ => N w) (fun w _ => x w i)
          (a k i E)) ∧
      (∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
        let T := fun w hw => { N w with B := B w hw }
        ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (h k) (hh k)
          (fun w _ => x w) (α k) (L₁ R k) (fun i U => ‖d k i U‖^2)
          (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0)))
    {Λ : Type} (level : P → ℝ) (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ) (family : ℝ → Finset Λ)
    (univLaw : ∀ Q u, u ∈ family Q ↔ cuspidal u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ conduct u ≤ Q)
    (analytic : ∀ u, cuspidal u → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (B : ℝ) (hB : 0 ≤ B)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        B * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (H₀ J₀ : ℝ) (lifts : ∀ᶠ k in atTop, adjointCarrierLift E level cuspidal central conduct
      full H₀ J₀ (h k) (carrier k) (α k) (J k)) :
    let K := fun k => ∏ j, 2 * (h k j:ℝ)
    let c := C₀
    let q := fun _ : V => Real.pi
    let scale := fun k => adjointFieldConstant c q / ∏ j, (2*(h k j:ℝ)-1)
    let b := ∏ w ∈ E, (N w).pl.real {z | harmonicJointRule E l sg old lev w
      (twistPair (D w).label (twist w) z)}
    let sign := fun k => (∏ j, (-1:ℝ)^(h k j)) * (∏ w ∈ E, labelSign (sg w)) = 1
    0 < κ ∧ 0 < c ∧ 0 < b ∧
    Tendsto (fun k => scale k * (Y k).card) atTop (𝓝 b) ∧
    (∃ (d : ℕ → ι → Finset P → ℂ) (C G : ℝ) (f : ℝ → ℝ), Tendsto f atTop (𝓝 0) ∧
      (∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
        let T := fun w hw => { N w with B := B w hw }
        ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (h k) (hh k)
          (fun w _ => x w) (α k) (L₁ R k) (fun i U => ‖d k i U‖^2)
          (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0)) ∧
      (∀ᶠ R in atTop, ∀ᶠ k in atTop,
        adjointWeightedNormRow E c q C G R (K k) (f (K k)) (wt k) (carrier k) (d k))) ∧
    ((∀ᶠ k in atTop, sign k → ∀ i ∈ Ω k, Differentiable ℂ (Z i) ∧
      ∃ a₁ a₂ : P → ℂ, harmonicFullRay a₁ a₂ (Z i) ∧
      (∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1 ∧ a₁ w + a₂ w = (α k i w:ℂ)+(α k i w:ℂ)⁻¹ ∧ a₁ w * a₂ w = 1) ∧
      (∀ w ∈ E, ‖a₁ w‖ ≤ 1 ∧ ‖a₂ w‖ ≤ 1)) →
    ∀ H : ℕ → ℝ, Tendsto H atTop atTop →
    let U := harmonicFullEvent K H Y (fun _ i => A i (1/2))
    (∀ p : ℝ, p < 1/4 → ∀ᶠ k in atTop, sign k → p < ((U k).card:ℝ) / (Y k).card) ∧
    (∀ p : ℝ, p < b/4 → ∀ᶠ k in atTop, sign k → p < scale k * (U k).card) ∧
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ᶠ k in atTop, sign (φ k)) →
      1/4 ≤ liminf (fun k => ((U (φ k)).card:ℝ) / (Y (φ k)).card) atTop) := by
  intro K c q scale b sign
  have nonempty := harmonic_carrier_nonempty E η v cover ξ s axis ha N D h hh α adm
    l sg old lev twist r c₀ δ he ht tests norm compat x A Z tw s₀ Y Ω packet a L₀ base hK
  rcases patch with empty | ⟨g,start,models⟩
  · obtain ⟨k,hn,hz⟩ := (nonempty.and empty).exists
    exact (hn.2.2.ne_empty hz).elim
  have hk := ideal_count_positive count
  have hc : 0 < c := adjoint_mv_constant_pos η₀ η₁ (adjoint_complete_two F).1 hk
  have hq : ∀ j, 0 < q j := fun _ => Real.pi_pos
  obtain ⟨C,G,f,_,_,hf,rows⟩ := adjoint_carrier_rows E η v cover ξ s axis ha N D x l r h
    hh α L₀ a adm base level cuspidal central conduct full c q H₀ J₀ family univLaw analytic
    B hB tz hc hq hK
  let d := harmonicCapPatch carrier a (fun j i => adjointEdgeProduct E (g j i) (a j i E))
  have amb : ∀ᶠ R in atTop, ∀ᶠ k in atTop,
      adjointWeightedNormRow E c q C G R (K k) (f (K k)) (wt k) (carrier k) (d k) := by
    have allrows := rows tw s₀ bound g J (start.mono fun k sk i hi w hw =>
      ⟨((sk i hi).1 w hw).1,by rw [((sk i hi).1 w hw).2]⟩)
      (start.mono fun k sk i hi => (sk i hi).2) lifts
    exact allrows.mono fun _ hR => hR.mono fun _ row => row.1
  have sub (k) : Ω k ⊆ carrier k := by
    have e : (Y k).image tw = Ω k := by
      apply eq_of_subset_of_card_le
      · exact image_subset_iff.mpr fun i hi => (packet.2.2.1 k i).mp hi
      rw [card_image_of_injOn (inj k),(packet.2.2.2.2.1 k).2]
    rw [← e]
    exact image_subset_image (packet.2.2.2.2.1 k).1
  obtain ⟨hb,size,_,hit⟩ := harmonic_ordinary_cap E η v cover ξ s axis ha N D h hh α adm
    l sg old lev twist r c₀ δ he ht tests norm compat x A Z tw s₀ Y Ω packet d L₁ models hK
    c q hc hq C G f hf (amb.mono fun _ hr => hr.mono fun k row => harmonic_atom_row row (sub k))
  refine ⟨hk,hc,hb,size,⟨d,C,G,f,hf,models,amb⟩,?_⟩
  intro rays H hH U
  obtain ⟨ν,ρ,μ,_,hν,hρ,hμ,_,mass,hr,hm,_⟩ := mixed_haar_exists F
  obtain ⟨u,_,hu⟩ := (mixed_axis_domains F).1
  letI := hν
  letI := hρ
  letI := hμ
  obtain ⟨low,lim⟩ := hit ν ρ μ mass hm hr u (hu μ) rays H hH
  exact ⟨low,harmonic_carrier_absolute Y U sign scale b hb size low,lim⟩

end QuadraticTwists.Hilbert.Hecke
