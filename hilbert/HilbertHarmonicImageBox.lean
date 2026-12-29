import HilbertHarmonicPolynomialShells
import HilbertHarmonicBoxRescale
import HilbertHarmonicBoxCount
import HilbertHarmonicJointAuxiliary

/-! §29, lines 6998–7006. Pass from products of polynomial squares to
boxes on the image of the original row, including the empty product. -/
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
open Polynomial QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical

variable (H : ℕ → InfinitePlace F → ℕ) (b₀ : ℕ → ι → Finset (FinitePlace F) → ℝ)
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
theorem harmonic_image_box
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
        Z k i = Lfin n k i (1/2) * ∏ w ∈ U, goodEuler w (a w) (d w) (1/2))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sign : ε * (∏ v ∈ E, labelSign (η v)) = 1)
    (tests : ∀ v (n : ℕ), localTestConclusion (L v).D (D v).label (L v).h
      (t v) (r v) (c v) (harmonicJointRule E c η e d v) (1 / ((n:ℝ)+1)))
    (h : ℕ → ℝ) (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
    (hh : Tendsto h atTop atTop) :
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let Ω := fun n => (ρ n).image tw
    let Q := harmonicJointRule E c η e d
    let b := ∏ w ∈ E, (L w).pl.real {a | Q w (twistPair (D w).label (t w) a)}
    ∀ T : Finset (FinitePlace F), Disjoint E T →
    ∀ θ : FinitePlace F → ℝ, (∀ w, |θ w| = 1) →
    let y : ℕ → ι → T → Set.Icc (-2:ℝ) 2 := fun _ i w =>
      Set.projIcc (-2:ℝ) 2 (by norm_num)
        (θ w.val * harmonicEigen w.val (L w.val) (D w.val) (x w.val i))
    let νT := Measure.pi fun w : T => harmonicModel (Ideal.absNorm w.val.maximalIdeal.asIdeal)
    ∀ (lo hi : T → ℝ), (∀ w, lo w < hi w) → (∀ w, -2 ≤ lo w) →
      (∀ w, hi w ≤ 2) → ∀ J : T → Set (Set.Icc (-2:ℝ) 2),
      (∀ w, ∀ a : Set.Icc (-2:ℝ) 2, lo w < a.val → a.val < hi w → a ∈ J w) →
      (∀ w, ∀ a ∈ J w, lo w ≤ a.val ∧ a.val ≤ hi w) →
      let S := Set.pi Set.univ J
      let wt := fun R n i => adjointMass (b₀ n i) (harmonicScale (F:=F) (H n)) (adjointCutoff E R)
      0 < νT.real S ∧ ∀ᶠ R in atTop,
        Tendsto (fun n => ∑ i ∈ (Ω n).filter (fun i => y n i ∈ S), wt R n i)
          atTop (𝓝 (b * νT.real S)) ∧
        Lower (fun n => ∑ i ∈ (harmonicFullEvent K h Ω Z n).filter (fun i => y n i ∈ S),
          wt R n i) (b * νT.real S / 4) := by
  intro K Ω Q b T dis θ hθ y νT lo hi hlh hlo hhi J inner outer S wt
  obtain ⟨_,_,_,_,packet,traces⟩ := harmonic_polynomial_shells H b₀ η₀ ν ρ₀ μ mass
    hm hρ₀ v u hu₀ ξ s axis ha L D x E t r c η e d adm ρ tw data hl ht hw hp hu original
    cover hh₀ α Lfin ε phase Z pos models euler norm sign tests h hK hh
  let q := fun w : T => Ideal.absNorm w.val.maximalIdeal.asIdeal
  have hq : ∀ w, 2 ≤ q w := fun w =>
    NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.val.maximalIdeal
  haveI : ∀ w : T, IsProbabilityMeasure (harmonicModel (q w)) := fun w => harmonic_model_probability (hq w)
  have box : νT.real S = ∏ w : T, (harmonicModel (q w)).real (J w) := by
    change (Measure.pi fun w : T => harmonicModel (q w)).real (Set.pi Set.univ J) = _
    simp only [Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  have hν : 0 < νT.real S := by
    rw [box]
    refine prod_pos fun w _ => ?_
    exact ENNReal.toReal_pos
      (harmonic_model_interval (hq w) (hlh w) (hlo w) (hhi w) (J w) (inner w) (outer w)).2.ne'
      (measure_ne_top _ _)
  refine ⟨hν,?_⟩
  have hb : 0 ≤ b := prod_nonneg (fun _ _ => measureReal_nonneg)
  have coord (n i) (hi : i ∈ Ω n) (w : T) :
      (y n i w).val = θ w.val * harmonicEigen w.val (L w.val) (D w.val) (x w.val i) := by
    have he : w.val ∉ E := fun hw => disjoint_left.mp dis hw w.property
    have hz := ((packet n i).mp hi).2 w.val
    simp only [harmonicJointRule,if_neg he,twistPair] at hz
    have bd : |θ w.val * harmonicEigen w.val (L w.val) (D w.val) (x w.val i)| ≤ 2 := by
      rw [abs_mul,hθ,one_mul]
      exact (harmonic_satake_coordinate w.val (L w.val) (D w.val) _ hz).1
    unfold y
    rw [Set.projIcc_of_mem _ (abs_le.mp bd)]
  filter_upwards [traces T dis] with R hR
  obtain ⟨_,_,polys⟩ := hR
  have hd (n i) (_hi : i ∈ Ω n) : 0 ≤ wt R n i := by
    apply div_nonneg (pos n i _)
    unfold harmonicScale
    rw [mul_right_comm]
    exact (spectralDen_pos (adjointCutoff E R) (fun j => 2*H n j-1)
      (fun j => (tt_row_weight (hh₀ n j)).1)).le
  have sub : ∀ n, harmonicFullEvent K h Ω Z n ⊆ Ω n := fun _ => filter_subset _ _
  suffices aux : Tendsto (fun n => ∑ i ∈ (Ω n).filter (fun i => y n i ∈ S), wt R n i)
      atTop (𝓝 (b * νT.real S)) ∧ (0 < b → Lower (fun n =>
        (∑ i ∈ (harmonicFullEvent K h Ω Z n).filter (fun i => y n i ∈ S), wt R n i) /
        ∑ i ∈ (Ω n).filter (fun i => y n i ∈ S), wt R n i) (1/4)) by
    refine ⟨aux.1,?_⟩
    rcases hb.eq_or_lt with h0|hp
    · rw [← h0,zero_mul,zero_div]
      intro a ha'
      exact Eventually.of_forall fun n => ha'.trans_le
        (sum_nonneg fun i hi => hd n i (sub n (mem_filter.mp hi).1))
    have low := harmonic_lower_of_ratio (aux.2 hp) aux.1 (mul_pos hp hν)
    rwa [show (1/4:ℝ) * (b * νT.real S) = b * νT.real S / 4 by ring] at low
  rw [box]
  refine (harmonic_box_rescale Ω _ sub (wt R) hd y q hq b hb ?_).2.2
    lo hi hlh hlo hhi J inner outer
  intro p M hM bound
  let P := fun w => if hw : w ∈ T then p ⟨w,hw⟩ else 1
  let B := fun w => if hw : w ∈ T then M ⟨w,hw⟩ else 1
  have hB : ∀ w, 0 < B w := by
    intro w
    unfold B
    split
    · exact hM _
    · exact zero_lt_one
  have hP : ∀ w, ∀ a : ℝ, |a| ≤ 2 → (P w).eval a ^ 2 ≤ B w := by
    intro w a ha'
    by_cases hw : w ∈ T
    · simpa only [P,B,dif_pos hw] using bound ⟨w,hw⟩ a ha'
    · simp [P,B,hw]
  have result := polys θ hθ P B hB hP
  have prodT (f : FinitePlace F → ℝ) : (∏ w ∈ T, f w) = ∏ w : T, f w.val := by
    simpa only [attach_eq_univ] using (prod_attach T f).symm
  dsimp only at result
  simp only [prodT,P,B,dif_pos (Subtype.property _)] at result
  have row (n) (A : Finset ι) (hA : A ⊆ Ω n) :
      (∑ i ∈ A, wt R n i * ∏ w : T, ((p w).eval (y n i w : ℝ))^2 / M w) =
      ∑ i ∈ A, wt R n i * ∏ w : T,
        ((p w).eval (θ w.val * harmonicEigen w.val (L w.val) (D w.val) (x w.val i)))^2 / M w := by
    refine sum_congr rfl fun i hi => ?_
    simp only [coord n i (hA hi)]
  simp only [row _ _ (Subset.refl (Ω _)),row _ _ (sub _)]
  exact result

end QuadraticTwists.Hilbert.Hecke
