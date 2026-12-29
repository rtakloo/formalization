import HilbertHarmonicPositiveAuxiliary
import HilbertHarmonicBoxRescale
import HilbertHarmonicBoxCount

/-! §29, lines 6998–7006. A common array of occurrence coefficients
works for all positive subsequences and all auxiliary boxes. -/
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
local notation "m₀" => finitePGLHaar F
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

open Polynomial QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical

theorem harmonic_positive_box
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
    (h : ℕ → ℝ) (hK : Tendsto (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) atTop atTop) (hh : Tendsto h atTop atTop)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ₀ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ₀.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ₀ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu₀ : IsAddFundamentalDomain (Additive Fˣ) u μ₀)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha₀ : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (spec : HarmonicSpectrum (traceRight m₀ η) (harmonicCuspSpace m₀ η ξ s) Q)
    (ram : ∀ k i, adm k i → {w | ((D w).label (x w i)).1 ≠ 0}.Finite)
    (prod : ∀ T : Finset P, E ⊆ T → ∀ k i, adm k i →
      (∀ w ∉ T, ((D w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H D Q k i)
    (analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y₀ w)))
    (bern : ∀ w : P, harmonicBernsteinBound w)

    (dim : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (n₀ k)) J))
    (model : ∀ k j, harmonicDiskModel (η j) (n₀ k j)) :
    let W := fun k => harmonicLevelSum η (n₀ k)
    let occ := harmonicCoefficientAt η ξ s L x H α₀ W (fun _ => Q)
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    ∀ f : ℕ → ℕ, StrictMono f →
    (∀ᶠ n in atTop, (∏ j, (-1:ℝ)^(H (f n) j)) * (∏ v ∈ E, labelSign (γ v)) = 1) →
    let b₀ := fun k i U => ‖a (f k) i U‖^2
    let Z := fun (_ : ℕ) i => G i (1/2)
    let K := fun n => ∏ j, 2*(H (f n) j:ℝ)
    let Ω := fun n => (ρ (f n)).image tw
    let Q := harmonicJointRule E c γ e d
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
      let wt := fun R n i => adjointMass (b₀ n i) (harmonicScale (F:=F) (H (f n))) (adjointCutoff E R)
      0 < νT.real S ∧ ∀ᶠ R in atTop,
        Tendsto (fun n => ∑ i ∈ (Ω n).filter (fun i => y n i ∈ S), wt R n i)
          atTop (𝓝 (b * νT.real S)) ∧
        Lower (fun n => ∑ i ∈ (harmonicFullEvent K (h ∘ f) Ω Z n).filter (fun i => y n i ∈ S),
          wt R n i) (b * νT.real S / 4) := by
  intro W occ
  obtain ⟨a,sel,zero,eq,_,allRows⟩ := harmonic_positive_auxiliary E η Y₀ x H D Q G
    hh₀ t r c γ e d ρ tw data hl ht hw classes hu original h hK hh ν ρ₀ μ₀ mass hm hρ₀
    v u hu₀ cover ξ s axis ha₀ spec ram prod analytic principal ind bern dim model
  refine ⟨a,sel,zero,eq,?_⟩
  intro f hf positive b₀ Z K Ω rule b T dis θ hθ y νT lo hi hlh hlo hhi J inner outer S wt
  obtain ⟨_,_,_,_,_,_,_,packet,traces⟩ := allRows f hf positive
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
    apply div_nonneg (sq_nonneg _)
    unfold harmonicScale
    rw [mul_right_comm]
    exact (spectralDen_pos (adjointCutoff E R) (fun j => 2*H (f n) j-1)
      (fun j => (tt_row_weight (hh₀ (f n) j)).1)).le
  have sub : ∀ n, harmonicFullEvent K (h ∘ f) Ω Z n ⊆ Ω n := fun _ => filter_subset _ _
  suffices aux : Tendsto (fun n => ∑ i ∈ (Ω n).filter (fun i => y n i ∈ S), wt R n i)
      atTop (𝓝 (b * νT.real S)) ∧ (0 < b → Lower (fun n =>
        (∑ i ∈ (harmonicFullEvent K (h ∘ f) Ω Z n).filter (fun i => y n i ∈ S), wt R n i) /
        ∑ i ∈ (Ω n).filter (fun i => y n i ∈ S), wt R n i) (1/4)) by
    refine ⟨aux.1,?_⟩
    rcases hb.eq_or_lt with h0|hp
    · rw [← h0,zero_mul,zero_div]
      intro z ha'
      exact Eventually.of_forall fun n => ha'.trans_le
        (sum_nonneg fun i hi => hd n i (sub n (mem_filter.mp hi).1))
    have low := harmonic_lower_of_ratio (aux.2 hp) aux.1 (mul_pos hp hν)
    rwa [show (1/4:ℝ) * (b * νT.real S) = b * νT.real S / 4 by ring] at low
  rw [box]
  refine (harmonic_box_rescale Ω _ sub (wt R) hd y q hq b hb ?_).2.2
    lo hi hlh hlo hhi J inner outer
  intro p M hM bound
  let extP : FinitePlace F → ℝ[X] := fun w => if hw : w ∈ T then p ⟨w,hw⟩ else 1
  let B := fun w => if hw : w ∈ T then M ⟨w,hw⟩ else 1
  have hB : ∀ w, 0 < B w := by
    intro w
    unfold B
    split
    · exact hM _
    · exact zero_lt_one
  have hP : ∀ w, ∀ a : ℝ, |a| ≤ 2 → (extP w).eval a ^ 2 ≤ B w := by
    intro w a ha'
    by_cases hw : w ∈ T
    · simpa only [extP,B,dif_pos hw] using bound ⟨w,hw⟩ a ha'
    · simp [extP,B,hw]
  have result := polys θ hθ extP B hB hP
  have prodT (f : FinitePlace F → ℝ) : (∏ w ∈ T, f w) = ∏ w : T, f w.val := by
    simpa only [attach_eq_univ] using (prod_attach T f).symm
  dsimp only at result
  simp only [prodT,extP,B,dif_pos (Subtype.property _)] at result
  have row (n) (A : Finset ι) (hA : A ⊆ Ω n) :
      (∑ i ∈ A, wt R n i * ∏ w : T, ((p w).eval (y n i w : ℝ))^2 / M w) =
      ∑ i ∈ A, wt R n i * ∏ w : T,
        ((p w).eval (θ w.val * harmonicEigen w.val (L w.val) (D w.val) (x w.val i)))^2 / M w := by
    refine sum_congr rfl fun i hi => ?_
    simp only [coord n i (hA hi)]
  simp only [row _ _ (Subset.refl (Ω _)),row _ _ (sub _)]
  exact result

end QuadraticTwists.Hilbert.Hecke
