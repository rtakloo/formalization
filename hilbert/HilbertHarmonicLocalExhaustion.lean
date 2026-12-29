import HilbertHarmonicWeightExhaustion
import HilbertHarmonicMainLocal

/-! §22, v1 lines 5114–5123. Pass from one exhaustive sequence to all
admissible weights by product height. The eligible subsequences of weights
need neither be injective nor respect the order of the enumeration. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5000
local notation "I₂" => Set.Icc (-2:ℝ) 2

section Transfer
variable {V ι T : Type} [Fintype V] [Fintype T]

def harmonicLocalTail (P : (V → ℕ) → Prop) : Prop :=
  ∃ B : ℝ, ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → B ≤ (∏ j, 2*(h j:ℝ)) → P h

def harmonicLocalLower (positive : (V → ℕ) → Prop) (f : (V → ℕ) → ℝ) (b : ℝ) : Prop :=
  (∀ q : ℝ, q < b → harmonicLocalTail (fun h => positive h → q < f h)) ∧
  ∀ a : ℕ → V → ℕ, (∀ n j, 2 ≤ a n j) →
    Tendsto (fun n => ∏ j, 2*(a n j:ℝ)) atTop atTop →
    (∀ᶠ n in atTop, positive (a n)) →
    b ≤ liminf (fun n => f (a n)) atTop

def harmonicLocalUniform (positive : (V → ℕ) → Prop) (ρ U : (V → ℕ) → Finset ι)
    (y : ι → T → I₂) (ν : Measure (T → I₂)) : Prop :=
  IsProbabilityMeasure ν ∧ harmonicLocalTail (fun h => 0 < (ρ h).card) ∧
  (∀ g : C((T → I₂),ℝ), ∀ ε : ℝ, 0 < ε →
    harmonicLocalTail (fun h =>
      |(∑ i ∈ ρ h, (1 / (ρ h).card : ℝ) * g (y i)) - ∫ z, g z ∂ν| < ε)) ∧
  (∀ g : C((T → I₂),ℝ), (∀ z, 0 ≤ g z) →
    harmonicLocalLower positive (fun h => ∑ i ∈ U h, (1 / (ρ h).card : ℝ) * g (y i))
      (1/4 * ∫ z, g z ∂ν)) ∧
  ∀ (lo hi : T → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) →
    (∀ v, hi v ≤ 2) → ∀ J : T → Set I₂,
    (∀ v, ∀ u : I₂, lo v < u.val → u.val < hi v → u ∈ J v) →
    (∀ v, ∀ u ∈ J v, lo v ≤ u.val ∧ u.val ≤ hi v) →
    let S := Set.pi Set.univ J
    let B := fun h => (ρ h).filter fun i => y i ∈ S
    let hits := fun h => (U h).filter fun i => y i ∈ S
    0 < ν.real S ∧
    harmonicLocalTail (fun h => 0 < (ρ h).card ∧ 0 < (B h).card) ∧
    (∀ ε : ℝ, 0 < ε → harmonicLocalTail (fun h =>
      |((B h).card : ℝ) / (ρ h).card - ν.real S| < ε)) ∧
    harmonicLocalLower positive (fun h => ((hits h).card : ℝ) / (B h).card) (1/4)

variable (H : ℕ → V → ℕ)
  (covers : ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → ∃ n, H n = h)

include covers in
theorem harmonic_local_lower (positive : (V → ℕ) → Prop) (f : (V → ℕ) → ℝ) (b : ℝ)
    (nn : ∀ h, 0 ≤ f h)
    (ub : ∃ C : ℝ, ∀ᶠ n in atTop, f (H n) ≤ C)
    (low : ∀ q : ℝ, q < b → ∀ᶠ n in atTop, positive (H n) → q < f (H n)) :
    harmonicLocalLower positive f b := by
  have tail (q : ℝ) (hq : q < b) : harmonicLocalTail (fun h => positive h → q < f h) :=
    harmonic_weight_threshold H covers (fun h => positive h → q < f h) (low q hq)
  refine ⟨tail,?_⟩
  intro a ha grow sign
  obtain ⟨C,hC⟩ := ub
  obtain ⟨B,hB⟩ := harmonic_weight_threshold H covers (fun h => f h ≤ C) hC
  have bounded : ∀ᶠ n in atTop, f (a n) ≤ C := by
    filter_upwards [grow.eventually (eventually_ge_atTop B)] with n hn
    exact hB _ (ha n) hn
  apply (le_liminf_iff (isBoundedUnder_of_eventually_le bounded).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun n => nn (a n))))).mpr
  intro q hq
  obtain ⟨R,hR⟩ := tail q hq
  filter_upwards [grow.eventually (eventually_ge_atTop R),sign] with n hn hs
  exact hR _ (ha n) hn hs

include covers in
theorem harmonic_local_exhaustion (positive : (V → ℕ) → Prop)
    (ρ U : (V → ℕ) → Finset ι) (y : ι → T → I₂) (ν : Measure (T → I₂))
    (sub : ∀ h, U h ⊆ ρ h)
    (seq : harmonicLocalConclusion (fun n => positive (H n)) (fun n => ρ (H n))
      (fun n => U (H n)) (fun _ => y) ν) :
    harmonicLocalUniform positive ρ U y ν := by
  obtain ⟨prob,mean,lower,boxes⟩ := seq
  letI : IsProbabilityMeasure ν := prob
  let one : C((T → I₂),ℝ) := ContinuousMap.const _ 1
  have mass : 0 < ∫ z, one z ∂ν := by simp [one]
  have size : ∀ᶠ n in atTop, 0 < (ρ (H n)).card := by
    filter_upwards [(mean one).eventually (lt_mem_nhds mass)] with n hn
    by_contra! bad
    have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
    simp [empty] at hn
  refine ⟨prob,harmonic_weight_threshold H covers (fun h => 0 < (ρ h).card) size,?_,?_,?_⟩
  · intro g ε hε
    unfold harmonicLocalTail
    apply harmonic_weight_threshold H covers
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (mean g) ε hε
  · intro g hg
    refine harmonic_local_lower H covers _ _ _ ?_ ?_ (lower g hg)
    · intro h
      exact sum_nonneg fun i _ => mul_nonneg (by positivity) (hg _)
    refine ⟨(∫ z, g z ∂ν) + 1,?_⟩
    filter_upwards [(mean g).eventually (gt_mem_nhds (lt_add_one _))] with n hn
    exact (sum_le_sum_of_subset_of_nonneg
      (f := fun i => (1 / (ρ (H n)).card : ℝ) * g (y i)) (sub (H n))
      (fun i _ _ => mul_nonneg (by positivity) (hg (y i)))).trans hn.le
  intro lo hi lt hlo hhi J inside outside S B hits
  obtain ⟨pos,limit,density⟩ := boxes lo hi lt hlo hhi J inside outside
  refine ⟨pos,?_,?_,?_⟩
  · unfold harmonicLocalTail
    apply harmonic_weight_threshold H covers
    filter_upwards [size,limit.eventually (lt_mem_nhds pos)] with n hs hn
    refine ⟨hs,?_⟩
    change 0 < ((B (H n)).card : ℝ) / (ρ (H n)).card at hn
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_div] at hn
    exact lt_irrefl _ hn
  · intro ε hε
    unfold harmonicLocalTail
    apply harmonic_weight_threshold H covers
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp limit ε hε
  refine harmonic_local_lower H covers _ _ _ (fun h => by positivity) ?_ ?_
  · refine ⟨1,Eventually.of_forall fun n => ?_⟩
    have inc : hits (H n) ⊆ B (H n) := filter_subset_filter _ (sub (H n))
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card inc) (Nat.cast_nonneg _)
  intro q hq
  have ev := density.2 (1/4-q) (sub_pos.mpr hq)
  rw [sub_sub_cancel] at ev
  exact ev

end Transfer

section Application
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar adelicMeas adelicBorel localMeas localBorel localProper hHaar mixedUnitBorel
variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
  (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
  (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω)
  (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
  (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))

/-- Apply the sequential local conclusion to the original family. The event
uses the central value of its twist. All Hecke coordinates are untwisted. -/
theorem harmonic_main_local_exhaustion
    (H : ℕ → InfinitePlace F → ℕ) (covers : ∀ h : InfinitePlace F → ℕ, (∀ j, 2 ≤ h j) → ∃ n, H n = h)
    (t : ∀ w : FinitePlace F, (harmonicKirillovPlace w (Y₀ w)).D.Ω →
      (harmonicKirillovPlace w (Y₀ w)).D.Ω)
    (N : Ideal (𝓞 F)) (γ : FinitePlace F → Bool)
    (e : FinitePlace F → Option Bool) (d : FinitePlace F → Option ℕ)
    (ρ : ℕ → Finset ι) (tw : ι → ι) (G : ι → ℂ → ℂ)
    (orig : ∀ n i, i ∈ ρ n ↔ harmonicOriginal E (localExponent N) γ e d
      (fun k a => harmonicArchAdmission η (Q a) (H k))
      (fun w a => (D w).label (x w a)) (fun w a => (D w).label (t w (x w a))) n i)
    (R : (InfinitePlace F → ℕ) → Finset ι) (agree : ∀ n, R (H n) = ρ n) :
    let K := fun h : InfinitePlace F → ℕ => ∏ j, 2*(h j:ℝ)
    let positive := fun h : InfinitePlace F → ℕ =>
      (∏ j, (-1:ℝ)^(h j)) * (∏ w ∈ E, labelSign (γ w)) = 1
    (∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
      ∀ T : Finset (FinitePlace F), Disjoint E T →
      let yρ := fun (_ : ℕ) i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
        (harmonicEigen v.val (harmonicKirillovPlace v.val (Y₀ v.val)) (D v.val) (x v.val i))
      let νT := Measure.pi fun v : T => harmonicModel (Ideal.absNorm v.val.maximalIdeal.asIdeal)
      (∀ n, ∀ i ∈ ρ n, ∀ v : T, (yρ n i v).val =
        harmonicEigen v.val (harmonicKirillovPlace v.val (Y₀ v.val)) (D v.val) (x v.val i)) ∧
      harmonicLocalConclusion (fun n => positive (H n)) ρ
        (harmonicFullEvent (K ∘ H) (h₀ ∘ (K ∘ H)) ρ (fun _ i => G (tw i) (1/2))) yρ νT) →
    (∀ h : InfinitePlace F → ℕ, (∀ j, 2 ≤ h j) → ∀ i, i ∈ R h ↔
      harmonicArchAdmission η (Q i) h ∧
      (∀ w, ((D w).label (x w i)).1 = localExponent N w) ∧
      ∀ w ∈ E, harmonicPrescribe γ e d w ((D w).label (t w (x w i))) ((D w).label (x w i))) ∧
    ∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
    ∀ T : Finset (FinitePlace F), Disjoint E T →
    let y := fun i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (harmonicEigen v.val (harmonicKirillovPlace v.val (Y₀ v.val)) (D v.val) (x v.val i))
    let νT := Measure.pi fun v : T => harmonicModel (Ideal.absNorm v.val.maximalIdeal.asIdeal)
    let U := fun h => (R h).filter fun i =>
      centralThreshold (K h) (h₀ (K h)) < ‖G (tw i) (1/2)‖
    (∀ h : InfinitePlace F → ℕ, (∀ j, 2 ≤ h j) → ∀ i ∈ R h, ∀ v : T, (y i v).val =
      harmonicEigen v.val (harmonicKirillovPlace v.val (Y₀ v.val)) (D v.val) (x v.val i)) ∧
    harmonicLocalUniform positive R U y νT := by
  intro K positive seq
  have families : (fun n => R (H n)) = ρ := funext agree
  subst ρ
  constructor
  · intro h ok i
    obtain ⟨n,rfl⟩ := covers h ok
    exact orig n i
  intro h₀ grow T off y νT U
  obtain ⟨coords,conclusion⟩ := seq h₀ grow T off
  refine ⟨?_,harmonic_local_exhaustion H covers positive R U y νT
    (fun h => filter_subset _ _) conclusion⟩
  intro h ok i hi v
  obtain ⟨n,rfl⟩ := covers h ok
  exact coords n i hi v

end Application
end QuadraticTwists.Hilbert.Hecke
