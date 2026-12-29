import HilbertHarmonicDiagonalCap
import HilbertHarmonicBaseShell

/-! §28, 6650–6710. Shift the initial deletion set to an available
shell. Euler uniqueness identifies its enlargements with deletions
from the full ray on the designated family. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F : Type} [Field F] [NumberField F]

theorem harmonic_cutoff_nested (E : Finset (FinitePlace F)) (t R : ℝ) :
    adjointCutoff (adjointCutoff E t) R = adjointCutoff E (max t R) := by
  ext w
  simp only [adjointCutoff,mem_union,Set.Finite.mem_toFinset,Set.mem_setOf_eq,
    le_max_iff,or_assoc]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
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
    {ι : Type}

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
    (x : ∀ w, ι → (N w).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (D₀ : ∀ w, MixedFamily w (N w)) (hh₀ : ∀ k j, 2 ≤ H k j)
    (adm₀ : ℕ → ι → Prop) (L₀ : ℕ → ι → ℂ → ℂ)

attribute [local instance] projMeas projBorel

include mass hm hρ cover v axis ha hu in
theorem harmonic_raw_diagonal_rows
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (base : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x H α₀ W block D₀ hh₀ adm₀ L₀ B k)
    (large : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x H α₀ W block D₀ hh₀ adm₀ (L₁ R) B k)
    (ε : ℝ)
    (phase : ∀ᶠ k in atTop, (∏ j, (-1:ℝ)^((2*H k j-1+1)/2)) = ε)
    (Ω : ℕ → Finset ι) (Z : ℕ → ι → ℂ) (r c : P → ℕ)
    (event : ∀ k, ∀ i ∈ Ω k, adm₀ k i ∧
      (∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) ∧
      ∀ w, ((D₀ w).label (x w i)).1 ≤ max 2 (c w + 2*r w))
    (fullRay : ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∃ (M : ℂ → ℂ) (a d : P → ℂ),
      Differentiable ℂ M ∧ harmonicFullRay a d M ∧ Z k i = M (1/2) ∧
      (∀ w ∉ E, a w + d w = (α₀ k i w:ℂ)+(α₀ k i w:ℂ)⁻¹ ∧ a w * d w = 1) ∧
      (∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1)) :
    let occ := harmonicCoefficientAt η ξ s N x H α₀ W block
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    ∃ active : ℕ → ι → Prop, (∀ k i, active k i → adm₀ k i) ∧
      (∀ k, ∀ i ∈ Ω k, active k i) ∧
      ∃ cap : ℕ → ℕ, Tendsto cap atTop atTop ∧ ∀ᶠ R : ℝ in atTop, ∃ S : ℕ → Finset ι,
        (∀ k i, i ∈ S k ↔
          (active k i ∧ ∀ w, ((D₀ w).label (x w i)).1 ≤
            max (cap k) (max 2 (c w + 2*r w))) ∧
          ∀ w ∉ adjointCutoff E R, ((D₀ w).label (x w i)).1 = 0) ∧
        harmonicLocalRows N D₀ (fun w _ => x w) (adjointCutoff E R) (idealClassResidue F) ε
          (fun k => ∏ j, 2*(H k j:ℝ)) S Ω
          (fun k i => adjointMass (fun U => ‖a k i U‖^2) (harmonicScale (H k)) (adjointCutoff E R)) Z := by
  intro occ
  obtain ⟨a,sel,zero,eq,models,baseShell,_⟩ := harmonic_joint_shells E η v cover ξ s axis ha
    N x H α₀ W block D₀ hh₀ adm₀ L₀ sep L₁ base large
  refine ⟨a,sel,zero,eq,?_⟩
  let b := fun k i U => ‖a k i U‖^2
  let eligible := fun (U : Finset P) k i =>
    adm₀ k i ∧ ∀ w ∉ U, ((D₀ w).label (x w i)).1 = 0
  let bound := fun w => max 2 (c w + 2*r w)
  have cov (U : Finset P) (inc : E ⊆ U) (w : P)
      (hw : w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F)) : w ∈ U := inc (cover w hw)
  have rays (U : Finset P) (inc : E ⊆ U) (L : ℕ → ι → ℂ → ℂ)
      (shell : ∀ B : ∀ w ∈ U, SpectralTest (N w).D (N w).h,
        let T := fun w hw => { N w with B := B w hw }
        ∀ᶠ k in atTop, harmonicCapShell U T η ξ s (H k) (hh₀ k)
          (fun w _ => x w) (α₀ k) (L k) (b k) (eligible U k)) :
      ∀ᶠ k in atTop, ∀ i ∈ Ω k, Differentiable ℂ (L k i) ∧
        MixedEulerRay U (α₀ k i) (L k i) ∧ ∀ w ∉ U, ‖(α₀ k i w:ℂ)‖ = 1 := by
    obtain ⟨R,S,grow,_,spec,reg,_⟩ := harmonic_cap_families U η v (cov U inc) ξ s axis ha
      N D₀ (fun w _ => x w) H hh₀ α₀ L b (eligible U) shell
    filter_upwards [spec,reg,grow.eventually (eventually_ge_atTop (U.sup bound))] with k hs hr hk
    intro i hi
    obtain ⟨had,outside,bd⟩ := event k i hi
    exact hr i ((hs i).mpr ⟨⟨had,fun w hw => outside w (fun he => hw (inc he))⟩,
      fun w => (bd w.val).trans ((Finset.le_sup (f:=bound) w.property).trans hk)⟩)
  have unit := (rays E (Finset.Subset.refl E) L₀ baseShell).mono
    (fun _ hk i hi => (hk i hi).2.2)
  obtain ⟨J,hJ⟩ := harmonic_incomplete_family E Ω α₀ Z unit fullRay
  obtain ⟨t,ht⟩ := eventually_atTop.1 models
  let G := adjointCutoff E t
  have inc : E ⊆ G := subset_union_left
  let L := fun n : ℕ => L₁ (max t (n:ℝ))
  have shells (n : ℕ) : let U := adjointCutoff G (n:ℝ)
      ∀ B : ∀ w ∈ U, SpectralTest (N w).D (N w).h,
        let T := fun w hw => { N w with B := B w hw }
        ∀ᶠ k in atTop, harmonicCapShell U T η ξ s (H k) (hh₀ k)
          (fun w _ => x w) (α₀ k) (L n k) (b k) (eligible U k) := by
    unfold G
    rw [harmonic_cutoff_nested]
    exact ht _ (le_max_left _ _)
  have deletion (n : ℕ) : let U := adjointCutoff G (n:ℝ)
      ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∃ a d : P → ℂ,
        (∀ w ∈ U, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1) ∧
        Z k i = L n k i (1/2) * ∏ w ∈ U, goodEuler w (a w) (d w) (1/2) := by
    intro U
    have sub : E ⊆ U := inc.trans subset_union_left
    filter_upwards [hJ,rays U sub (L n) (shells n)] with k hj hr
    intro i hi
    have p := (hj i hi U sub).1
    have q := hr i hi
    rw [← mixed_ray_unique U (α₀ k i) p.1 q.1 p.2.1 q.2.1]
    exact (hj i hi U sub).2.1
  obtain ⟨active,sub,hit,cap,grow,rows⟩ := harmonic_diagonal_rows G η ν ρ μ mass hm hρ v u hu
    (cov G inc) ξ s axis ha N D₀ (fun w _ => x w) H hh₀ α₀ L b adm₀ ε phase Ω Z r c
    (fun k i hi => ⟨(event k i hi).1,fun w hw => (event k i hi).2.1 w
      (fun he => hw (inc he)),(event k i hi).2.2⟩)
    (fun _ _ _ => sq_nonneg _) shells deletion
  refine ⟨active,sub,hit,cap,grow,?_⟩
  filter_upwards [rows,eventually_ge_atTop t] with R hR hr
  unfold G at hR
  rw [harmonic_cutoff_nested,max_eq_right hr] at hR
  exact hR

end QuadraticTwists.Hilbert.Hecke
