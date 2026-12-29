import HilbertHarmonicGrowingCap
import HilbertHarmonicSignedProducts

/-! §28, 6650–6710. Select a common growing conductor cap by working
with integral norms. The auxiliary admissibility condition is finite
at every index, including the indices before any trace row is valid. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_diagonal_selection {ι α : Type}
    (U : ℕ → Finset α) (mono : Monotone U)
    (level : ℕ → ι → α → ℕ) (base : α → ℕ)
    (Ω : ℕ → Finset ι) (adm : ℕ → ι → Prop)
    (p : ℕ → ℕ → Finset ι) (limit : ℕ → ℕ → ℕ)
    (growth : ∀ n, Tendsto (limit n) atTop atTop)
    (spec : ∀ n, ∀ᶠ k in atTop, ∀ i, i ∈ p n k ↔
      (adm k i ∧ ∀ w ∉ U n, level k i w = 0) ∧ ∀ w : U n, level k i w.val ≤ limit n k) :
    ∃ (cap : ℕ → ℕ) (active : ℕ → ι → Prop), Tendsto cap atTop atTop ∧
      (∀ k i, active k i → adm k i) ∧ (∀ k, ∀ i ∈ Ω k, adm k i → active k i) ∧
      ∀ n, ∃ S : ℕ → Finset ι,
        (∀ k i, i ∈ S k ↔ (active k i ∧ ∀ w, level k i w ≤ max (cap k) (base w)) ∧
          ∀ w ∉ U n, level k i w = 0) ∧
        (∀ᶠ k in atTop, S k ⊆ p n k) ∧
        (∀ᶠ k in atTop, ∀ i ∈ p n k, (∀ w : U n, level k i w.val ≤ cap k) → i ∈ S k) := by
  let Good := fun r k : ℕ => ∀ n ∈ range (r+1),
    max r ((U n).sup base) ≤ limit n k ∧
    ∀ i, i ∈ p n k ↔ (adm k i ∧ ∀ w ∉ U n, level k i w = 0) ∧
      ∀ w : U n, level k i w.val ≤ limit n k
  have each (r : ℕ) : ∀ᶠ k in atTop, Good r k := by
    unfold Good
    exact (eventually_all_finset _).mpr fun n _ =>
      ((growth n).eventually (eventually_ge_atTop _)).and (spec n)
  obtain ⟨cap,hcap,ok⟩ := harmonic_cap_diagonal Good each
  let ambient := fun k => Ω k ∪ p (cap k) k
  let active := fun k i => adm k i ∧ i ∈ ambient k
  refine ⟨cap,active,hcap,fun _ _ h => h.1,fun _ _ h a => ⟨a,mem_union_left _ h⟩,?_⟩
  intro n
  let S := fun k => (ambient k).filter fun i => (active k i ∧
    ∀ w, level k i w ≤ max (cap k) (base w)) ∧ ∀ w ∉ U n, level k i w = 0
  have law (k i) : i ∈ S k ↔ (active k i ∧ ∀ w, level k i w ≤ max (cap k) (base w)) ∧
      ∀ w ∉ U n, level k i w = 0 :=
    mem_filter.trans ⟨fun h => h.2,fun h => ⟨h.1.1.2,h⟩⟩
  refine ⟨S,law,?_,?_⟩
  · filter_upwards [ok,hcap.eventually (eventually_ge_atTop n)] with k hk hn
    obtain ⟨large,row⟩ := hk n (mem_range.mpr (Nat.lt_succ_of_le hn))
    intro i hi
    obtain ⟨⟨a,b⟩,outside⟩ := (law k i).mp hi
    refine (row i).mpr ⟨⟨a.1,outside⟩,fun w => ?_⟩
    exact (b w.val).trans ((max_le_max le_rfl (Finset.le_sup (f:=base) w.property)).trans large)
  filter_upwards [ok,hcap.eventually (eventually_ge_atTop n)] with k hk hn
  obtain ⟨large,row⟩ := hk (cap k) (mem_range.mpr (Nat.lt_succ_self _))
  intro i hi b
  obtain ⟨⟨a,outside⟩,_⟩ :=
    ((hk n (mem_range.mpr (Nat.lt_succ_of_le hn))).2 i).mp hi
  have small (w) : level k i w ≤ cap k := by
    by_cases h : w ∈ U n
    · exact b ⟨w,h⟩
    rw [outside w h]
    exact Nat.zero_le _
  have hit : i ∈ p (cap k) k := (row i).mpr
    ⟨⟨a,fun w hw => outside w (fun h => hw (mono hn h))⟩,
      fun w => (small w.val).trans ((le_max_left _ _).trans large)⟩
  exact (law k i).mpr ⟨⟨⟨a,mem_union_right _ hit⟩,
    fun w => (small w).trans (le_max_left _ _)⟩,outside⟩

variable {F : Type} [Field F] [NumberField F]

theorem harmonic_cutoff_floor (E : Finset (FinitePlace F)) (R : ℝ) (hR : 0 ≤ R) :
    adjointCutoff E R = adjointCutoff E (⌊R⌋₊ : ℝ) := by
  ext w
  simp only [adjointCutoff,mem_union,Set.Finite.mem_toFinset,Set.mem_setOf_eq,adjointQ]
  rw [Nat.cast_le,Nat.le_floor_iff hR]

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
    (D : ∀ w, MixedFamily w (N w)) (component : ∀ w, ℕ → ι → (N w).D.Ω)
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ) (Lfin : ℕ → ℕ → ι → ℂ → ℂ)
    (b : ℕ → ι → Finset (FinitePlace F) → ℝ) (adm : ℕ → ι → Prop)

include mass hm hρ cover v axis ha hu in
theorem harmonic_diagonal_rows (ε : ℝ)
    (phase : ∀ᶠ k in atTop, (∏ j, (-1:ℝ)^((2*h k j-1+1)/2)) = ε)
    (Ω : ℕ → Finset ι) (Z : ℕ → ι → ℂ) (r c : P → ℕ)
    (event : ∀ k, ∀ i ∈ Ω k, adm k i ∧
      (∀ w ∉ E, ((D w).label (component w k i)).1 = 0) ∧
      ∀ w, ((D w).label (component w k i)).1 ≤ max 2 (c w + 2*r w))
    (pos : ∀ k i T, 0 ≤ b k i T)
    (models : ∀ n : ℕ, let U := adjointCutoff E (n:ℝ)
      ∀ B : ∀ w ∈ U, SpectralTest (N w).D (N w).h,
        let T := fun w hw => { N w with B := B w hw }
        ∀ᶠ k in atTop, harmonicCapShell U T η ξ s (h k) (hh k)
          (fun w _ => component w k) (α k) (Lfin n k) (b k)
          (fun i => adm k i ∧ ∀ w ∉ U, ((D w).label (component w k i)).1 = 0))
    (euler : ∀ n : ℕ, let U := adjointCutoff E (n:ℝ)
      ∀ᶠ k in atTop, ∀ i ∈ Ω k, ∃ a d : P → ℂ,
        (∀ w ∈ U, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1) ∧
        Z k i = Lfin n k i (1/2) * ∏ w ∈ U, goodEuler w (a w) (d w) (1/2)) :
    ∃ active : ℕ → ι → Prop, (∀ k i, active k i → adm k i) ∧
      (∀ k, ∀ i ∈ Ω k, active k i) ∧
      ∃ cap : ℕ → ℕ, Tendsto cap atTop atTop ∧ ∀ᶠ R : ℝ in atTop, ∃ S : ℕ → Finset ι,
        (∀ k i, i ∈ S k ↔
          (active k i ∧ ∀ w, ((D w).label (component w k i)).1 ≤
            max (cap k) (max 2 (c w + 2*r w))) ∧
          ∀ w ∉ adjointCutoff E R, ((D w).label (component w k i)).1 = 0) ∧
        harmonicLocalRows N D component (adjointCutoff E R) (idealClassResidue F) ε
          (fun k => ∏ j, 2*(h k j:ℝ)) S Ω
          (fun k i => adjointMass (b k i) (harmonicScale (h k)) (adjointCutoff E R)) Z := by
  let U := fun n : ℕ => adjointCutoff E (n:ℝ)
  let level := fun k i w => ((D w).label (component w k i)).1
  let base := fun w => max 2 (c w + 2*r w)
  let eligible := fun n k i => adm k i ∧ ∀ w ∉ U n, level k i w = 0
  have inc (n) : E ⊆ U n := subset_union_left
  have cov (n) (w : P) (hw : w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F)) :
      w ∈ U n := inc n (cover w hw)
  have mono : Monotone U := by
    intro n l hnl w hw
    by_cases he : w ∈ E
    · exact inc l he
    have hq := ((adjoint_cutoff_mem E (n:ℝ) w).2.mp (mem_sdiff.mpr ⟨hw,he⟩)).2
    exact (mem_sdiff.mp ((adjoint_cutoff_mem E (l:ℝ) w).2.mpr
      ⟨he,hq.trans (by exact_mod_cast hnl)⟩)).1
  choose limit p growth _pos spec reg packets using fun n =>
    harmonic_cap_families (U n) η v (cov n) ξ s axis ha N D component h hh α
      (Lfin n) b (eligible n) (models n)
  obtain ⟨cap,active,hcap,sub,hit,select⟩ := harmonic_diagonal_selection U mono level base
    Ω adm p limit growth spec
  have keep (k i) (hi : i ∈ Ω k) := hit k i hi (event k i hi).1
  refine ⟨active,sub,keep,cap,hcap,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hr
  rw [harmonic_cutoff_floor E R hr]
  let n := ⌊R⌋₊
  obtain ⟨S,law,subset,agree⟩ := select n
  refine ⟨S,law,?_⟩
  have sel (k i) (hi : i ∈ Ω k) : i ∈ S k := by
    obtain ⟨_,outside,bd⟩ := event k i hi
    exact (law k i).mpr ⟨⟨keep k i hi,fun w => (bd w).trans (le_max_right _ _)⟩,
      fun w hw => outside w (fun he => hw (inc n he))⟩
  refine harmonic_packet_rows (U n) η ν ρ μ mass hm hρ v u hu (cov n) ξ s axis ha
    N D component h hh α (Lfin n) b S Ω Z ε phase (fun k i _ => pos k i _) ?_
    base (.of_forall fun k i hi => ⟨sel k i hi,fun w _ => (event k i hi).2.2 w⟩)
    (euler n) ?_
  · filter_upwards [reg n,subset] with k hk hs
    exact fun i hi => (hk i (hs hi)).2.2
  intro B T
  let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
    ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
  obtain ⟨j,hj⟩ := (models n B).exists
  obtain ⟨bound,hbound⟩ := (harmonic_cap_shell (U n) T η v (cov n) ξ s axis ha
    DT (h j) (hh j) (fun w _ => component w j) (α j) (Lfin n j) (b j) (eligible n j) hj).1
  filter_upwards [packets n B,subset,agree,
    hcap.eventually (eventually_ge_atTop (Finset.univ.sup bound))] with k pk hs ha' hk
  refine harmonic_cap_transfer (U n) T η ξ s (h k) (hh k) (fun w _ => component w k)
    (α k) (Lfin n k) (b k) (p n k) (S k) pk ?_
  intro i hi
  exact ⟨fun hip => ha' i hip (fun w =>
    (hbound w _ (hi w)).trans ((Finset.le_sup (f:=bound) (Finset.mem_univ w)).trans hk)),
    fun hS => hs hS⟩

end QuadraticTwists.Hilbert.Hecke
