import HilbertAdjointCarrierMajorant
import HilbertHarmonicBaseShell
import HilbertAdjointEndpointNorm

/-! §29, lines 6810–6834. The base conductor test of lines 6819–6820
extends to one system of tests for the whole twist carrier at every
cutoff. A bounded range of real cutoffs sees only finitely many sets,
even though the auxiliary incomplete L-functions can vary. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {ι : Type}
variable {F : Type} [Field F] [NumberField F]
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
attribute [local instance] trace_product_haar
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

/-- A growing window of simultaneous validity for properties of the
deletion *set*. This cannot be applied to data depending separately
on the real parameter. No rate of growth is asserted. -/
theorem adjoint_carrier_window (E : Finset P) (Q : Finset P → ℕ → Prop)
    (large : ∀ᶠ R in atTop, ∀ᶠ k in atTop, Q (adjointCutoff E R) k) :
    ∃ R₀ : ℝ, ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
      ∀ᶠ k in atTop, ∀ R : ℝ, R₀ ≤ R → R ≤ M k → Q (adjointCutoff E R) k := by
  obtain ⟨R₀,h⟩ := eventually_atTop.1 large
  refine ⟨R₀,harmonic_cap_diagonal
    (fun n k => ∀ R : ℝ, R₀ ≤ R → R ≤ n → Q (adjointCutoff E R) k) ?_⟩
  intro n
  let sets := (adjointCutoff E n).powerset.filter
    (fun U => ∃ R : ℝ, R₀ ≤ R ∧ U = adjointCutoff E R)
  have allsets : ∀ᶠ k in atTop, ∀ U ∈ sets, Q U k := by
    refine (eventually_all_finset sets (p := Q)).mpr ?_
    intro U hU
    obtain ⟨R,hR,rfl⟩ := (mem_filter.mp hU).2
    exact h R hR
  filter_upwards [allsets] with k hk
  intro R hR hn
  apply hk
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,R,hR,rfl⟩
  intro w hw
  by_cases he : w ∈ E
  · exact (adjoint_cutoff_mem E n w).1 he
  have hq := ((adjoint_cutoff_mem E R w).2.mp (mem_sdiff.mpr ⟨hw,he⟩)).2
  exact (mem_sdiff.mp ((adjoint_cutoff_mem E n w).2.mpr ⟨he,hq.trans hn⟩)).1

variable [IsTotallyReal F] [Countable F]
variable (E : Finset (FinitePlace F))
    (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (x : ∀ w, ι → (N w).D.Ω)
    (H : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ H k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (adm : ℕ → ι → Prop) (a : ℕ → ι → Finset (FinitePlace F) → ℂ)
local notation "occ" => harmonicCoefficientAt η ξ s N x H α W block

/-- The shell with its active carrier, using the selected coefficient
even for the indices to be removed in zero-density arguments. -/
def adjointCarrierShell (Y : ℕ → Finset ι)
    (B : ∀ w, SpectralTest (N w).D (N w).h)
    (U : Finset P) (k : ℕ) (L : ι → ℂ → ℂ) : Prop :=
  harmonicCapShell U (fun w _ => { N w with B := B w }) η ξ s (H k) (hh k)
    (fun w _ => x w) (α k) L (fun i T => ‖a k i T‖^2)
    (fun i => adm k i ∧ ∀ w ∉ U, ((D w).label (x w i)).1 = 0) ∧
  ∀ i ∈ Y k, (adm k i ∧ ∀ w ∉ U, ((D w).label (x w i)).1 = 0) ∧
    (∀ w ∈ U, (B w).A (x w i) ≠ 0) ∧
    occ k i U (a k i U) ∧ 0 < ‖a k i U‖^2 ∧
    Differentiable ℂ (L i) ∧ MixedEulerRay U (α k i) (L i) ∧
    ∀ w ∉ U, ‖(α k i w : ℂ)‖ = 1

local notation "active" => adjointCarrierShell η ξ s N D x H hh α W block adm a
variable (l r : FinitePlace F → ℕ) (tw : ι → ι) (s₀ : ℕ → Finset ι)
    (bound : adjointCarrierBound E l r adm (fun w i => (D w).label (x w i)) tw s₀)
    (sel : ∀ k i U, (∃ z, harmonicCoefficientAt η ξ s N x H α W block k i U z) → harmonicCoefficientAt η ξ s N x H α W block k i U (a k i U))
    (zero : ∀ k i U, (¬ ∃ z, harmonicCoefficientAt η ξ s N x H α W block k i U z) → a k i U = 0)
local notation "Y" => fun k => Finset.image tw (s₀ k)

include v cover axis ha bound sel zero in
theorem adjoint_carrier_shell (B : ∀ w, SpectralTest (N w).D (N w).h)
    (test : ∀ w σ, (B w).A σ = if ((D w).label σ).1 ≤ max 2 (l w + 2*r w) then 1 else 0)
    (U : Finset P) (inc : E ⊆ U) (k : ℕ) (L : ι → ℂ → ℂ)
    (shell : harmonicCapShell U (fun w _ => { N w with B := B w }) η ξ s (H k) (hh k)
      (fun w _ => x w) (α k) L (fun i T => ‖a k i T‖^2)
      (fun i => adm k i ∧ ∀ w ∉ U, ((D w).label (x w i)).1 = 0)) :
    active Y B U k L := by
  let T := fun w (_ : w ∈ U) => { N w with B := B w }
  let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
    ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
  obtain ⟨_,p,_,hp⟩ := harmonic_cap_shell U T η v (fun w hw => inc (cover w hw))
    ξ s axis ha DT (H k) (hh k) (fun w _ => x w) (α k) L (fun i T => ‖a k i T‖^2)
    (fun i => adm k i ∧ ∀ w ∉ U, ((D w).label (x w i)).1 = 0) shell
  refine ⟨shell,?_⟩
  intro i hi
  obtain ⟨⟨had,hout⟩,hin⟩ := bound k i hi
  have good : adm k i ∧ ∀ w ∉ U, ((D w).label (x w i)).1 = 0 :=
    ⟨had,fun w hw => hout w (fun he => hw (inc he))⟩
  have on (w : P) : (B w).A (x w i) ≠ 0 := by
    rw [test,if_pos]
    · exact one_ne_zero
    by_cases he : w ∈ E
    · exact hin w he
    exact (hout w he).le.trans (Nat.zero_le _)
  have hok := hp i (fun w => on w.val)
  have facts := hok.2 (hok.1.mpr good)
  refine ⟨good,fun w _ => on w,sel k i U ?_,facts⟩
  by_contra no
  have pos : 0 < ‖a k i U‖^2 := facts.1
  simp [zero k i U no] at pos


/- Both endpoints use the same family of local tests. For a fixed
real cutoff the given incomplete L-function is retained. In the
simultaneous window the shell uses a representative of the same
finite deletion set, with the identical selected coefficients. -/
include v cover axis ha bound sel zero in
theorem adjoint_carrier_active
    (L₀ : ℕ → ι → ℂ → ℂ) (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (large : ∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (H k) (hh k)
        (fun w _ => x w) (α k) (L₁ R k) (fun i U => ‖a k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0))
    (base : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (H k) (hh k)
        (fun w _ => x w) (α k) (L₀ k) (fun i U => ‖a k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0)) :
    ∃ B : ∀ w, SpectralTest (N w).D (N w).h,
      (∀ w σ, (B w).A σ = if ((D w).label σ).1 ≤ max 2 (l w + 2*r w) then 1 else 0) ∧
      (∀ᶠ k in atTop, active Y B E k (L₀ k)) ∧
      (∀ᶠ R in atTop, ∀ᶠ k in atTop, active Y B (adjointCutoff E R) k (L₁ R k)) ∧
      ∃ R₀ : ℝ, ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
        ∀ᶠ k in atTop, active Y B E k (L₀ k) ∧
          ∀ R : ℝ, R₀ ≤ R → R ≤ M k → ∃ t : ℝ, adjointCutoff E t = adjointCutoff E R ∧
            active Y B (adjointCutoff E R) k (L₁ t k) := by
  choose B test using fun w : P => harmonic_packet_cutoff w (N w) (D w)
    (mixed_trace_exact w) (r w) (l w)
  have step := adjoint_carrier_shell E η v cover ξ s axis ha N D x H hh α W block
    adm a l r tw s₀ bound sel zero B test
  have small : ∀ᶠ k in atTop, active Y B E k (L₀ k) := by
    filter_upwards [base (fun w _ => B w)] with k hk
    exact step E (Subset.refl _) k (L₀ k) hk
  have big : ∀ᶠ R in atTop, ∀ᶠ k in atTop, active Y B (adjointCutoff E R) k (L₁ R k) := by
    filter_upwards [large] with R hR
    filter_upwards [hR (fun w _ => B w)] with k hk
    exact step _ subset_union_left k (L₁ R k) hk
  let Q := fun U k => ∃ t : ℝ, adjointCutoff E t = U ∧ active Y B U k (L₁ t k)
  have hQ : ∀ᶠ R in atTop, ∀ᶠ k in atTop, Q (adjointCutoff E R) k := by
    filter_upwards [big] with R hR
    filter_upwards [hR] with k hk
    exact ⟨R,rfl,hk⟩
  obtain ⟨R₀,M,lim,whole⟩ := adjoint_carrier_window E Q hQ
  exact ⟨B,test,small,big,R₀,M,lim,small.and whole⟩


local notation "df" => fun w : FinitePlace F => localExponent (differentIdeal ℤ (𝓞 F)) w
local notation "wt" => fun (k : ℕ) (j : InfinitePlace F) => 2*H k j-1

/- With whole-carrier activity the enlarged premise of
adjoint_endpoint_active is equivalent to the norm equation on the
chosen coefficient, without occurrence or test restrictions. This
does not require phase agreement between representatives. -/
omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
theorem adjoint_carrier_endpoint (Z : ℕ → Finset ι)
    (B : ∀ w, SpectralTest (N w).D (N w).h)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (large : ∀ᶠ R in atTop, ∀ᶠ k in atTop, active Z B (adjointCutoff E R) k (L₁ R k))
    (eq : ∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2)
    (g : ℕ → ι → ∀ w : P, w ∉ E → AdjointGoodData w)
    (c : ℝ) (q : V → ℝ) (J : ℕ → ι → ℂ) :
    (∀ᶠ R in atTop, ∀ C : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let U := adjointCutoff E R
      ∀ᶠ k in atTop, ∀ i ∈ Z k, adm k i → (∀ w ∉ U, ((D w).label (x w i)).1 = 0) →
        (∀ w : U, (C w.val w.property).A (x w i) ≠ 0) →
        (∃ z, occ k i U z) → ∃ z, occ k i U z ∧
          adjointEndpointNorm E (g k i) c q (wt k) (J k i) U subset_union_left
            mixedTraceChar df (fun w _ => N w) (fun w _ => x w i) z) ↔
    (∀ᶠ R in atTop, ∀ᶠ k in atTop, ∀ i ∈ Z k,
      let U := adjointCutoff E R
      adjointEndpointNorm E (g k i) c q (wt k) (J k i) U subset_union_left
        mixedTraceChar df (fun w _ => N w) (fun w _ => x w i) (a k i U)) := by
  constructor
  · intro cmp
    filter_upwards [large,cmp] with R sh h
    filter_upwards [sh,h (fun w _ => B w)] with k hk hc
    intro i hi U
    obtain ⟨⟨had,hout⟩,hon,ha',_⟩ := hk.2 i hi
    obtain ⟨z,hz,hn⟩ := hc i hi had hout (fun w => hon w.val w.property) ⟨_,ha'⟩
    unfold adjointEndpointNorm at hn ⊢
    rw [eq k i U z hz]
    exact hn
  intro cmp
  filter_upwards [large,cmp] with R sh h
  intro C U
  filter_upwards [sh,h] with k hk hc
  intro i hi _ _ _ _
  exact ⟨a k i U,(hk.2 i hi).2.2.1,hc i hi⟩

end QuadraticTwists.Hilbert.Hecke
