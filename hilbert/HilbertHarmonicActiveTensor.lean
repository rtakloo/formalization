import HilbertHarmonicGrowingCap
import HilbertAdjointEndpointTensor

/-! §§28–29, lines 6687–6694, 6731–6748. Extract the actual continuous
unit vectors and Fourier coefficients on active rows. Use the same
representatives for the norm and the selected Whittaker model. -/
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
attribute [local instance] trace_product_haar trace_product_right
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    {ι : Type}

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))

include cover v axis ha in
theorem harmonic_active_tensor (D : ∀ w hw, MixedFamily w (L w hw))
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (b : ι → Finset P → ℝ) (adm : ι → Prop)
    (shell : harmonicCapShell E L η ξ s h hh component α Lfin b adm) :
    ∃ φ : ι → TraceQuotient F → ℂ, ∀ i, adm i →
      (∀ w (hw : w ∈ E), (L w hw).B.A (component w hw i) ≠ 0) →
      Continuous (φ i) ∧
      TTSelectedWhittaker E L (fun w hw => component w hw i) (α i) ξ s (φ i) h (Lfin i) ∧
      (∫ z in leftDomain Γ, ‖φ i (leftProjection Γ z)‖^2 ∂η₀) = 1 ∧
      b i E = ‖ttLineCoefficient E L ξ s (φ i)‖^2 ∧
      ttLineCoefficient E L ξ s (φ i) ≠ 0 := by
  obtain ⟨p,A,vol,supp,occ,irr,cusp,inc,M,pow,reg,law,low,exh,models,coef⟩ := shell
  obtain ⟨reps,vectors,_⟩ := harmonic_packet_shell E L η v cover ξ s axis ha
    h hh component α Lfin p p A vol supp (fun _ _ => Iff.rfl) irr cusp inc M pow reg law low exh models
  let bad := fun w => (mixed_prime_mem E w).mpr
  let vec := M.shellIn A reg bad low
  let ev := evaluation (KLFixed η cusp (wwLevelIdeal E A.R)) reps
  refine ⟨fun i z => ev z (vec i),?_⟩
  intro i had active
  have hi : i ∈ p := (occ i).mpr ⟨had,fun w =>
    (harmonic_cap_dim E L D A w _).1.mpr (supp w _ (active w.val w.property))⟩
  refine ⟨evaluation_cont (KLFixed η cusp (wwLevelIdeal E A.R)) reps (vec i), (vectors i hi).1,
    adjoint_selected_packet_unit E L M A reg bad low reps i hi,
    coef reps i hi ?_,(vectors i hi).2.1⟩
  exact Finset.prod_ne_zero_iff.mpr fun w hw => by rw [dif_pos hw]; exact active w hw

include cover v axis ha in
/-- The base representatives and their good parameters are chosen on the
whole carrier before the enlarged deletion set. At either endpoint the
completed law can now be tested on the actual tensors, while the real laws
use the previously chosen coefficient system, with no phase constraint. -/
theorem harmonic_active_endpoints (D : ∀ w hw, MixedFamily w (L w hw))
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (ρ : ι → Finset P → ℂ) (adm : ι → Prop)
    (shell : harmonicCapShell E L η ξ s h hh component α Lfin (fun i T => ‖ρ i T‖^2) adm)
    (Y : Finset ι) (had : ∀ i ∈ Y, adm i)
    (active : ∀ i ∈ Y, ∀ w (hw : w ∈ E), (L w hw).B.A (component w hw i) ≠ 0)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] (κ : ℝ) (hk : 0 < κ)
    (m : V → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w) :
    let n := fun j => 2*h j-1
    0 < adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ ∧
    ∃ (φ : ι → TraceQuotient F → ℂ)
      (G : Y → ∀ w : P, w ∉ E → AdjointGoodData w)
      (W : Y → ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : Y → V → RealPGL → ℂ),
      (∀ i : Y, Continuous (φ i) ∧
        (∫ z in leftDomain Γ, ‖φ i (leftProjection Γ z)‖^2 ∂η₀) = 1 ∧
        ‖ρ i E‖^2 = ‖ttLineCoefficient E L ξ s (φ i)‖^2 ∧
        (∀ w hw, (G i w hw).α = α i w) ∧
        adjointEndpointFactors E L (fun w hw => component w hw i) ξ s (φ i) n
          (α i) (W i) (R i)) ∧
      ∀ (U : Finset P) (sub : E ⊆ U)
        (M : ∀ w ∈ U, TracePlace w (mixedTraceChar w) (dF w))
        (_ : ∀ w hw, MixedFamily w (M w hw))
        (x : ∀ w (hw : w ∈ U), ι → (M w hw).D.Ω)
        (L' : ι → ℂ → ℂ) (adm' : ι → Prop),
        harmonicCapShell U M η ξ s h hh x α L' (fun i T => ‖ρ i T‖^2) adm' →
        (∀ i ∈ Y, adm' i) →
        (∀ i ∈ Y, ∀ w (hw : w ∈ U), (M w hw).B.A (x w hw i) ≠ 0) →
        ∃ χ : ι → TraceQuotient F → ℂ, ∀ i : Y,
          Continuous (χ i) ∧
          (∫ z in leftDomain Γ, ‖χ i (leftProjection Γ z)‖^2 ∂η₀) = 1 ∧
          ‖ρ i U‖^2 = ‖ttLineCoefficient U M ξ s (χ i)‖^2 ∧
          ∃ (W' : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R' : V → RealPGL → ℂ),
          adjointEndpointFactors U M (fun w hw => x w hw i) ξ s (χ i) n (α i) W' R' ∧
          ∀ (v₀ v₁ : V) (J : ℂ) (a : P → ℂ),
          (adjointEndpointCompleted E E L (G i) ξ s (φ i) n η₁ κ m μ v₀ J a (W i) (R i) ∧
           adjointEndpointCompleted E U M (G i) ξ s (χ i) n η₁ κ m μ v₁ J a W' R' ↔
           (∀ w ∈ E, a w ≠ 0) ∧ (J.re : ℂ) = J ∧ J.re ≠ 0 ∧ ρ i E ≠ 0 ∧ ρ i U ≠ 0 ∧
           adjointEndpointRealLaw E E L (fun w hw => component w hw i) (G i) n
             η₀ η₁ κ (Finset.Subset.refl E) J (ρ i E) ∧
           adjointEndpointRealLaw E U M (fun w hw => x w hw i) (G i) n
             η₀ η₁ κ sub J (ρ i U)) := by
  intro n
  have eh : (fun j => (n j+1)/2) = h := by
    funext j
    dsimp [n]
    have := hh j
    omega
  obtain ⟨φ,base⟩ := harmonic_active_tensor E L η v cover ξ s axis ha D h hh component α
    Lfin (fun i T => ‖ρ i T‖^2) adm shell
  have row (i : Y) := base i (had i i.property) (active i i.property)
  have pair (i : Y) := (adjoint_selected_endpoints E ξ s (φ i) n η₀ η₁ κ m μ L
    (fun w hw => component w hw i) (α i) (Lfin i) (by rw [eh]; exact (row i).2.1)
    (row i).2.2.1 hk hm hμ).2
  choose G W R hg using pair
  refine ⟨adjoint_mv_constant_pos η₀ η₁ (adjoint_complete_two F).1 hk,φ,G,W,R,?_,?_⟩
  · exact fun i => ⟨(row i).1,(row i).2.2.1,(row i).2.2.2.1,(hg i).1,(hg i).2.1⟩
  intro U sub M D' x L' adm' shell' had' active'
  obtain ⟨χ,large⟩ := harmonic_active_tensor U M η v (fun w hw => sub (cover w hw))
    ξ s axis ha D' h hh x α L' (fun i T => ‖ρ i T‖^2) adm' shell'
  refine ⟨χ,?_⟩
  intro i
  obtain ⟨cont,sel,unit,eq,_⟩ := large i (had' i i.property) (active' i i.property)
  obtain ⟨W',R',fac,both⟩ := (hg i).2.2 U sub M (fun w hw => x w hw i) (α i) (L' i)
    (χ i) (fun _ _ => rfl) (by rw [eh]; exact sel) unit
  exact ⟨cont,unit,eq,W',R',fac,fun v₀ v₁ J a =>
    both v₀ v₁ J a (ρ i E) (ρ i U) (row i).2.2.2.1 eq⟩

end QuadraticTwists.Hilbert.Hecke
