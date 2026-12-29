import HilbertHarmonicCarrierPatch

/-! §§28–29, lines 6687–6694 and 6731–6748. Keep the packet summands
through the finite and real realizations of harmonic_base_realization.
The unit representatives witnessing the endpoint comparison come
from the original indexed summands, with the chosen scalar norms. -/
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
set_option maxHeartbeats 4500000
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
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
attribute [local instance] projMeas projBorel

variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (x : ∀ w, ι → (N w).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (D₀ : ∀ w, MixedFamily w (N w)) (hh₀ : ∀ k j, 2 ≤ H k j)
    (adm₀ : ℕ → ι → Prop) (L₀ : ℕ → ι → ℂ → ℂ)

variable (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (a : ℕ → ι → Finset (FinitePlace F) → ℂ)
    (chosen : ∀ k i U, (∃ z, harmonicCoefficientAt η ξ s N x H α₀ W block k i U z) →
      harmonicCoefficientAt η ξ s N x H α₀ W block k i U (a k i U))

include v cover axis ha sep chosen in
theorem harmonic_indexed_vector (B₀ : ∀ w, SpectralTest (N w).D (N w).h) (k : ℕ)
    (raw : harmonicBaseRaw E η ξ N x H α₀ W block D₀ hh₀ adm₀ L₀ (fun w _ => B₀ w) k) :
    ∃ φ : ι → TraceQuotient F → ℂ, ∀ i,
      (adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
      (∀ w : E, (B₀ w.val).A (x w i) ≠ 0) →
      ∃ (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
      harmonicCarrierVector η ξ s N x H α₀ a E B₀ k i (L₀ k) (φ i) Z R ∧
      ∃ f : block k i, ⇑f.val =ᵐ[Ω] φ i := by
  let occ := fun i => harmonicCoefficientAt η ξ s N x H α₀ W block k i E
  let B := fun w (_ : w ∈ E) => B₀ w
  let T := fun w hw => { N w with B := B w hw }
  obtain ⟨p,A,vol,support,mem,irr,J,Q,hq,iq,simple,witness,total,M,powers,regular,law,
    low,exhaust,data,tail,lc,arch,incl⟩ := raw
  have domain : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
  let h := H k
  let α := α₀ k
  let Lfin := L₀ k
  let component := fun w (_ : w ∈ E) => x w
  let vec := M.shellIn (W:=W k) (ν:=η) A regular (fun w => (mixed_prime_mem E w).mpr) low
  have inc := total.trans (tt_cusp_total η ξ s axis Q hq iq simple witness domain)
  have models :
    (∀ i ∈ p, ∃ (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
      (∀ w : P, TTPlaceRealization η (fun g => (ttFiniteInsert w g,1))
        (fun b => localClass (axisUnit b)) (mixedTraceChar w) (vec i).val (W w)) ∧
      (∀ j : V, TTPlaceRealization η (fun g : RealPGL => (1,Pi.mulSingle j g))
        (fun b : ℝ => localClass (axisUnit b)) charOne (vec i).val (R j)) ∧
      (∀ w (hw : w ∈ E) (y : (fieldAt w)ˣ) g,
        W w (localClass (mellinUnit y) * g) = whittakerAt w (T w hw) (component w hw i)
          ((T w hw).D.ρ (component w hw i) (originalEquiv w (T w hw) g)
            ((T w hw).h (component w hw i))) y.val) ∧
      (∀ w ∉ E, ‖(α i w:ℂ)‖ = 1) ∧
      (∀ w ∉ E, MixedSphericalTable w (W w) (α i w)) ∧
      (∀ j y hy, R j (mellinDiag y hy) = lowestWhittaker (h j) y) ∧
      (∀ j g θ, R j (g * realClass (klRotation θ)) =
        Complex.exp (θ * Complex.I) ^ (2*h j) * R j g) ∧
      Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) := by
    intro i hi
    let t : p := ⟨i,hi⟩
    have real (j : V) : ∃ R : RealPGL → ℂ, TTPlaceRealization η (fun g => (1,Pi.mulSingle j g))
        (fun b : ℝ => localClass (axisUnit b)) charOne (vec i).val R ∧
        (∀ y hy, R (mellinDiag y hy) = lowestWhittaker (h j) y) ∧
        (∀ g θ, R (g * realClass (klRotation θ)) = Complex.exp (θ*Complex.I)^(2*h j) * R g) := by
      obtain ⟨Z,_,_,_,_,_,_,_,σ,e,T₀,ht,he,eq,syn,rep,uniq⟩ := arch t j
      unfold vec
      rw [M.shellIn_val (W:=W k) (ν:=η) A regular (fun w => (mixed_prime_mem E w).mpr) low i hi]
      exact tt_real_packet_insert E T η (h:=h) M regular t j σ e T₀ ht he eq syn rep uniq
    choose R hR using real
    have smooth : (vec i).val ∈ C := by
      obtain ⟨Z,_,_,_,e,_,j,hj,_⟩ := (hR v).1
      rw [← hj]
      exact (j e).property
    obtain ⟨unit,hf,ray⟩ := data i hi
    obtain ⟨W,fin,hm,tables⟩ := tt_finite_packet η E T cover v ξ s axis domain α M regular t
      powers A inc low unit smooth (tail i hi) (lc i hi)
    exact ⟨W,R,fin,fun j => (hR j).1,hm,unit,tables,fun j => (hR j).2.1,
      fun j => (hR j).2.2,hf,ray⟩
  let Y := KLFixed η (W k) (wwLevelIdeal E A.R)
  let coeff := fun (rep : ContinuousReps Y) i =>
    ttLineCoefficient E (fun w _ => N w) ξ s (fun t => evaluation Y rep t (vec i))
  have realize (rep : ContinuousReps Y) (i) (hi : i ∈ p)
      (nz : (∏ w ∈ E, if hw : w ∈ E then (B w hw).A (x w i) else 1) ≠ 0) :
      occ i (coeff rep i) :=
    ⟨B,p,M,A,regular,low,rep,exhaust,incl,hi,nz,vec i,rfl,rfl⟩
  obtain ⟨rep,sel,_⟩ := harmonic_packet_shell E T η v cover ξ s axis ha h (hh₀ k)
      component α Lfin p p A vol support (fun _ _ => Iff.rfl) irr (W k) inc M powers
      regular law low exhaust models
  let φ := fun i t => evaluation Y rep t (vec i)
  refine ⟨φ,?_⟩
  intro i had active
  let D : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
    ⟨(D₀ w).label,(D₀ w).x,(D₀ w).family,(D₀ w).unram⟩
  have hi : i ∈ p := (mem i).mpr ⟨had,fun w =>
    (harmonic_cap_dim E T D A w _).1.mpr (support w _ (active w))⟩
  have inside : (vec i).val ∈ block k i := by
    unfold vec
    rw [M.shellIn_val (W:=W k) (ν:=η) A regular (fun w => (mixed_prime_mem E w).mpr) low i hi]
    exact incl ⟨i,hi⟩ (fun w => ⟨_,A.shell_mem i hi w⟩)
  have ho : occ i (coeff rep i) := realize rep i hi (Finset.prod_ne_zero_iff.mpr fun w hw => by
    rw [dif_pos hw]
    exact active ⟨w,hw⟩)
  have eq := harmonic_coefficient_unique η ξ s N x H α₀ W block sep (chosen k i E ⟨_,ho⟩) ho
  have ht := (sel i hi).1
  choose ν hν mass using fun w : P => mixed_local_haar_exists w
  letI : ∀ w, (ν w).IsHaarMeasure := hν
  obtain ⟨g,hg⟩ := adjoint_selected_base E T (fun w hw => component w hw i) ξ s (φ i)
    h (α i) (Lfin i) ht ν mass
  obtain ⟨Z,R,fac,prof,spec,tab,_⟩ := adjoint_selected_tensor E E T (fun w hw => component w hw i)
    g ξ s (φ i) h (α i) (Lfin i) (Finset.Subset.refl _) hg ht
  refine ⟨Z,R,⟨evaluation_cont Y rep (vec i),ht,
    adjoint_selected_packet_unit E T M A regular (fun w => (mixed_prime_mem E w).mpr)
      low rep i hi,eq,fac,?_,spec,?_⟩,⟨(vec i).val,inside⟩,evaluation_ae Y rep (vec i)⟩
  · intro j y hy
    have hj : (2 * H k j - 1 + 1) / 2 = H k j := by have := hh₀ k j; omega
    rw [prof,hj]
  intro w hw
  have hw' := tab w hw
  rw [hg] at hw'
  exact hw'

variable (l r : FinitePlace F → ℕ) (tw : ι → ι) (s₀ : ℕ → Finset ι)
    (bound : adjointCarrierBound E l r adm₀ (fun w i => (D₀ w).label (x w i)) tw s₀)
local notation "carrier" => fun k => Finset.image tw (s₀ k)

include v cover axis ha sep chosen bound in
/-- The same conductor tests activate the original summands at both
endpoints. Neither the good models nor the completed law are inputs.
The enlarged weight threshold is allowed to depend on the cutoff. -/
theorem harmonic_indexed_endpoints (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (base : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x H α₀ W block D₀ hh₀ adm₀ L₀ B k)
    (large : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x H α₀ W block D₀ hh₀ adm₀ (L₁ R) B k) :
    ∃ B : ∀ w, SpectralTest (N w).D (N w).h,
      (∀ w σ, (B w).A σ = if ((D₀ w).label σ).1 ≤ max 2 (l w + 2*r w) then 1 else 0) ∧
      (∀ᶠ k in atTop, ∃ φ : ι → TraceQuotient F → ℂ, ∀ i ∈ carrier k,
        ∃ (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
        harmonicCarrierVector η ξ s N x H α₀ a E B k i (L₀ k) (φ i) Z R ∧
        ∃ f : block k i, ⇑f.val =ᵐ[Ω] φ i) ∧
      (∀ᶠ R in atTop, ∀ᶠ k in atTop, ∃ φ : ι → TraceQuotient F → ℂ, ∀ i ∈ carrier k,
        ∃ (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R' : V → RealPGL → ℂ),
        harmonicCarrierVector η ξ s N x H α₀ a (adjointCutoff E R) B k i (L₁ R k) (φ i) Z R' ∧
        ∃ f : block k i, ⇑f.val =ᵐ[Ω] φ i) := by
  choose B test using fun w : P => harmonic_packet_cutoff w (N w) (D₀ w)
    (mixed_trace_exact w) (r w) (l w)
  have step (U : Finset P) (sub : E ⊆ U) (L' : ℕ → ι → ℂ → ℂ) (k : ℕ)
      (raw : harmonicBaseRaw U η ξ N x H α₀ W block D₀ hh₀ adm₀ L' (fun w _ => B w) k) :
      ∃ φ : ι → TraceQuotient F → ℂ, ∀ i ∈ carrier k,
        ∃ (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
        harmonicCarrierVector η ξ s N x H α₀ a U B k i (L' k) (φ i) Z R ∧
        ∃ f : block k i, ⇑f.val =ᵐ[Ω] φ i := by
    obtain ⟨φ,vec⟩ := harmonic_indexed_vector U η v (fun w hw => sub (cover w hw))
      ξ s axis ha N x H α₀ W block D₀ hh₀ adm₀ L' sep a chosen B k raw
    refine ⟨φ,?_⟩
    intro i hi
    obtain ⟨⟨had,hout⟩,hin⟩ := bound k i hi
    refine vec i ⟨had,fun w hw => hout w (fun he => hw (sub he))⟩ ?_
    intro w
    rw [test,if_pos]
    · exact one_ne_zero
    by_cases he : w.val ∈ E
    · exact hin w.val he
    exact (hout w.val he).le.trans (Nat.zero_le _)
  refine ⟨B,test,?_,?_⟩
  · exact (base (fun w _ => B w)).mono (step E (Finset.Subset.refl _) L₀)
  filter_upwards [large] with R hR
  exact (hR (fun w _ => B w)).mono (step _ Finset.subset_union_left (L₁ R))

end QuadraticTwists.Hilbert.Hecke
