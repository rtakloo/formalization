import HilbertHarmonicMainBounded
import HilbertHarmonicIndexedRay
import HilbertHarmonicIndexedCount

/-! §29, v1 lines 6770–6789. Select the actual pure tensor on every
enlargement. Its evaluation realizes an occurring coefficient on that
shell and the same squared norm as any other occurrence on the shell.
The completed norm formula on the selected vectors remains external. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
section Single
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 500000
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


set_option maxRecDepth 5000

/-- This representative is the pointwise realization of a packet tensor
with the shell, spherical and lowest factors at their respective places. -/
def harmonicSelectedTensor (B : ∀ w, SpectralTest (N w).D (N w).h)
    (k : ℕ) (i : ι) (φ : TraceQuotient F → ℂ) : Prop :=
  let K := ∏ j, 2 * (H k j:ℝ)
  let n := fun j => 2*H k j-1
  let sat := fun b (q : Places S₀ K) => 2 * (α₀ k b (goodPlace q) : ℂ).re
  let T := fun w (_ : w ∈ E) => { N w with B := B w }
  let component := fun w (_ : w ∈ E) => x w
  ∃ (p : Finset ι) (M : PacketModel E mixedTraceChar T component p
      (fun _ => 0) sat η n H₀) (A : TraceLevels E mixedTraceChar T component p)
    (hi : i ∈ p) (z : harmonicFiniteSmooth η n),
    M.ρ = traceRight m η ∧ M.AllPowers ∧ A.wwLevel.FullSupport ∧
    z.val = M.pure ⟨i,hi⟩ (fun w => (N w.val).h (x w.val i))
      (fun j => (M.good ⟨i,hi⟩ j).v) (fun j => (M.arch ⟨i,hi⟩ j).v) ∧
    z.val ∈ block k i ∧ z.val ∈ KLFixed η (harmonicArchSpace η n) (wwLevelIdeal E A.R) ∧
    φ = ⇑(harmonicRealization η n z) ∧ harmonicArchPoint n φ ∧
    (∀ g ∈ KLLevelSet (wwLevelIdeal E A.R), ∀ y,
      φ (quotientRight (MonoidHom.range (diagonalPGL F)) (g,1) y) = φ y) ∧
    ∀ g, ttConstantTerm ξ φ s g = 0

include v cover axis ha sep chosen in
theorem harmonic_selected_vector (B₀ : ∀ w, SpectralTest (N w).D (N w).h) (k : ℕ)
    (level : W k = harmonicLevelSum η (fun j => 2*H k j-1))
    (raw : harmonicBaseRaw E η ξ N x H α₀ W block D₀ hh₀ adm₀ L₀ (fun w _ => B₀ w) k) :
    ∃ φ : ι → TraceQuotient F → ℂ, ∀ i,
      (adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
      (∀ w : E, (B₀ w.val).A (x w i) ≠ 0) →
      ∃ (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
      let coeff := ttLineCoefficient E (fun w _ => { N w with B := B₀ w }) ξ s (φ i)
      harmonicRayPacket η ξ s N H α₀ x W block a B₀ E k (L₀ k) i (φ i) Z R ∧
      coeff ≠ 0 ∧ harmonicCoefficientAt η ξ s N x H α₀ W block k i E coeff ∧
      harmonicSelectedTensor E η ξ s N x H α₀ block B₀ k i (φ i) := by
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

  have tensor : harmonicSelectedTensor E η ξ s N x H α₀ block B₀ k i (φ i) := by
    let n := fun j => 2*H k j-1
    let I := wwLevelIdeal E A.R
    have hI : I ≠ 0 := wwLevelIdeal_ne E A.R
    have hz : (vec i).val ∈ KLFixed η (harmonicArchSpace η n) I := by
      rw [← harmonic_level_sum_eq η n I hI]
      have hlevel : W k = harmonicLevelSum η n := level
      rw [← hlevel]
      exact (vec i).property
    let z : harmonicFiniteSmooth η n := ⟨(vec i).val,harmonic_level_incl η n I hI hz⟩
    have ae : ⇑z.val =ᵐ[Ω] φ i := evaluation_ae Y rep (vec i)
    have point : φ i = ⇑(harmonicRealization η n z) := Measure.eq_of_ae_eq
      (ae.symm.trans (harmonic_realization_ae η n z)) (evaluation_cont Y rep (vec i))
      (harmonicRealization η n z).continuous
    have hj : 1 < n v + 1 := by
      have := hh₀ k v
      change 1 < 2*H k v-1+1
      omega
    refine ⟨p,M,A,hi,z,regular,powers,support,?_,inside,hz,point,?_⟩
    · exact M.shellIn_val (W:=W k) (ν:=η) A regular (fun w => (mixed_prime_mem E w).mpr) low i hi
    rw [point]
    exact ⟨harmonic_realization_point η n z,(harmonic_realization_level η n I z).mp hz,
      harmonic_realization_cusp ξ axis domain η n v hj z⟩
  refine ⟨Z,R,⟨chosen k i E ⟨_,ho⟩,⟨evaluation_cont Y rep (vec i),ht,
    adjoint_selected_packet_unit E T M A regular (fun w => (mixed_prime_mem E w).mpr)
      low rep i hi,eq,fac,?_,spec,?_⟩,⟨(vec i).val,inside⟩,evaluation_ae Y rep (vec i)⟩,
    (sel i hi).2.1,ho,tensor⟩
  · intro j y hy
    have hj : (2 * H k j - 1 + 1) / 2 = H k j := by have := hh₀ k j; omega
    rw [prof,hj]
  intro w hw
  have hw' := tab w hw
  rw [hg] at hw'
  exact hw'

end Single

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
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 500000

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
local notation "H₀" => Lp ℂ 2 (traceVolume m₀ η)
variable (Z₀ : ι → Type) [∀ i, NormedAddCommGroup (Z₀ i)]
  [∀ i, InnerProductSpace ℂ (Z₀ i)] [∀ i, CompleteSpace (Z₀ i)] [∀ i, Nontrivial (Z₀ i)]
  (π : ∀ i, TraceGroup F → Z₀ i ≃ₗᵢ[ℂ] Z₀ i)
  (e₀ : ∀ i, Z₀ i →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η))
  (A₀ : ℕ → InfinitePlace F → RealPGL → ℓ²(Bool × ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool × ℕ, ℂ))
set_option quotPrecheck false
local notation "Q₀" => (fun i => LinearMap.range (e₀ i).toLinearMap)
local notation "X₀" => (fun i w => (L w).D.X (x w i))
local notation "d₀" => (fun i w => (L w).D.ρ (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y₀ w) (D w) (x w i))
local notation "X₁" => ℓ²(Bool × ℕ, ℂ)
local notation "V₀" => InfinitePlace F
local notation "adm" => (fun k i => harmonicArchAdmission η (Q₀ i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
local notation "inc" => (fun (G : ι → ℂ → ℂ) T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i))

set_option maxRecDepth 5000

open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical

local notation "Γ₀" => MonoidHom.range (diagonalPGL F)
local notation "Ω₀" => traceVolume m₀ η
local notation "v₀" => harmonicMonomials (false,0)


/-- Keep the very same carrier and embeddings as in MainBounded. All finite
enlargements are available, so a cutoff can be chosen after the coefficients. -/
theorem harmonic_selected_shells
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (box : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (J : lp Z₀ 2 ≃ₗᵢ[ℂ] (harmonicCuspSpace m₀ η ξ s))
    (action : ∀ i g (z : Z₀ i),
      traceRight m₀ η g (J (lp.single 2 i z)) = J (lp.single 2 i (π i g z)))
    (coord : ∀ i (z : Z₀ i), (J (lp.single 2 i z) : H₀) = e₀ i z)
    (irred : ∀ i (W : Submodule ℂ (Z₀ i)), W ≠ ⊥ → IsClosed (W : Set (Z₀ i)) →
      (∀ g, ∀ z ∈ W, π i g z ∈ W) → W = ⊤)
    (schur : ∀ i j (T : Z₀ i →L[ℂ] Z₀ j), T ≠ 0 →
      (∀ g z, T (π i g z) = π j g (T z)) →
      ∃ f : Z₀ i ≃ₗᵢ[ℂ] Z₀ j, ∀ g z, f (π i g z) = π j g (f z))
    (separate : ∀ i j (f : Z₀ i ≃ₗᵢ[ℂ] Z₀ j), (∀ g z, f (π i g z) = π j g (f z)) → i = j)
    (haar : ∀ j, η j = degreeHaar)
    (act : ∀ k j, HarmonicMonomialAction (n₀ k j) (A₀ k j))
    (smooth : ∀ k j, harmonicAmbientSmooth (A₀ k j))
    (tensors :
      ∀ k i, adm k i →
      ∃ τ : (∀ w, X₀ i w) → (V₀ → X₁) → Z₀ i,
        (∀ (z y : ∀ w, X₀ i w) (c d : V₀ → X₁), (∀ᶠ w in cofinite, z w = u₀ i w) →
          (∀ᶠ w in cofinite, y w = u₀ i w) →
          ⟪τ z c,τ y d⟫_ℂ = (∏ᶠ w, ⟪z w,y w⟫_ℂ) * ∏ j, ⟪c j,d j⟫_ℂ) ∧
        (∀ (z : ∀ w, X₀ i w) (c : V₀ → X₁) (g : TraceGroup F), (∀ᶠ w in cofinite, z w = u₀ i w) →
          π i g (τ z c) = τ (fun w => d₀ i w (g.1 w) (z w)) (fun j => A₀ k j (g.2 j) (c j))))
    (principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y₀ w)))
    (bern : ∀ w : P, harmonicBernsteinBound w)

    (finite : IsFiniteMeasure Ω₀)
    (bound : ∀ k, ∀ M : Ideal (𝓞 F), M ≠ 0 → ∀ φ : TraceQuotient F → ℂ,
      Continuous φ → MemLp φ 2 Ω₀ → harmonicArchPoint (n₀ k) φ →
      (∀ a ∈ KLLevelSet M, ∀ y, φ (quotientRight Γ₀ (a,1) y) = φ y) →
      (∀ g, ttConstantTerm ξ φ s g = 0) → ∃ C : ℝ, ∀ y, ‖φ y‖ ≤ C)

    (exh : ∀ w ∉ E, harmonicExhaustiveTemperedDual w (L w))
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (G : ι → ℂ → ℂ)
    (analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r c : P → ℕ) (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (ρ : ℕ → Finset ι) (tw : ι → ι)
    (data : ∀ w, harmonicRelativeInput w (L w) (D w) (t w) (r w))
    (hl : ∀ w ∉ E, c w = 0)
    (htw : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (hu : ∀ k i, adm k i → ∀ w ∉ E, ((D w).label (x w (tw i))).1 = ((D w).label (x w i)).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
      (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i) :
    let W := fun k => harmonicLevelSum η (n₀ k)
    let occ := harmonicCoefficientAt η ξ s L x H α₀ W (fun _ => Q₀)
    (∀ (_ : ℕ) i j, j ≠ i → ∀ y ∈ Q₀ i, ∀ z ∈ Q₀ j, ⟪y,z⟫_ℂ = 0) ∧
    adjointCarrierBound E c r adm (fun w i => (D w).label (x w i)) tw ρ ∧
    (∀ U : Finset P, E ⊆ U → ∀ B k,
      harmonicBaseRaw U η ξ L x H α₀ W (fun _ => Q₀) D hh₀ adm (inc G U) B k) ∧
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    ∃ (B : ∀ w, SpectralTest (L w).D (L w).h)
      (φ : Finset P → ℕ → ι → TraceQuotient F → ℂ)
      (Z : Finset P → ℕ → ι → ∀ w : P, LocalPGL (fieldAt w) → ℂ)
      (R : Finset P → ℕ → ι → V₀ → RealPGL → ℂ),
    (∀ w σ, (B w).A σ = if ((D w).label σ).1 ≤ max 2 (c w + 2*r w) then 1 else 0) ∧
    ∀ k, ∀ i ∈ (ρ k).image tw,
    ∃ g : ∀ w : P, w ∉ E → AdjointGoodData w,
    (∀ w hw, (g w hw).α = α₀ k i w) ∧
    ∀ U : Finset P, E ⊆ U →
    let coeff := ttLineCoefficient U (fun w _ => { L w with B := B w }) ξ s (φ U k i)
    harmonicRayPacket η ξ s L H α₀ x W (fun _ => Q₀) a B U k (inc G U k) i
      (φ U k i) (Z U k i) (R U k i) ∧
    coeff ≠ 0 ∧ occ k i U coeff ∧
    harmonicSelectedTensor U η ξ s L x H α₀ (fun _ => Q₀) B k i (φ U k i) := by
  intro W occ
  have vol : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ box axis]
  have component : ∀ i g (z : Z₀ i), traceRight m₀ η g (e₀ i z) = e₀ i (π i g z) := by
    intro i g z
    rw [← coord,action,coord]
  have ht : harmonicAmbientInput E η Y₀ x H D Q₀ Z₀ π e₀ A₀ := by
    intro k i ok
    obtain ⟨τ,pair,equiv⟩ := tensors k i ok
    refine ⟨τ,pair,equiv,?_⟩
    intro T _ off
    let M := wwLevelIdeal T (fun w : ↥T => max 2 ((D w.val).label (x w.val i)).1)
    obtain ⟨hM,fixed⟩ := harmonic_ambient_level η Y₀ x H D Z₀ π e₀ A₀
      k i (component i) (act k) τ equiv T off
    have hol := harmonic_tensor_hol η Y₀ x H D Z₀ π e₀ A₀
      component hh₀ haar act k i τ pair equiv T
    have hj : 1 < n₀ k v + 1 := by
      change 1 < 2 * H k v - 1 + 1
      have := hh₀ k v
      omega
    exact harmonic_level_bounded_rep η (n₀ k) v hj ξ axis vol M hM (bound k M hM) _
      ⟨hol,fun a ha => fixed a ha (fun _ => v₀)⟩
  have ram := harmonic_ambient_ramification E η Y₀ x H D Q₀ Z₀ π e₀ A₀ component act ht
  have dim := harmonic_fixed_dimension η H hh₀ ξ axis box finite bound
  obtain ⟨W₁,ranges,spec⟩ :=
    harmonic_unitary_spectrum m₀ η ξ s Z₀ π J action irred schur separate
  have eq : W₁ = Q₀ := by
    funext i
    apply SetLike.coe_injective
    exact (ranges i).trans (congrArg Set.range (funext (coord i)))
  subst W₁
  obtain ⟨prod,model,_⟩ :=
    harmonic_ambient_disk E η Y₀ x H D Q₀ Z₀ π e₀ A₀ ξ s J action coord ranges
      hh₀ haar act smooth ht
  have tensor (T : Finset P) (sub : E ⊆ T) (k i) (hi : adm k i)
      (off : ∀ w ∉ T, ((D w).label (x w i)).1 = 0) :=
    harmonic_product_disk T η Y₀ x H D Q₀ k i (prod T sub k i hi off)
  have slices := (harmonic_block_slices E η Y₀ x H D Q₀ ram tensor).1

  have disks (U : Finset P) (sub : E ⊆ U) (k : ℕ) : harmonicDiskTensors U η Y₀ x H D Q₀ k :=
    (harmonic_block_disk_realization U η Y₀ x H D Q₀ k spec.orth (tensor U sub k)).1
  have raw (U : Finset P) (sub : E ⊆ U)
      (B : ∀ w ∈ U, SpectralTest (L w).D (L w).h) (k : ℕ) :
      harmonicBaseRaw U η ξ L x H α₀ W (fun _ => Q₀) D hh₀ adm (inc G U) B k := by
    -- The disk-shell theorem applied to a constant weight supplies a packet
    -- at this index without a growth assumption.
    have rows := (harmonic_disk_shell E η Y₀ x (fun _ => H k) D Q₀ v (fun _ => hh₀ k)
      ξ s axis box G spec (fun _ i hi w => slices w i k hi) (fun _ => analytic k)
      principal ind exh irr bern (fun _ => dim k) (fun _ => model k)
      (fun T hT => Eventually.of_forall fun _ => disks T hT k)).2.1 U sub B
    obtain ⟨_,packet⟩ := rows.exists
    exact packet
  have sepBlock : ∀ (_ : ℕ) i j, j ≠ i → ∀ y ∈ Q₀ i, ∀ z ∈ Q₀ j, ⟪y,z⟫_ℂ = 0 :=
    fun _ i j h => spec.orth i j (Ne.symm h)
  have hp := fun k i hi w => congrArg (D w).label (classes k i hi w)
  obtain ⟨cap,hit,_⟩ := harmonic_indexed_carrier L D x E t r c γ e d adm ρ tw
    data hl htw hw hp hu original
  obtain ⟨a,sel,zero,norm⟩ := harmonic_coefficient_selection η ξ s L x H α₀ W (fun _ => Q₀)
    sepBlock
  choose B test using fun w : P => harmonic_packet_cutoff w (L w) (D w)
    (mixed_trace_exact w) (r w) (c w)
  have ready (U : Finset P) (k : ℕ) (i : ι) (sub : E ⊆ U) (hi : i ∈ (ρ k).image tw) :
      ∃ (φ : TraceQuotient F → ℂ) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
        (R : V₀ → RealPGL → ℂ),
      let coeff := ttLineCoefficient U (fun w _ => { L w with B := B w }) ξ s φ
      harmonicRayPacket η ξ s L H α₀ x W (fun _ => Q₀) a B U k (inc G U k) i φ Z R ∧
      coeff ≠ 0 ∧ occ k i U coeff ∧
      harmonicSelectedTensor U η ξ s L x H α₀ (fun _ => Q₀) B k i φ := by
    obtain ⟨φ,vec⟩ := harmonic_selected_vector U η v (fun w hw => sub (cover w hw))
      ξ s axis box L x H α₀ W (fun _ => Q₀) D hh₀ adm (inc G U) sepBlock a sel B k rfl
      (raw U sub (fun w _ => B w) k)
    obtain ⟨had,hout,hin⟩ := hit k i hi
    refine ⟨φ i,vec i ⟨had,fun w hw => hout w (fun he => hw (sub he))⟩ ?_⟩
    intro w
    rw [test,if_pos (hin w.val)]
    exact one_ne_zero
  choose! φ Z R packet using ready
  refine ⟨sepBlock,cap,raw,a,sel,zero,norm,B,φ,Z,R,test,?_⟩
  intro k i hi
  choose ν hν mass using fun w : P => mixed_local_haar_exists w
  letI : ∀ w, (ν w).IsHaarMeasure := hν
  have base := (packet E k i (Finset.Subset.refl _) hi).1
  obtain ⟨g,agree⟩ := adjoint_selected_base E (fun w _ => { L w with B := B w })
    (fun w _ => x w i) ξ s (φ E k i) (H k) (α₀ k i) (inc G E k i)
    base.2.1.2.1 ν mass
  exact ⟨g,agree,fun U sub => packet U k i sub hi⟩

end QuadraticTwists.Hilbert.Hecke
