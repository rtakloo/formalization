import HilbertHarmonicMainBounded
import HilbertHarmonicIndexedVector
import HilbertTTThreeRows

/-! §24, v1 lines 5455–5472. Simultaneous full-range traces on the exact
support of an arbitrary local test. Choose a common coefficient system
before the test. Keep the KL vector, its continuous representative and
the original geometric remainder for each weight. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
section Raw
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


variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (a : ℕ → ι → Finset (FinitePlace F) → ℂ)
    (B : ∀ w ∈ E, SpectralTest (N w).D (N w).h)

local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "Γ" => MonoidHom.range (diagonalPGL F)
set_option maxRecDepth 5000

/-- All three rows use precisely the active indices. The constant in the
second moment is fixed before the ideal. All costs are uniform in weight. -/
def harmonicTraceRows : Prop :=
  let T := fun w hw => { N w with B := B w hw }
  let κ := idealClassResidue F
  let κ₀ := excludedResidue (removedPrimeIdeals E) κ
  let mass₀ := fun w => if hw : w ∈ E then ∫ y, (B w hw).A y ∂(N w).pl else 1
  let sign₀ := fun w => if hw : w ∈ E then
    ∫ y, (B w hw).A y * labelSign ((D₀ w).label y).2 ∂(N w).pl else 1
  let c := fun i => ∏ w ∈ E, if hw : w ∈ E then (B w hw).A (x w i) else 1
  0 < κ₀ ∧ κ₀ = κ / zetaWW E ∧
  ∃ (U : {ε : ℝ // 0 < ε} → ℝ) (J : ℝ) (D : {ε : ℝ // 0 < ε} → ℝ),
  (∀ ε, 0 ≤ U ε) ∧ (∀ ε, 0 ≤ D ε) ∧
  ∀ k : ℕ,
  let h := H k
  let K := ∏ j, 2 * (h j:ℝ)
  let n := fun j => 2*h j-1
  let plus := (∏ w ∈ E, mass₀ w) + (∏ j, (-1:ℝ)^((n j+1)/2)) * (∏ w ∈ E, sign₀ w)
  let R := ttRegularRemainder E S₀ mixedRealUnitsMeasure (originalTests E mixedTraceChar T)
    ν (absDiscWW F) (zetaWW E) h
  let lam := fun i => harmonicTraceCoeff E (α₀ k i)
  let central := fun i => (L₀ k i (1/2)).re
  let wt := fun i => adjointMass (fun A => ‖a k i A‖^2) (harmonicScale h) E * c i
  ∃ C₀ : ℝ, |C₀| ≤ J ∧
  (∀ ε, ∀ t ∈ awayIdeals S₀ K,
    ‖R t‖ ≤ D ε * K^(-(1:ℝ)/2) * (Ideal.absNorm t:ℝ)^((1:ℝ)/2 + ε.val)) ∧
  ∃ (S : Finset ι) (I : Ideal (𝓞 F)) (φ : ι → TraceQuotient F → ℂ),
  I ≠ 0 ∧ FiniteDimensional ℂ ↥(KLFixed η (W k) I) ∧
  (∀ i, i ∈ S ↔ (adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) ∧ c i ≠ 0) ∧
  (∀ i ∈ S, Continuous (φ i) ∧
    (∃ z ∈ KLFixed η (W k) I, z ∈ block k i ∧ z ∈ harmonicCuspSpace m η ξ s ∧ ⇑z =ᵐ[Ω] φ i) ∧
    (∫ z in leftDomain Γ, ‖φ i (leftProjection Γ z)‖^2 ∂η₀) = 1 ∧
    TTSelectedWhittaker E T (fun w _ => x w i) (α₀ k i) ξ s (φ i) h (L₀ k i) ∧
    ttLineCoefficient E T ξ s (φ i) ≠ 0 ∧
    ‖a k i E‖^2 = ‖ttLineCoefficient E T ξ s (φ i)‖^2 ∧
    (central i : ℂ) = L₀ k i (1/2)) ∧
  ttWWRange E T K (∏ w ∈ E, mass₀ w) S wt lam ∧
  (∀ ε : {x : ℝ // 0 < x}, generalWtHyp S₀ K ε.val (U ε) plus S wt
    (fun _ => 1) central lam) ∧
  ttFullRange E K κ₀ plus C₀ S wt central lam (fun t => (R t).re)

include v cover axis ha in
theorem harmonic_trace_of_raw
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (norm : ∀ k i z, harmonicCoefficientAt η ξ s N x H α₀ W block k i E z →
      ‖a k i E‖^2 = ‖z‖^2)
    (packets : ∀ k, harmonicBaseRaw E η ξ N x H α₀ W block D₀ hh₀ adm₀ L₀ B k) :
    harmonicTraceRows E η ξ s N x H α₀ W block D₀ adm₀ L₀ ν a B := by
  unfold harmonicTraceRows
  intro T κ κ₀ mass₀ sign₀ c
  let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
    ⟨(D₀ w).label,(D₀ w).x,(D₀ w).family,(D₀ w).unram⟩
  haveI := adelic_local F
  obtain ⟨_,ρ₀,μ₀,_,_,_,haar,_,_,hr₀,hm,_⟩ := mixed_haar_exists F
  letI := haar
  letI := mixed_real_units_haar
  have hm' : μ₀ (mixedIdeleStd F) = ∏ _v : InfinitePlace F,
      mixedRealUnitsMeasure (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) := by
    simp only [hm,hr₀,mixed_real_unit_window_mass]
  obtain ⟨⟨u,_,hu₀⟩,_⟩ := mixed_axis_domains F

  obtain ⟨hk,he,U,J,_,D,hU,_,hD,rows⟩ :=
    tt_three_rows (ι:=ι) E T η ν mixedRealUnitsMeasure μ₀ mass hm'
      mixed_real_unit_window_mass v u (hu₀ μ₀) cover ξ s axis ha DT
  refine ⟨hk,he,U,J,D,hU,hD,?_⟩
  intro k h K n plus R lam central wt
  obtain ⟨C₀,hC,rem,_,row⟩ := rows h (hh₀ k)
  refine ⟨C₀,hC,rem,?_⟩
  let occ := fun i => harmonicCoefficientAt η ξ s N x H α₀ W block k i E
  have raw := packets k
  obtain ⟨p,A,vol,support,mem,irr,J₀,Q,hq,iq,simple,witness,total,M,powers,regular,law,
    low,exhaust,data,tail,lc,arch,incl⟩ := raw
  have domain : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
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

  letI : FiniteDimensional ℂ ↥(M.fixedSpan A) := harmonic_fixed_finite M A
  have dim : FiniteDimensional ℂ ↥Y := Submodule.finiteDimensional_of_le exhaust
  have trace := row (component:=component) (p:=p) α Lfin (A:=A) vol (M:=M)
    powers regular support law low exhaust dim rep (fun i hi => (sel i hi).1)
  have eq (i) (hi : i ∈ p) (nz : c i ≠ 0) :
      ‖a k i E‖^2 = ‖ttLineCoefficient E T ξ s (φ i)‖^2 :=
    norm k i _ (realize rep i hi nz)
  have adj := trace.2.2.2.2.2.2.2 (1/4) (by norm_num) (by norm_num)
    (fun i A => ‖a k i A‖^2) eq
  let S := p.filter fun i => c i ≠ 0
  have restrict (f : ι → ℝ) (zero : ∀ i, c i = 0 → f i = 0) :
      ∑ i ∈ S, f i = ∑ i ∈ p, f i :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn =>
      zero i (by by_contra hc; exact hn (Finset.mem_filter.mpr ⟨hi,hc⟩))
  refine ⟨S,wwLevelIdeal E A.R,φ,wwLevelIdeal_ne E A.R,dim,?_,?_,?_,?_,?_⟩
  · intro i
    unfold S
    rw [Finset.mem_filter,mem]
    refine ⟨fun h' => ⟨h'.1.1,h'.2⟩,fun h' => ⟨⟨h'.1,?_⟩,h'.2⟩⟩
    intro w
    apply (harmonic_cap_dim E T DT A w _).1.mpr
    apply support
    intro hz
    apply h'.2
    apply Finset.prod_eq_zero w.property
    rw [dif_pos w.property]
    exact hz
  · intro i hs
    obtain ⟨hi,nz⟩ := Finset.mem_filter.mp hs
    have inside : (vec i).val ∈ block k i := by
      unfold vec
      rw [M.shellIn_val (W:=W k) (ν:=η) A regular (fun w => (mixed_prime_mem E w).mpr) low i hi]
      exact incl ⟨i,hi⟩ (fun w => ⟨_,A.shell_mem i hi w⟩)
    have ht := (sel i hi).1
    refine ⟨evaluation_cont Y rep (vec i),
      ⟨(vec i).val,(vec i).property,inside,inc (vec i).property.1,evaluation_ae Y rep (vec i)⟩,
      adjoint_selected_packet_unit E T M A regular (fun w => (mixed_prime_mem E w).mpr)
        low rep i hi,ht,(sel i hi).2.1,eq i hi nz,?_⟩
    apply Complex.conj_eq_iff_re.mp
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      mixed_ray_real E (α i) ht.2.2.1 (Lfin i) ht.1 ht.2.1 (1/2)
  · intro ε hε t ht
    rw [restrict (fun i => wt i * lam i t) (by intro i hi; simp [wt,hi])]
    exact adj.1 ε hε t ht
  · intro ε t ht
    rw [restrict (fun i => wt i * 1 * (lam i t * central i)) (by intro i hi; simp [wt,hi])]
    exact adj.2.2.1 ε t ht
  · intro t ht
    rw [restrict (fun i => wt i * central i ^ 2 * lam i t) (by intro i hi; simp [wt,hi])]
    exact adj.2.2.2.2.1 t ht

end Raw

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
local notation "Y" => AdeleRing (𝓞 F) F

local notation "inc" => (fun (G : ι → ℂ → ℂ) T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i))

local notation "I₂" => Set.Icc (-2:ℝ) 2
set_option maxRecDepth 5000

open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical

local notation "Γ₀" => MonoidHom.range (diagonalPGL F)
local notation "Ω₀" => traceVolume m₀ η
local notation "v₀" => harmonicMonomials (false,0)


theorem harmonic_trace_application
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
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
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w)) :
    let W := fun k => harmonicLevelSum η (n₀ k)
    let occ := harmonicCoefficientAt η ξ s L x H α₀ W (fun _ => Q₀)
    let ν₀ := fun w => harmonicShellReference w (ν w)
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    ∀ T : Finset P, E ⊆ T → ∀ B : ∀ w ∈ T, SpectralTest (L w).D (L w).h,
      harmonicTraceRows T η ξ s L x H α₀ W (fun _ => Q₀) D adm (inc G T) ν₀ a B := by
  intro W occ ν₀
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
  have disks (T : Finset P) (sub : E ⊆ T) (k : ℕ) : harmonicDiskTensors T η Y₀ x H D Q₀ k :=
    (harmonic_block_disk_realization T η Y₀ x H D Q₀ k spec.orth (tensor T sub k)).1
  obtain ⟨a,sel,zero,norm⟩ := harmonic_coefficient_selection η ξ s L x H α₀ W (fun _ => Q₀)
    (fun _ i j h => spec.orth i j (Ne.symm h))
  refine ⟨a,sel,zero,norm,?_⟩
  intro T sub B
  haveI hν : ∀ w, (ν₀ w).IsHaarMeasure := fun w => (harmonic_shell_reference w (ν w)).1
  have mass : ∀ w, ν₀ w (Units.val ⁻¹' unitShell w) = 1 :=
    fun w => (harmonic_shell_reference w (ν w)).2
  refine harmonic_trace_of_raw T η v (fun w hw => sub (cover w hw)) ξ s axis box
    L x H α₀ W (fun _ => Q₀) D hh₀ adm (inc G T) ν₀ a B mass (fun k i => norm k i T) ?_
  intro k
  -- A constant sequence removes the eventual quantifier at this particular
  -- weight. No lower growth bound on the weights enters the trace estimate.
  have raw := (harmonic_disk_shell E η Y₀ x (fun _ => H k) D Q₀ v (fun _ => hh₀ k)
    ξ s axis box G spec (fun _ i hi w => slices w i k hi) (fun _ => analytic k)
    principal ind exh irr bern (fun _ => dim k) (fun _ => model k)
    (fun U hU => Eventually.of_forall fun _ => disks U hU k)).2.1 T sub B
  obtain ⟨_,packet⟩ := raw.exists
  exact packet

end QuadraticTwists.Hilbert.Hecke
