import HilbertHarmonicTotallyRealClasses
import HilbertHarmonicJointIndex
import HilbertHarmonicIndexedVanishing

/-! §22 lines 5040–5056. Exact level, image and negative central sign
over totally real fields, before any density or lifting hypotheses. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped ContDiff
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "S₀" => mixedPrimeSet E
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))

attribute [local instance] adelicMeas adelicBorel mixedUnitBorel
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "L" => (fun w i => MixedFamily.label (D₀ w) (x w i))

variable (t : ∀ w, (harmonicKirillovPlace w (Y w)).D.Ω → (harmonicKirillovPlace w (Y w)).D.Ω)
    (r : FinitePlace F → ℕ) (N : Ideal (𝓞 F)) (γ : FinitePlace F → Bool)
    (e : FinitePlace F → Option Bool) (d : FinitePlace F → Option ℕ)
local notation "T₀" => (fun w i => MixedFamily.label (D₀ w) (t w (x w i)))
local notation "c₀" => localExponent N
local notation "Δ" => (NumberField.discr F : ℝ)
set_option quotPrecheck false
local notation "q₀" => (fun w : FinitePlace F => Ideal.absNorm w.maximalIdeal.asIdeal)
local notation "k₀" => (fun k j => 2 * H k j)
local notation "phase" => (fun k => (∏ j, Complex.I ^ (2 * H k j)) *
  ∏ w ∈ E, (labelSign (γ w) : ℂ))

theorem harmonic_totally_real_root (k : ℕ) (i : ι)
    (hi : harmonicSelected E c₀ γ e d adm L T₀ k i) :
    0 < harmonicStandardConductor Δ q₀ (fun w => L w i) ∧
    harmonicStandardRoot (k₀ k) (fun w => L w i) = phase k ∧
    ∀ Z : ℂ → ℂ, harmonicStandardFE Δ q₀ (k₀ k) (fun w => L w i) Z →
      (∀ j, 2 ≤ H k j) → phase k = -1 → Z (1/2) = 0 := by
  have ha (v) : admissibleLabel (L v i) :=
    family_admissible v (M₀ v).D (M₀ v).ψ (M₀ v).P (M₀ v).h (M₀ v).H
      (D₀ v).label (D₀ v).x (D₀ v).family (x v i)
  have hΔ : Δ ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero F
  have hq (v : P) : 0 < q₀ v :=
    zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  obtain ⟨pos,sign⟩ := harmonic_indexed_root E c₀ γ e d adm L T₀ Δ q₀ k₀ hΔ hq k i ha hi
  refine ⟨pos,sign,?_⟩
  intro Z fe hk neg
  exact central_sign_vanishing (k₀ k) (fun j => by have := hk j; dsimp; omega)
    _ pos Z _ (sign.trans neg) fe

local notation "Y₀" => AdeleRing (𝓞 F) F

theorem harmonic_totally_real_index_vanishing
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (spec : HarmonicSpectrum (traceRight m η) (harmonicCuspSpace m η ξ s) Q)
    (ram : ∀ k i, adm k i → {w | (L w i).1 ≠ 0}.Finite)
    (prod : ∀ U : Finset P, E ⊆ U → ∀ k i, adm k i →
      (∀ w ∉ U, (L w i).1 = 0) → harmonicProductDisk U η Y x H D₀ Q k i)
    (model : ∀ k j, harmonicDiskModel (η j) (n₀ k j))
    (dim : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (n₀ k)) J))
    (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (data : ∀ w ∈ E, harmonicRelativeInput w (M₀ w) (D₀ w) (t w) (r w))
    (compat : ∀ w ∈ E, ∃ a, ((D₀ w).label a).1 = c₀ w ∧
      harmonicPrescribe γ e d w ((D₀ w).label (t w a)) ((D₀ w).label a))
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (hn : ∀ v ∉ E, r v = 0)
    (fc : ∀ y : Y₀ˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (irr : ∀ v i, harmonicHilbertIrred (M₀ v).D i)
    (U₀ : ∀ v i, (M₀ v).D.X i ≃ₗᵢ[ℂ] (M₀ v).D.X (t v i))
    (inter : ∀ v a (mat : InvertibleAt v) (y : Y₀ˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = mat.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (M₀ v).D.ρ (t v a) ((M₀ v).H.e (projAt v mat)) (U₀ v a z) =
        (χ (y : mellinClass F)).val • U₀ v a ((M₀ v).D.ρ a ((M₀ v).H.e (projAt v mat)) z))
    (sep : ∀ v i b, ∀ T : (M₀ v).D.X i ≃ₗᵢ[ℂ] (M₀ v).D.X b,
      (∀ g z, (M₀ v).D.ρ b g (T z) = T ((M₀ v).D.ρ i g z)) → i = b) :
    ∃ (tw : ι → ι) (f : TraceQuotient F → ℂ) (U : H₀ ≃ₗᵢ[ℂ] H₀)
        (s₀ ρ : ℕ → Finset ι),
      Function.Involutive tw ∧ (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y) ∧
      (∀ y : Y₀ˣ, f (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ k i, adm k i ↔ adm k (tw i)) ∧
      (∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i)) ∧
      (∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ w, (L w i).1 = c₀ w) ∧
      (∀ k i, i ∈ ρ k ↔ i ∈ s₀ k ∧
        ∀ w ∈ E, harmonicPrescribe γ e d w (L w (tw i)) (L w i)) ∧
      (∀ k i, i ∈ (ρ k).image tw ↔ harmonicSelected E c₀ γ e d adm L T₀ k i) ∧
      (∀ k, ((ρ k).image tw).card = (ρ k).card) ∧
      ∀ k, ∀ i ∈ ρ k, harmonicStandardRoot (k₀ k) (fun w => L w (tw i)) = phase k ∧
        ∀ Z : ℂ → ℂ, harmonicStandardFE Δ q₀ (k₀ k) (fun w => L w (tw i)) Z →
          (∀ j, 2 ≤ H k j) → phase k = -1 → Z (1/2) = 0 := by
  have out (w : P) (hw : w ∉ E) : c₀ w = 0 := by
    by_contra h
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp h))
  obtain ⟨slices,_,_,_,s₀,ρ,base,src,_⟩ :=
    harmonic_joint_index E η Y x H D₀ Q t r c₀ γ e d ξ s spec ram prod model dim out data compat
  obtain ⟨tw,f,U,_,_,inv,_,mem,mul,diag,_,_,_,_,classes,weight,labels,away⟩ :=
    harmonic_totally_real_classes η Q ξ s spec χ hs E r hn fc M₀ D₀ t irr U₀ inter x H slices sep
  have changeIndex (k i) := (src k i).trans
    (harmonic_index_change E c₀ γ e d adm L T₀ out tw inv weight labels
      (fun j a ha w hw => (away j a ha w hw).1) k i)
  refine ⟨tw,f,U,s₀,ρ,inv,mem,mul,diag,weight,classes,base,?_,?_,
    fun _ => card_image_of_injective _ inv.injective,?_⟩
  · intro k i
    rw [src,base]
    constructor
    · rintro ⟨hi,lev,rule⟩
      exact ⟨⟨hi,lev⟩,fun w hw => by rw [labels k i hi w]; exact rule w hw⟩
    rintro ⟨⟨hi,lev⟩,rule⟩
    exact ⟨hi,lev,fun w hw => by rw [← labels k i hi w]; exact rule w hw⟩
  · intro k i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (changeIndex k j).mp hj
    intro h
    exact mem_image.mpr ⟨tw i,(changeIndex k _).mpr (by rwa [inv i]),inv i⟩
  intro k i hi
  exact (harmonic_totally_real_root E η Y x H D₀ Q t N γ e d k (tw i)
    ((changeIndex k i).mp hi)).2

end QuadraticTwists.Hilbert.Hecke
