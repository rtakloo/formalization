import HilbertHarmonicKirillovTests
import HilbertHarmonicTotallyRealFamily

/-! §23, v1 lines 5199–5206. Realize both orders of a joint test on the
normalized Kirillov space with a single cutoff chosen before the rule. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
  HarmonicUnitarySystem.nr HarmonicUnitarySystem.ip HarmonicUnitarySystem.cp
  harmonic_pushed_sigma projMeas projBorel localPGLMeas localPGLBorel
  placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 5000
variable {F : Type} [Field F] [NumberField F]

section Local
variable (w : FinitePlace F) (T : HarmonicKirillovData w)
local notation "K" => fieldAt w
local notation "L" => harmonicKirillovPlace w T
local notation "ν" => harmonicPushedHaar w

/-- Conjugation of the local group integral by the given Kirillov equivalence. -/
def harmonicShellProjection (B : SpectralTest (L).D (L).h) : Prop :=
  IsLocallyConstant (fun g : LocalPGL K => B.f g) ∧
  HasCompactSupport (fun g : LocalPGL K => B.f g) ∧
  ∀ (i : T.R.Ω) (z : Lp ℂ 2 ν),
    T.W i (∫ g : LocalPGL K, B.f g • T.R.ρ i g ((T.W i).symm z) ∂localPGLHaar w) =
      (B.A i : ℂ) • (⟪harmonicKirillovShell w,z⟫_ℂ • harmonicKirillovShell w)

theorem harmonic_shell_projection (B : SpectralTest (L).D (L).h) :
    harmonicShellProjection w T B := by
  refine ⟨B.smooth.1,B.smooth.2,?_⟩
  intro i z
  have hh : T.W i ((L).h i) = harmonicKirillovShell w :=
    (T.W i).apply_symm_apply _
  have hp : ⟪harmonicKirillovShell w,z⟫_ℂ = ⟪(L).h i,(T.W i).symm z⟫_ℂ := by
    have h := (T.W i).inner_map_map ((L).h i) ((T.W i).symm z)
    rw [hh,LinearIsometryEquiv.apply_symm_apply] at h
    exact h
  refine (congrArg (T.W i) (B.action i ((T.W i).symm z))).trans ?_
  rw [map_smul,map_smul,hh,hp]

/-- The support of both orders is controlled on both sides of the twist.
The common cutoff may be selected independently of the tolerance and signs. -/
def harmonicTestApplication (A : MixedFamily w L) (t : (L).D.Ω → (L).D.Ω) (r : ℕ) : Prop :=
  ‖harmonicKirillovShell w‖ = 1 ∧
  ((harmonicKirillovShell w : K → ℂ) =ᵐ[ν] unitIndicator w) ∧
  Function.Involutive t ∧
  (∀ R : ℕ, 2 ≤ R → ∃ C : SpectralTest (L).D (L).h,
    harmonicShellProjection w T C ∧
    (∀ i, C.A i = if (A.label i).1 ≤ R then 1 else 0) ∧
    (2*r ≤ R → ∀ i, C.A (t i) = C.A i)) ∧
  ∀ c : ℕ, ∃ C : SpectralTest (L).D (L).h, harmonicShellProjection w T C ∧
    (∀ i, C.A i = if (A.label i).1 ≤ max 2 (c+2*r) then 1 else 0) ∧
    ∀ J : JointLabel → Prop, (∀ p, J p → p.1.1 = c ∨ p.2.1 = c) →
    ∀ δ : ℝ, 0 < δ → ∃ B U : SpectralTest (L).D (L).h,
      harmonicShellProjection w T B ∧ harmonicShellProjection w T U ∧
      ∀ i, (0 ≤ B.A i ∧ B.A i ≤ 1) ∧ (0 ≤ U.A i ∧ U.A i ≤ 1) ∧
        |B.A i - (if J (A.label i,A.label (t i)) then 1 else 0)| < δ ∧
        |U.A i - (if J (A.label (t i),A.label i) then 1 else 0)| < δ ∧
        |U.A i - B.A (t i)| < δ ∧
        (B.A i ≠ 0 ∨ U.A i ≠ 0 → C.A i = 1 ∧ C.A (t i) = 1)

theorem harmonic_test_application (A : MixedFamily w L) (t : (L).D.Ω → (L).D.Ω)
    (r : ℕ) (data : harmonicRelativeInput w L A t r) :
    harmonicTestApplication w T A t r := by
  obtain ⟨χ,sq,sep,hc,exh,fell,irr,bls,act⟩ := data
  obtain ⟨u,_,inv,_,uniq,cap,_,tests⟩ :=
    harmonic_relative_tests w L A χ sq sep hc exh fell irr r bls
  have same : u = t := by
    funext i
    obtain ⟨V,h⟩ := act i
    exact uniq i _ V h
  subst u
  have bound (i) : (A.label (t i)).1 ≤ max (A.label i).1 (2*r) := by
    obtain ⟨V,h⟩ := act i
    exact bls i _ V h
  refine ⟨harmonic_kirillov_shell_norm w,indicatorConstLp_coeFn,inv,?_,?_⟩
  · intro R hR
    obtain ⟨C,hC⟩ := cap R hR
    refine ⟨C,harmonic_shell_projection w T C,hC,?_⟩
    intro hr i
    have eq : (A.label (t i)).1 ≤ R ↔ (A.label i).1 ≤ R := by
      constructor
      · intro hi
        have h := (bound (t i)).trans (max_le hi hr)
        rw [inv i] at h
        exact h
      exact fun hi => (bound i).trans (max_le hi hr)
    simp only [hC,eq]
  intro c
  obtain ⟨C,hC⟩ := cap (max 2 (c+2*r)) (le_max_left _ _)
  refine ⟨C,harmonic_shell_projection w T C,hC,?_⟩
  intro J fixed δ hδ
  let J' : JointLabel → Prop := fun p => J (p.2,p.1)
  have fixed' : ∀ p, J' p → p.1.1 = c ∨ p.2.1 = c :=
    fun p h => (fixed (p.2,p.1) h).symm
  obtain ⟨B,hB⟩ := extract_spectral_test (L).D A.label (L).h t
    ((tests c J fixed).1 (δ/2) (half_pos hδ))
  obtain ⟨U,hU⟩ := extract_spectral_test (L).D A.label (L).h t
    ((tests c J' fixed').1 (δ/2) (half_pos hδ))
  refine ⟨B,U,harmonic_shell_projection w T B,harmonic_shell_projection w T U,?_⟩
  intro i
  have rev : |U.A i - (if J (A.label (t i),A.label i) then 1 else 0)| < δ/2 :=
    (hU i).2.2.1
  refine ⟨⟨(hB i).1,(hB i).2.1⟩,⟨(hU i).1,(hU i).2.1⟩,
    ((hB i).2.2.1).trans (half_lt_self hδ),rev.trans (half_lt_self hδ),?_,?_⟩
  · have fwd := (hB (t i)).2.2.1
    unfold twistPair at fwd
    rw [inv i] at fwd
    rw [abs_sub_comm] at fwd
    exact (abs_sub_le (U.A i) (if J (A.label (t i),A.label i) then 1 else 0)
      (B.A (t i))).trans_lt ((add_lt_add rev fwd).trans_eq (add_halves δ))
  intro hn
  have joint := hn.elim (hB i).2.2.2 (hU i).2.2.2
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp joint
  exact ⟨(hC i).trans (if_pos (mem_labels.mp h₁)),
    (hC (t i)).trans (if_pos (mem_labels.mp h₂))⟩

local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "u₀" => harmonicInverseUniformizer w

/-- Build the family and local determinant twist from the newvector inputs.
Only the positive-depth conductor estimate needs to be supplied. -/
theorem harmonic_newvector_test_application
    (label : (L).D.Ω → LocalLabel) (irr : ∀ i, harmonicHilbertIrred (L).D i)
    (v : ∀ i, (L).D.X i) (a : (L).D.Ω → ℤ → ℂ)
    (base : ∀ i, ∀ n : ℤ, ∀ᵐ y ∂ν, ‖y‖ = q ^ (-n) → T.W i (v i) y = a i n)
    (neg : ∀ i, ∀ n < 0, a i n = 0)
    (unram : ∀ i, (label i).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      ∀ n : ℕ, a i n = satakeValue q α β n)
    (special : ∀ i, (label i).1 = 1 → ∃ δ : ℂ, δ^2 = 1 ∧
      ∀ n : ℕ, a i n = (δ / (q:ℂ)) ^ n)
    (deep : ∀ i, 2 ≤ (label i).1 → ∀ n : ℤ, a i n = if n = 0 then 1 else 0)
    (fix : ∀ i m, levelRep w (label i).1 m →
      (L).D.ρ i (realizedRep w (ambientKirillov w (L).D (L).ψ (L).P (L).h (L).H) (ambientRealization w (L).D (L).ψ (L).P (L).h (L).H) m) (v i) = v i)
    (eig : ∀ i, (L).D.ρ i (frickeAt w (ambientKirillov w (L).D (L).ψ (L).P (L).h (L).H) (ambientRealization w (L).D (L).ψ (L).P (L).h (L).H) (u₀).val (u₀).ne_zero (label i).1) (v i) =
      (labelSign (label i).2:ℂ) • v i)
    (finite : ∀ r i, FiniteDimensional ℂ (invariantSpace (L).D (harmonicDualLevel w L r) i))
    (dim : ∀ r i, Module.finrank ℂ (invariantSpace (L).D (harmonicDualLevel w L r) i) =
      r+1-(label i).1)
    (sep : ∀ σ π, ∀ U : (L).D.X σ ≃ₗᵢ[ℂ] (L).D.X π,
      (∀ g z, (L).D.ρ π g (U z) = U ((L).D.ρ σ g z)) → σ = π)
    (exh : harmonicExhaustiveTemperedDual w L)
    (fell : ∀ σ, harmonicFell (L).D σ) :
    ∃ A : MixedFamily w L, A.label = label ∧
      (∀ i, oldVector (A.family.table i).table 0 = v i) ∧
      ∀ (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1), Continuous χ →
      (∀ m : ℕ, 0 < m → (∀ u, adjointRayUnit w m u → χ u = 1) →
        (∃ u, adjointRayUnit w (m-1) u ∧ χ u = -1) →
        ∀ σ π, ∀ U : (L).D.X σ ≃ₗᵢ[ℂ] (L).D.X π,
          (∀ g z, (L).D.ρ π (originalEquiv w L g) (U z) =
            harmonicLocalDet χ sq g • U ((L).D.ρ σ (originalEquiv w L g) z)) →
          (label π).1 ≤ max (label σ).1 (2*m)) →
      let r := harmonicCharacterConductor w χ
      IsLeast {m : ℕ | ∀ u, adjointRayUnit w m u → χ u = 1} r ∧
      ∃ (t : (L).D.Ω → (L).D.Ω) (V : ∀ σ, (L).D.X σ ≃ₗᵢ[ℂ] (L).D.X (t σ)),
        (∀ σ g z, (L).D.ρ (t σ) (originalEquiv w L g) (V σ z) =
          harmonicLocalDet χ sq g • V σ ((L).D.ρ σ (originalEquiv w L g) z)) ∧
        harmonicTestApplication w T A t r := by
  obtain ⟨A,_,labels,_,vectors,_,_,_,_,_,tw⟩ :=
    harmonic_kirillov_tests w T label irr v a base neg unram special deep fix eig finite dim
      sep exh fell
  refine ⟨A,labels,vectors,?_⟩
  intro χ sq cont bls
  obtain ⟨least,t,V,_,data,inter,_⟩ := tw χ sq cont bls
  exact ⟨least,t,V,inter,harmonic_test_application w T A t _ data⟩

end Local

section Global
variable [IsTotallyReal F]
attribute [local instance] mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F)) (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
local notation "Y" => AdeleRing (𝓞 F) F

/-- Specialization to the actual family and twist of harmonic_main_bounded. -/
theorem harmonic_main_test_application
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    : ∀ w, harmonicTestApplication w (Y₀ w) (D w) (t w) (r w) := by
  have data := harmonic_character_relative E Y₀ D t r hr χ hs fc V inter sep exh fell irr bls
  exact fun w => harmonic_test_application w (Y₀ w) (D w) (t w) (r w) (data w)

end Global
end QuadraticTwists.Hilbert.Hecke
