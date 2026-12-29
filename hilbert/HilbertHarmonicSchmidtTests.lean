import HilbertHarmonicSchmidtTables
import HilbertHarmonicSampledDual
import HilbertHarmonicCharacterConductor

/-! §23, lines 5199–5206 and 5303–5316. One mixed family for every
quadratic twist of the given dual, built from the original vectors.
The conductor bound for ramified characters is Booker–Lee–Strömbergsson,
Lemma 1.4 (1.1). The newform inputs are Schmidt Theorem 1.2.1(ii),
§2.4 and Theorem 3.2.2. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "S" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "u₀" => harmonicInverseUniformizer w


theorem harmonic_schmidt_least (label : L.D.Ω → LocalLabel)
    (finite : ∀ r i, FiniteDimensional ℂ (invariantSpace L.D (harmonicDualLevel w L r) i))
    (dim : ∀ r i, Module.finrank ℂ (invariantSpace L.D (harmonicDualLevel w L r) i) =
      r+1-(label i).1) (i : L.D.Ω) :
    IsLeast {r : ℕ | Nontrivial (invariantSpace L.D (harmonicDualLevel w L r) i)}
      (label i).1 := by
  have h (r : ℕ) : Nontrivial (invariantSpace L.D (harmonicDualLevel w L r) i) ↔
      (label i).1 ≤ r := by
    letI := finite r i
    rw [← Module.finrank_pos_iff (R := ℂ),dim]
    omega
  exact ⟨(h _).mpr le_rfl,fun r hr => (h r).mp hr⟩

theorem harmonic_schmidt_tests
    (label : L.D.Ω → LocalLabel) (irr : ∀ i, harmonicHilbertIrred L.D i)
    (v : ∀ i, L.D.X i) (a : L.D.Ω → ℤ → ℂ)
    (base : ∀ i, ∀ n : ℤ, ∀ᵐ y ∂L.P.ν, ‖y‖ = q ^ (-n) → L.P.W i (v i) y = a i n)
    (neg : ∀ i, ∀ n < 0, a i n = 0)
    (unram : ∀ i, (label i).1 = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      ∀ n : ℕ, a i n = satakeValue q α β n)
    (special : ∀ i, (label i).1 = 1 → ∃ δ : ℂ, δ^2 = 1 ∧
      ∀ n : ℕ, a i n = (δ / (q:ℂ)) ^ n)
    (deep : ∀ i, 2 ≤ (label i).1 → ∀ n : ℤ, a i n = if n = 0 then 1 else 0)
    (fix : ∀ i m, levelRep w (label i).1 m →
      L.D.ρ i (realizedRep w M S m) (v i) = v i)
    (eig : ∀ i, L.D.ρ i (frickeAt w M S (u₀).val (u₀).ne_zero (label i).1) (v i) =
      (labelSign (label i).2:ℂ) • v i)
    (finite : ∀ r i, FiniteDimensional ℂ (invariantSpace L.D (harmonicDualLevel w L r) i))
    (dim : ∀ r i, Module.finrank ℂ (invariantSpace L.D (harmonicDualLevel w L r) i) =
      r+1-(label i).1)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g z, L.D.ρ π g (U z) = U (L.D.ρ σ g z)) → σ = π)
    (exh : harmonicExhaustiveTemperedDual w L)
    (fell : ∀ σ, harmonicFell L.D σ) :
    ∃ A : MixedFamily w L, A.label = label ∧ A.family.a = (u₀).val ∧
      (∀ i, oldVector (A.family.table i).table 0 = v i) ∧
      (∀ i j, oldVector (A.family.table i).table j = harmonicNewShift w L i (v i) j) ∧
      (∀ i, (A.family.table i).table.b = a i 1) ∧
      (∀ i, |A.x i| ≤ satakeRadius q) ∧ (∀ i, (label i).1 ≠ 0 → A.x i = 0) ∧
      (∀ i, IsLeast {r : ℕ | Nontrivial (invariantSpace L.D (harmonicDualLevel w L r) i)}
        (label i).1) ∧
      ∀ (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1), Continuous χ →
      (∀ m : ℕ, 0 < m → (∀ u, adjointRayUnit w m u → χ u = 1) →
        (∃ u, adjointRayUnit w (m-1) u ∧ χ u = -1) →
        ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
          (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
            harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) →
          (label π).1 ≤ max (label σ).1 (2*m)) →
      let r := harmonicCharacterConductor w χ
      IsLeast {m : ℕ | ∀ u, adjointRayUnit w m u → χ u = 1} r ∧
      ∃ (t : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (t σ)),
        Function.Involutive t ∧ harmonicRelativeInput w L A t r ∧
        (∀ σ g z, L.D.ρ (t σ) (originalEquiv w L g) (V σ z) =
          harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) z)) ∧
        (∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
          (∀ g z, L.D.ρ π (originalEquiv w L g) (U z) =
            harmonicLocalDet χ sq g • U (L.D.ρ σ (originalEquiv w L g) z)) → t σ = π) ∧
        (∀ σ, max (label (t σ)).1 (2*r) = max (label σ).1 (2*r)) ∧
        (∀ R : ℕ, 2 ≤ R → ∃ B : SpectralTest L.D L.h,
          ∀ σ, B.A σ = if (label σ).1 ≤ R then 1 else 0) ∧
        (∀ R : ℕ, L.pl {σ | (label σ).1 ≤ R} < ⊤) ∧
        ∀ c : ℕ, ∃ B : SpectralTest L.D L.h,
          (∀ σ, B.A σ = if (label σ).1 ≤ max 2 (c + 2*r) then 1 else 0) ∧
          ∀ J : JointLabel → Prop, (∀ p, J p → p.1.1 = c ∨ p.2.1 = c) →
            (∀ σ, J (twistPair label t σ) → B.A σ = 1 ∧ B.A (t σ) = 1) ∧
            (∀ δ : ℝ, 0 < δ → localTestConclusion L.D label L.h t r c J δ) ∧
            ((∃ σ, J (twistPair label t σ)) ↔
              0 < L.pl.real {σ | J (twistPair label t σ)}) := by
  obtain ⟨table,fr,common,units,ur,sp,hb,old,_,newvec,_⟩ :=
    harmonic_schmidt_tables w L label irr v a base neg unram special deep fix eig
  obtain ⟨A,ha,uniform,vec,coeff,radius,unused,family⟩ :=
    harmonic_sampled_dual w L label table fr common units ur sp finite dim
  refine ⟨A,ha,uniform,fun i => (vec i 0).trans (newvec i),
    fun i j => (vec i j).trans (old i j),fun i => (coeff i).trans (hb i),
    radius,unused,harmonic_schmidt_least w L label finite dim,?_⟩
  intro χ sq hc bls r
  have least := harmonic_character_le w χ sq hc
  refine ⟨⟨(least r).mp le_rfl,fun m hm => (least m).mpr hm⟩,?_⟩
  obtain ⟨t,V,inv,data,act,unique,cut,fin,tests⟩ :=
    family χ sq sep hc exh fell irr r (harmonic_character_bound w χ sq hc L label bls)
  have pair (σ) := harmonic_character_cutoff w χ sq hc L label bls A ha σ (t σ) (V σ) (act σ)
  refine ⟨t,V,inv,data,act,unique,fun σ => (pair σ).1,cut,fin,fun c => ?_⟩
  obtain ⟨B,hB⟩ := cut (max 2 (c + 2*r)) (le_max_left _ _)
  refine ⟨B,hB,fun J fixed => ⟨?_,tests c J fixed⟩⟩
  intro σ h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((pair σ).2 c (fixed _ h))
  rw [hB,hB,if_pos h₁,if_pos h₂]
  exact ⟨rfl,rfl⟩

end QuadraticTwists.Hilbert.Hecke
