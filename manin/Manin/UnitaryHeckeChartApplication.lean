import Manin.UnitaryHeckeHaarUniform
import Manin.UnitaryHeckeChart

/-! Provisional A173. arXiv:2612.37749v1, §31, lines 7152–7153, 7242–7243,
7254–7269, 7272–7305 and 7322–7351. The local Sobolev inequality is on the
original archimedean chart. The normalized counting identity and the arithmetic
bounds give the chart comparison needed by the uniform Hecke estimate. -/

namespace Manin

open MeasureTheory NumberField Module
open scoped InnerProductSpace

variable {I ι : Type} [Fintype I]

variable {U V K H G : Type} [Group U] [Group V] [Group K] [Group H] [Group G]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K]
  {μU : Measure U} {μV : Measure V} {μK : Measure K}
  [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] [IsProbabilityMeasure μK]

variable [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [BorelSpace U]
  [μU.IsHaarMeasure] [MeasurableMul V] [μV.IsMulLeftInvariant]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [MeasurableMul₂ K] [μK.IsHaarMeasure]

variable {X A ρ J F E₀ E : Type} [MeasurableSpace X] [MeasurableSpace J]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X} [IsProbabilityMeasure μ]

variable {W Z : Type} [Group W] [MeasurableSpace W] [MeasurableSpace Z]
  [Countable Z] [MeasurableSingletonClass Z] {dg : Measure W}

/-- Transfer the local Sobolev inequality from the source chart to its normalized
image. The factor from the chart count is independent of the evaluation point. -/
theorem unitary_hecke_chart_sobolev (D : UnitaryHeckeDerivatives X ρ)
    (smooth : Submodule ℝ (X → ℝ)) (ℓ₀ : ℕ) (Ω : Set W) (π : W → X)
    (hπ : Measurable π) (hD : ∀ j f, f ∈ smooth → D.D j f ∈ smooth)
    (hmeas : ∀ f ∈ smooth, Measurable f) {M B : ℝ} (hM : 1 ≤ M)
    (hsobolev : ∀ f ∈ smooth, |f (π 1)| ≤ B * ∑ j ∈ D.indices ℓ₀,
      unitaryHeckeL2 (dg.restrict Ω) (fun u ↦ D.D j f (π u))) :
    ∀ f ∈ smooth, |f (π 1)| ≤ B * Real.sqrt M * ∑ j ∈ D.indices ℓ₀,
      unitaryHeckeL2 ((ENNReal.ofReal M)⁻¹ • (dg.restrict Ω).map π) (D.D j f) := by
  intro f hf
  have he (j : ρ) : unitaryHeckeL2 (dg.restrict Ω) (fun u ↦ D.D j f (π u)) =
      Real.sqrt M * unitaryHeckeL2 ((ENNReal.ofReal M)⁻¹ • (dg.restrict Ω).map π)
        (D.D j f) := by
    rw [← unitary_hecke_chart_rescale _ hM]
    unfold unitaryHeckeL2
    rw [integral_map_of_stronglyMeasurable hπ
      ((hmeas _ (hD j f hf)).pow_const (2 : ℕ)).stronglyMeasurable]
  refine (hsobolev f hf).trans_eq ?_
  simp_rw [he]
  rw [← Finset.mul_sum, mul_assoc]

/-- The two Hecke estimates for a fixed background. The normalization is chosen
before the local types, measures, factor, prime, mixture and representative.
The class point is the image of the identity under the chart `u ↦ (u g, s)`. -/
theorem unitary_hecke_chart_application_uniform
    (k : Type*) [Field k] [NumberField k] (τ : Type*) [Fintype τ]
    (Γ : Subgroup W) (rep : Γ → Matrix τ τ k) (hrep : Function.Injective rep)
    {N : ℕ} (hN : 0 < N) {B₁ : ℝ} (hB₁ : 1 ≤ B₁)
    (hclear : ∀ γ : Γ, ∀ j l, ∃ y : 𝓞 k, algebraMap (𝓞 k) k y = (N : k) * rep γ j l)
    (factors : I → UnitaryHeckeSpectralFactor ι) (D : UnitaryHeckeDerivatives X ρ)
    (smooth : Submodule ℝ (X → ℝ)) (P : I → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (ℓ₀ : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ j f, f ∈ smooth → D.D j f ∈ smooth)
    (hmeasSmooth : ∀ f ∈ smooth, Measurable f)
    (hsquare : ∀ f ∈ smooth, Integrable (fun y ↦ f y ^ 2) μ)
    (hnest : ∀ n m, n ≤ m → D.indices n ⊆ D.indices m)
    (ν : I → Measure J) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {U V K H G E₀ E F A : Type}
      [Group U] [Group V] [Group K] [Group H] [Group G]
      [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K]
      {μU : Measure U} {μV : Measure V} {μK : Measure K}
      [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] [IsProbabilityMeasure μK]
      [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [BorelSpace U]
      [μU.IsHaarMeasure] [MeasurableMul V] [μV.IsMulLeftInvariant]
      [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
      [MeasurableMul₂ K] [μK.IsHaarMeasure]
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (i : I)
      (_hP : ∀ g ∈ smooth, P i g ∈ smooth)
      (_hproj : ∀ g ∈ smooth, P i (P i g) = P i g)
      (_hDP : ∀ j g, g ∈ smooth → D.D j (P i g) = P i (D.D j g))
      (_hcontract : ∀ g ∈ smooth, BddAbove (Set.range fun y ↦ |g y|) →
        ∀ y, |P i g y| ≤ sSup (Set.range fun z ↦ |g z|))
      (q : ℕ) (_hq : 0 < q) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ))
      (s : Finset A) (w : A → ℝ) (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
      (_hw : ∀ r ∈ s, 0 ≤ w r) (_hs : ∑ r ∈ s, w r = 1)
      (_hmix : ∀ g ∈ smooth, ∀ x, T g x = ∑ r ∈ s, w r * op r g x)
      (_hint : ∀ g ∈ smooth, ∀ r ∈ s, Integrable (fun x ↦ op r g x ^ 2) μ)
      (_hT : ∀ g ∈ smooth, T g ∈ smooth)
      (_hDT : ∀ j g, g ∈ smooth → D.D j (T g) = T (D.D j g))
      (R₀ : H →* E₀ ≃ₗᵢ[ℝ] E₀) (R : G →* E ≃ₗᵢ[ℝ] E)
      (cover : G →* H) (L : E₀ →ₗᵢ[ℝ] E) (classVector : (X → ℝ) → E₀)
      (_hisometry : ∀ g ∈ smooth, ‖classVector g‖ = unitaryHeckeL2 μ g)
      (c : A → UnitaryHeckeSplitLocal U V K H G cover q)
      (_hfix : ∀ g ∈ smooth, ∀ r ∈ s, ∀ j, R₀ ((c r).k j) (classVector g) = classVector g)
      (_hmeas : ∀ g ∈ smooth, ∀ r ∈ s,
        Measurable (unitaryHeckeDoubleCoefficient
          ((c r).toHaar (μU := μU) (μV := μV) (μK := μK)).presentation R₀ (classVector g)))
      (_hadjoint : ∀ g ∈ smooth, ∀ r ∈ s, unitaryHeckeL2 μ (op r g) ^ 2 =
        ∫ z, unitaryHeckeDoubleCoefficient
          ((c r).toHaar (μU := μU) (μV := μV) (μK := μK)).presentation R₀ (classVector g) z
          ∂(μK.prod μK))
      (_hact : ∀ g ∈ smooth, ∀ r ∈ s, ∀ u,
        R ((c r).conj u) (L (classVector g)) = L (R₀ (cover ((c r).conj u)) (classVector g)))
      (pairs : A → (X → ℝ) → U → UnitaryHeckeSlicePair ι J F)
      (_hcenter : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
        ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
          UnitaryHeckeCenteredDisintegration (ν i) (pairs r g u)
            ⟪R ((c r).conj u) (L (classVector g)), L (classVector g)⟫_ℝ)
      (_hcoeff : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
        ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
          UnitaryHeckeCutoffCoefficient (ν i) (factors i) (pairs r g u) q)
      (_hconv : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
        ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
          UnitaryHeckeCutoffConvergence (ν i) (factors i) (pairs r g u))
      (_henergy : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
        ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
          let p := pairs r g u
          let S := ∑ j ∈ D.indices (factors i).order, unitaryHeckeL2 μ (D.D j g)
          UnitaryHeckeAveragedEnergy (ν i) (factors i) p p.left S ∧
            UnitaryHeckeAveragedEnergy (ν i) (factors i) p p.right S)
      (R₁ : ℝ) (_hR₁ : 1 ≤ R₁) (Ω : Set W) (g : W) (π : W → X) (e : X × Z → W)
      (_hΩ : MeasurableSet Ω) (_hπ : Measurable π) (_he : Measurable e)
      (_hchart : dg.restrict Ω = ((μ.prod Measure.count).map e).restrict Ω)
      (_hpoint : ∀ x z, e (x, z) ∈ Ω → π (e (x, z)) = x)
      (_hinj : ∀ x, Set.InjOn (fun z ↦ e (x, z)) {z | e (x, z) ∈ Ω})
      (_hquot : ∀ u ∈ Ω, ∀ v ∈ Ω, π u = π v → g⁻¹ * (u⁻¹ * v) * g ∈ Γ)
      (_hhouse : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ γ : Γ, (γ : W) = g⁻¹ * (u⁻¹ * v) * g →
        ∀ j l, house (rep γ j l) ≤ B₁ * R₁ ^ 2)
      (_hsobolev : ∀ f ∈ smooth, |f (π 1)| ≤ B * ∑ j ∈ D.indices ℓ₀,
        unitaryHeckeL2 (dg.restrict Ω) (fun u ↦ D.D j f (π u))),
      (∀ g ∈ smooth, P i g = 0 → unitaryHeckeL2 μ (T g) ≤
        unitaryHeckeOrbitConstant factors * (q : ℝ) ^ (-(1 : ℝ) / 16) *
          ∑ j ∈ D.indices (unitaryHeckeOrbitOrder factors), unitaryHeckeL2 μ (D.D j g)) ∧
      (∀ f ∈ smooth, (∀ j ∈ D.indices (unitaryHeckeOrbitOrder factors + ℓ₀),
        BddAbove (Set.range fun y ↦ |D.D j f y|)) →
        |T f (π 1) - T (P i f) (π 1)| ≤
          (2 * (B * Real.sqrt M) * unitaryHeckeOrbitConstant factors * (D.indices ℓ₀).card) *
            R₁ ^ (finrank ℚ k * Fintype.card τ ^ 2) * (q : ℝ) ^ (-(1 : ℝ) / 16) *
            unitaryHeckeCNorm D (unitaryHeckeOrbitOrder factors + ℓ₀) f) := by
  obtain ⟨M, hM, hcount⟩ := unitary_hecke_house_chart (μ := μ) (dg := dg) (Z := Z)
    k τ Γ rep hrep hN hB₁ hclear
  refine ⟨M, hM, ?_⟩
  intro U V K H G E₀ E F A _ _ _ _ _ _ _ _ μU μV μK
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    i hP hproj hDP hcontract q hq T s w op hw hs hmix hint hT hDT R₀ R cover L classVector
    hisometry c hfix hmeas hadjoint hact pairs hcenter hcoeff hconv henergy R₁ hR₁ Ω g π e
    hΩ hπ he hchart hpoint hinj hquot hhouse hsobolev
  let d : ℕ := 2 * (finrank ℚ k * Fintype.card τ ^ 2)
  let η := (ENNReal.ofReal M)⁻¹ • (dg.restrict Ω).map π
  have hη : η ≤ ENNReal.ofReal (R₁ ^ (d : ℝ)) • μ :=
    (hcount R₁ hR₁ Ω g π e hΩ hπ he hchart hpoint hinj hquot hhouse).1
  have hlocal := unitary_hecke_chart_sobolev D smooth ℓ₀ Ω π hπ hD hmeasSmooth hM hsobolev
  have hB' := mul_nonneg hB (Real.sqrt_nonneg M)
  obtain ⟨horbit, heval⟩ := unitary_hecke_uniform_of_haar (a := (d : ℝ)) factors D smooth P
    ℓ₀ hB' hD hsquare hnest ν i hP hproj hDP hcontract q hq T s w op hw hs hmix hint hT hDT
    R₀ R cover L classVector hisometry c hfix hmeas hadjoint hact pairs
    hcenter hcoeff hconv henergy
  refine ⟨horbit, fun f hf hbounded ↦ ?_⟩
  have h := heval (π 1) f hf hbounded η R₁ hR₁ hη hlocal
  have hd : (d : ℝ) / 2 = ((finrank ℚ k * Fintype.card τ ^ 2 : ℕ) : ℝ) := by
    rw [show d = 2 * (finrank ℚ k * Fintype.card τ ^ 2) from rfl, Nat.cast_mul, Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by norm_num)]
  rwa [hd, Real.rpow_natCast] at h

/-- Specialization to fixed local groups, measures, representation spaces and class alphabet. -/
theorem unitary_hecke_chart_application
    (k : Type*) [Field k] [NumberField k] (τ : Type*) [Fintype τ]
    (Γ : Subgroup W) (rep : Γ → Matrix τ τ k) (hrep : Function.Injective rep)
    {N : ℕ} (hN : 0 < N) {B₁ : ℝ} (hB₁ : 1 ≤ B₁)
    (hclear : ∀ γ : Γ, ∀ j l, ∃ y : 𝓞 k, algebraMap (𝓞 k) k y = (N : k) * rep γ j l)
    (factors : I → UnitaryHeckeSpectralFactor ι) (D : UnitaryHeckeDerivatives X ρ)
    (smooth : Submodule ℝ (X → ℝ)) (P : I → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (ℓ₀ : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ j f, f ∈ smooth → D.D j f ∈ smooth)
    (hmeasSmooth : ∀ f ∈ smooth, Measurable f)
    (hsquare : ∀ f ∈ smooth, Integrable (fun y ↦ f y ^ 2) μ)
    (hnest : ∀ n m, n ≤ m → D.indices n ⊆ D.indices m)
    (ν : I → Measure J) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (i : I)
      (_hP : ∀ g ∈ smooth, P i g ∈ smooth)
      (_hproj : ∀ g ∈ smooth, P i (P i g) = P i g)
      (_hDP : ∀ j g, g ∈ smooth → D.D j (P i g) = P i (D.D j g))
      (_hcontract : ∀ g ∈ smooth, BddAbove (Set.range fun y ↦ |g y|) →
        ∀ y, |P i g y| ≤ sSup (Set.range fun z ↦ |g z|))
      (q : ℕ) (_hq : 0 < q) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ))
      (s : Finset A) (w : A → ℝ) (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
      (_hw : ∀ r ∈ s, 0 ≤ w r) (_hs : ∑ r ∈ s, w r = 1)
      (_hmix : ∀ g ∈ smooth, ∀ x, T g x = ∑ r ∈ s, w r * op r g x)
      (_hint : ∀ g ∈ smooth, ∀ r ∈ s, Integrable (fun x ↦ op r g x ^ 2) μ)
      (_hT : ∀ g ∈ smooth, T g ∈ smooth)
      (_hDT : ∀ j g, g ∈ smooth → D.D j (T g) = T (D.D j g))
      (R₀ : H →* E₀ ≃ₗᵢ[ℝ] E₀) (R : G →* E ≃ₗᵢ[ℝ] E)
      (cover : G →* H) (L : E₀ →ₗᵢ[ℝ] E) (classVector : (X → ℝ) → E₀)
      (_hisometry : ∀ g ∈ smooth, ‖classVector g‖ = unitaryHeckeL2 μ g)
      (c : A → UnitaryHeckeSplitLocal U V K H G cover q)
      (_hfix : ∀ g ∈ smooth, ∀ r ∈ s, ∀ j, R₀ ((c r).k j) (classVector g) = classVector g)
      (_hmeas : ∀ g ∈ smooth, ∀ r ∈ s,
        Measurable (unitaryHeckeDoubleCoefficient
          ((c r).toHaar (μU := μU) (μV := μV) (μK := μK)).presentation R₀ (classVector g)))
      (_hadjoint : ∀ g ∈ smooth, ∀ r ∈ s, unitaryHeckeL2 μ (op r g) ^ 2 =
        ∫ z, unitaryHeckeDoubleCoefficient
          ((c r).toHaar (μU := μU) (μV := μV) (μK := μK)).presentation R₀ (classVector g) z
          ∂(μK.prod μK))
      (_hact : ∀ g ∈ smooth, ∀ r ∈ s, ∀ u,
        R ((c r).conj u) (L (classVector g)) = L (R₀ (cover ((c r).conj u)) (classVector g)))
      (pairs : A → (X → ℝ) → U → UnitaryHeckeSlicePair ι J F)
      (_hcenter : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
        ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
          UnitaryHeckeCenteredDisintegration (ν i) (pairs r g u)
            ⟪R ((c r).conj u) (L (classVector g)), L (classVector g)⟫_ℝ)
      (_hcoeff : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
        ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
          UnitaryHeckeCutoffCoefficient (ν i) (factors i) (pairs r g u) q)
      (_hconv : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
        ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
          UnitaryHeckeCutoffConvergence (ν i) (factors i) (pairs r g u))
      (_henergy : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
        ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
          let p := pairs r g u
          let S := ∑ j ∈ D.indices (factors i).order, unitaryHeckeL2 μ (D.D j g)
          UnitaryHeckeAveragedEnergy (ν i) (factors i) p p.left S ∧
            UnitaryHeckeAveragedEnergy (ν i) (factors i) p p.right S)
      (R₁ : ℝ) (_hR₁ : 1 ≤ R₁) (Ω : Set W) (g : W) (π : W → X) (e : X × Z → W)
      (_hΩ : MeasurableSet Ω) (_hπ : Measurable π) (_he : Measurable e)
      (_hchart : dg.restrict Ω = ((μ.prod Measure.count).map e).restrict Ω)
      (_hpoint : ∀ x z, e (x, z) ∈ Ω → π (e (x, z)) = x)
      (_hinj : ∀ x, Set.InjOn (fun z ↦ e (x, z)) {z | e (x, z) ∈ Ω})
      (_hquot : ∀ u ∈ Ω, ∀ v ∈ Ω, π u = π v → g⁻¹ * (u⁻¹ * v) * g ∈ Γ)
      (_hhouse : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ γ : Γ, (γ : W) = g⁻¹ * (u⁻¹ * v) * g →
        ∀ j l, house (rep γ j l) ≤ B₁ * R₁ ^ 2)
      (_hsobolev : ∀ f ∈ smooth, |f (π 1)| ≤ B * ∑ j ∈ D.indices ℓ₀,
        unitaryHeckeL2 (dg.restrict Ω) (fun u ↦ D.D j f (π u))),
      (∀ g ∈ smooth, P i g = 0 → unitaryHeckeL2 μ (T g) ≤
        unitaryHeckeOrbitConstant factors * (q : ℝ) ^ (-(1 : ℝ) / 16) *
          ∑ j ∈ D.indices (unitaryHeckeOrbitOrder factors), unitaryHeckeL2 μ (D.D j g)) ∧
      (∀ f ∈ smooth, (∀ j ∈ D.indices (unitaryHeckeOrbitOrder factors + ℓ₀),
        BddAbove (Set.range fun y ↦ |D.D j f y|)) →
        |T f (π 1) - T (P i f) (π 1)| ≤
          (2 * (B * Real.sqrt M) * unitaryHeckeOrbitConstant factors * (D.indices ℓ₀).card) *
            R₁ ^ (finrank ℚ k * Fintype.card τ ^ 2) * (q : ℝ) ^ (-(1 : ℝ) / 16) *
            unitaryHeckeCNorm D (unitaryHeckeOrbitOrder factors + ℓ₀) f) := by
  obtain ⟨M, hM, happly⟩ := unitary_hecke_chart_application_uniform (dg := dg) (Z := Z)
    k τ Γ rep hrep hN hB₁ hclear factors D smooth P ℓ₀ hB hD
    hmeasSmooth hsquare hnest ν
  exact ⟨M, hM, happly (A := A) (μU := μU) (μV := μV) (μK := μK)
    (H := H) (G := G) (E₀ := E₀) (E := E) (F := F)⟩

end Manin
