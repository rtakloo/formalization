import Manin.UnitaryHeckeChartApplication

/-! Provisional A175. arXiv:2612.37749v1, §31, lines 7162–7168, 7176–7185,
7254–7269 and 7342–7358. The regularized cusp indicator has a constant
projection and uniformly bounded derivatives. The chart estimate applies
to this smooth function, and positivity transfers the bound to the indicator. -/

namespace Manin

open MeasureTheory NumberField Module
open scoped InnerProductSpace

variable {X ρ : Type}

/-- A uniform bound for each derivative of the smooth majorant gives the required
bounded ranges and the sum of the corresponding suprema. -/
theorem unitary_hecke_bump_derivatives (D : UnitaryHeckeDerivatives X ρ)
    (n : ℕ) (f : X → ℝ) (x : X) {L : ℝ}
    (hbound : ∀ j ∈ D.indices n, ∀ y, |D.D j f y| ≤ L) :
    (∀ j ∈ D.indices n, BddAbove (Set.range fun y ↦ |D.D j f y|)) ∧
      unitaryHeckeCNorm D n f ≤ (D.indices n).card * L := by
  refine ⟨fun j hj ↦ ⟨L, ?_⟩, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hbound j hj y
  · unfold unitaryHeckeCNorm
    calc
      _ ≤ ∑ _j ∈ D.indices n, L := by
        refine Finset.sum_le_sum fun j hj ↦ csSup_le ⟨_, x, rfl⟩ ?_
        rintro _ ⟨y, rfl⟩
        exact hbound j hj y
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

variable {I ι : Type} [Fintype I]

variable {U V K H G : Type} [Group U] [Group V] [Group K] [Group H] [Group G]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K]
  {μU : Measure U} {μV : Measure V} {μK : Measure K}
  [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] [IsProbabilityMeasure μK]

variable [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [BorelSpace U]
  [μU.IsHaarMeasure] [MeasurableMul V] [μV.IsMulLeftInvariant]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [MeasurableMul₂ K] [μK.IsHaarMeasure]

variable {A J F E₀ E : Type} [MeasurableSpace X] [MeasurableSpace J]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X} [IsProbabilityMeasure μ]

variable {W Z : Type} [Group W] [MeasurableSpace W] [MeasurableSpace Z]
  [Countable Z] [MeasurableSingletonClass Z] {dg : Measure W}

/-- The cusp estimate for a single active factor of a fixed-background mixture.
The bump, its distortion and derivative bounds, the cusp volume bound and the
normalization of the chart are fixed before the local types, measures, prime and cusp radius. -/
theorem unitary_hecke_cusp_application_uniform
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
    (ν : I → Measure J) (Ω : Set W) (hΩ : MeasurableSet Ω)
    (δ : Measure W) [IsProbabilityMeasure δ] (hsupp : ∀ᵐ u ∂δ, u ∈ Ω)
    (act : W → X → X) (minimum : I → X → ℝ)
    (hactMeas : Measurable fun p : W × X ↦ act p.1 p.2)
    (hpres : ∀ᵐ u ∂δ, MeasurePreserving (act u) μ μ)
    (hmin : ∀ i, Measurable (minimum i))
    {a₀ C c₀ L₀ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀)
    (hvol : ∀ i s, 0 < s → s ≤ 1 → μ.real {y | minimum i y < s} ≤ C * s ^ a₀)
    (hdist : ∀ i, ∀ u ∈ Ω, ∀ y, minimum i (act u y) ≤ c₀ * minimum i y)
    (hbump : ∀ i r, 0 < r → r ≤ 1 →
      unitaryHeckeBump δ act (minimum i) (c₀ * r) ∈ smooth)
    (hbound : ∀ i r, 0 < r → r ≤ 1 →
      ∀ j ∈ D.indices (unitaryHeckeOrbitOrder factors + ℓ₀), ∀ y,
        |D.D j (unitaryHeckeBump δ act (minimum i) (c₀ * r)) y| ≤ L₀)
    (hconst : ∀ i r, 0 < r → r ≤ 1 →
      ∃ b : ℝ, P i (unitaryHeckeBump δ act (minimum i) (c₀ * r)) = fun _ ↦ b)
    (hmean : ∀ i, ∀ f ∈ smooth, (∫ y, P i f y ∂μ) = ∫ y, f y ∂μ) :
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
      (_hfix : ∀ g ∈ smooth, ∀ r ∈ s, ∀ j,
        R₀ ((c r).k j) (classVector g) = classVector g)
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
      (R₁ : ℝ) (_hR₁ : 1 ≤ R₁) (g : W) (π : W → X) (e : X × Z → W)
      (_hπ : Measurable π) (_he : Measurable e)
      (_hchart : dg.restrict Ω = ((μ.prod Measure.count).map e).restrict Ω)
      (_hpoint : ∀ x z, e (x, z) ∈ Ω → π (e (x, z)) = x)
      (_hinj : ∀ x, Set.InjOn (fun z ↦ e (x, z)) {z | e (x, z) ∈ Ω})
      (_hquot : ∀ u ∈ Ω, ∀ v ∈ Ω, π u = π v → g⁻¹ * (u⁻¹ * v) * g ∈ Γ)
      (_hhouse : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ γ : Γ, (γ : W) = g⁻¹ * (u⁻¹ * v) * g →
        ∀ j l, house (rep γ j l) ≤ B₁ * R₁ ^ 2)
      (_hsobolev : ∀ f ∈ smooth, |f (π 1)| ≤ B * ∑ j ∈ D.indices ℓ₀,
        unitaryHeckeL2 (dg.restrict Ω) (fun u ↦ D.D j f (π u)))
      (_hpositive : ∀ f, 0 ≤ f → 0 ≤ T f) (_hone : T 1 = 1)
      (r : ℝ) (_hr : 0 < r) (_hr₁ : r ≤ 1),
      T ({y | minimum i y < r}.indicator 1) (π 1) ≤
        max C 1 * c₀ ^ a₀ * r ^ a₀ +
          (2 * (B * Real.sqrt M) * unitaryHeckeOrbitConstant factors * (D.indices ℓ₀).card) *
            R₁ ^ (finrank ℚ k * Fintype.card τ ^ 2) * (q : ℝ) ^ (-(1 : ℝ) / 16) *
            ((D.indices (unitaryHeckeOrbitOrder factors + ℓ₀)).card * L₀) := by
  obtain ⟨M, hM, happly⟩ := unitary_hecke_chart_application_uniform (dg := dg) (Z := Z)
    k τ Γ rep hrep hN hB₁ hclear factors D smooth P ℓ₀ hB hD
    hmeasSmooth hsquare hnest ν
  refine ⟨M, hM, ?_⟩
  intro U V K H G E₀ E F A _ _ _ _ _ _ _ _ μU μV μK
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    i hP hproj hDP hcontract q hq T s w op hw hs hmix hint hT hDT R₀ R cover L classVector
    hisometry c hfix hmeas hadjoint hact pairs hcenter hcoeff hconv henergy R₁ hR₁ g π e
    hπ he hchart hpoint hinj hquot hhouse hsobolev hpositive hone r hr hr₁
  let f := unitaryHeckeBump δ act (minimum i) (c₀ * r)
  have hf : f ∈ smooth := hbump i r hr hr₁
  obtain ⟨hbounded, hnorm⟩ := unitary_hecke_bump_derivatives D _ f (π 1) (hbound i r hr hr₁)
  have hchartEval := happly (A := A) (μU := μU) (μV := μV) (μK := μK)
    i hP hproj hDP hcontract q hq T s w op hw hs hmix hint hT hDT
    R₀ R cover L classVector hisometry c hfix hmeas hadjoint hact pairs hcenter hcoeff hconv
    henergy R₁ hR₁ Ω g π e hΩ hπ he hchart hpoint hinj hquot hhouse hsobolev
  have heval := hchartEval.2 f hf hbounded
  have hmajor : {y | minimum i y < r}.indicator (1 : X → ℝ) ≤ f :=
    unitary_hecke_bump_majorant act (minimum i) hc₀ (hsupp.mono fun u hu ↦ hdist i u hu)
  have hmono := hpositive _ (sub_nonneg.mpr hmajor) (π 1)
  rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_nonneg] at hmono
  have hmain : T (P i f) (π 1) = μ.real {y | minimum i y < c₀ * r} :=
    (unitary_hecke_constant_main_term (P i) T (π 1) f (hconst i r hr hr₁)
      (hmean i f hf) hone).trans
        (unitary_hecke_bump_mass act (minimum i) _ (measurableSet_lt (hmin i) measurable_const)
          hactMeas hpres)
  have hC := (unitary_hecke_uniform_constants factors hB (D.indices ℓ₀).card).1
  have hRpos := zero_lt_one.trans_le hR₁
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  calc
    _ ≤ T f (π 1) := hmono
    _ ≤ T (P i f) (π 1) + |T f (π 1) - T (P i f) (π 1)| := by
      linarith [le_abs_self (T f (π 1) - T (P i f) (π 1))]
    _ ≤ _ := by
      rw [hmain] at heval ⊢
      exact add_le_add (unitary_hecke_enlarged_cusp (minimum i) ha₀ hc₀ hr (hvol i))
        (heval.trans (mul_le_mul_of_nonneg_left hnorm
          (mul_nonneg (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hB
              (Real.sqrt_nonneg M))) hC) (Nat.cast_nonneg _))
            (pow_nonneg hRpos.le _)) (Real.rpow_nonneg hqpos.le _))))

/-- Specialization to fixed local groups, measures, representation spaces and class alphabet. -/
theorem unitary_hecke_cusp_application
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
    (ν : I → Measure J) (Ω : Set W) (hΩ : MeasurableSet Ω)
    (δ : Measure W) [IsProbabilityMeasure δ] (hsupp : ∀ᵐ u ∂δ, u ∈ Ω)
    (act : W → X → X) (minimum : I → X → ℝ)
    (hactMeas : Measurable fun p : W × X ↦ act p.1 p.2)
    (hpres : ∀ᵐ u ∂δ, MeasurePreserving (act u) μ μ)
    (hmin : ∀ i, Measurable (minimum i))
    {a₀ C c₀ L₀ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀)
    (hvol : ∀ i s, 0 < s → s ≤ 1 → μ.real {y | minimum i y < s} ≤ C * s ^ a₀)
    (hdist : ∀ i, ∀ u ∈ Ω, ∀ y, minimum i (act u y) ≤ c₀ * minimum i y)
    (hbump : ∀ i r, 0 < r → r ≤ 1 →
      unitaryHeckeBump δ act (minimum i) (c₀ * r) ∈ smooth)
    (hbound : ∀ i r, 0 < r → r ≤ 1 →
      ∀ j ∈ D.indices (unitaryHeckeOrbitOrder factors + ℓ₀), ∀ y,
        |D.D j (unitaryHeckeBump δ act (minimum i) (c₀ * r)) y| ≤ L₀)
    (hconst : ∀ i r, 0 < r → r ≤ 1 →
      ∃ b : ℝ, P i (unitaryHeckeBump δ act (minimum i) (c₀ * r)) = fun _ ↦ b)
    (hmean : ∀ i, ∀ f ∈ smooth, (∫ y, P i f y ∂μ) = ∫ y, f y ∂μ) :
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
      (_hfix : ∀ g ∈ smooth, ∀ r ∈ s, ∀ j,
        R₀ ((c r).k j) (classVector g) = classVector g)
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
      (R₁ : ℝ) (_hR₁ : 1 ≤ R₁) (g : W) (π : W → X) (e : X × Z → W)
      (_hπ : Measurable π) (_he : Measurable e)
      (_hchart : dg.restrict Ω = ((μ.prod Measure.count).map e).restrict Ω)
      (_hpoint : ∀ x z, e (x, z) ∈ Ω → π (e (x, z)) = x)
      (_hinj : ∀ x, Set.InjOn (fun z ↦ e (x, z)) {z | e (x, z) ∈ Ω})
      (_hquot : ∀ u ∈ Ω, ∀ v ∈ Ω, π u = π v → g⁻¹ * (u⁻¹ * v) * g ∈ Γ)
      (_hhouse : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ γ : Γ, (γ : W) = g⁻¹ * (u⁻¹ * v) * g →
        ∀ j l, house (rep γ j l) ≤ B₁ * R₁ ^ 2)
      (_hsobolev : ∀ f ∈ smooth, |f (π 1)| ≤ B * ∑ j ∈ D.indices ℓ₀,
        unitaryHeckeL2 (dg.restrict Ω) (fun u ↦ D.D j f (π u)))
      (_hpositive : ∀ f, 0 ≤ f → 0 ≤ T f) (_hone : T 1 = 1)
      (r : ℝ) (_hr : 0 < r) (_hr₁ : r ≤ 1),
      T ({y | minimum i y < r}.indicator 1) (π 1) ≤
        max C 1 * c₀ ^ a₀ * r ^ a₀ +
          (2 * (B * Real.sqrt M) * unitaryHeckeOrbitConstant factors * (D.indices ℓ₀).card) *
            R₁ ^ (finrank ℚ k * Fintype.card τ ^ 2) * (q : ℝ) ^ (-(1 : ℝ) / 16) *
            ((D.indices (unitaryHeckeOrbitOrder factors + ℓ₀)).card * L₀) := by
  obtain ⟨M, hM, happly⟩ := unitary_hecke_cusp_application_uniform (dg := dg) (Z := Z)
    k τ Γ rep hrep hN hB₁ hclear factors D smooth P ℓ₀ hB hD
    hmeasSmooth hsquare hnest ν Ω hΩ δ hsupp act minimum hactMeas hpres hmin ha₀ hc₀
    hvol hdist hbump hbound hconst hmean
  exact ⟨M, hM, happly (A := A) (μU := μU) (μV := μV) (μK := μK)
    (H := H) (G := G) (E₀ := E₀) (E := E) (F := F)⟩

end Manin
