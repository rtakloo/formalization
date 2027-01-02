import Manin.UnitaryHeckeHaarPush

/-! Provisional A169. arXiv:2612.37749v1, §31, lines 7242–7243, 7254–7269,
7272–7305 and 7322–7351. The derivative order and the constants depend on the
finite family of factors. Each mixture uses one active factor and its projection.
The split level, lifted translations, slice estimates and Sobolev chart are inputs. -/

namespace Manin

open MeasureTheory
open scoped InnerProductSpace

variable {I ι : Type} [Fintype I]

/-- The largest derivative order and a single bound for the coefficients of the
centered orbit and pointwise estimates. The family can be empty. -/
theorem unitary_hecke_uniform_constants (factors : I → UnitaryHeckeSpectralFactor ι)
    {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    0 ≤ unitaryHeckeOrbitConstant factors ∧
      ∀ i, (factors i).order ≤ unitaryHeckeOrbitOrder factors ∧
        Real.sqrt (2 * (factors i).cost) ≤ unitaryHeckeOrbitConstant factors ∧
        2 * B * Real.sqrt (2 * (factors i).cost) * N ≤
          2 * B * unitaryHeckeOrbitConstant factors * N := by
  have hcost (i : I) : 0 ≤ (factors i).cost := by
    have hK := zero_le_one.trans (factors i).hK
    have hC := (factors i).hC
    unfold UnitaryHeckeSpectralFactor.cost
    positivity
  refine ⟨Real.sqrt_nonneg _, fun i ↦ ?_⟩
  have hd : (factors i).order ≤ unitaryHeckeOrbitOrder factors :=
    Finset.le_sup (f := fun j ↦ (factors j).order) (Finset.mem_univ i)
  have h : Real.sqrt (2 * (factors i).cost) ≤ unitaryHeckeOrbitConstant factors := by
    unfold unitaryHeckeOrbitConstant
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ hcost j) (Finset.mem_univ i)) (by norm_num))
  exact ⟨hd, h, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
    (Nat.cast_nonneg _)⟩

variable {U V K H G : Type} [Group U] [Group V] [Group K] [Group H] [Group G]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K]
  {μU : Measure U} {μV : Measure V} {μK : Measure K}
  [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] [IsProbabilityMeasure μK]

/-- The split integral level and the residue lifts for one representative and
the active place. The homomorphism `conj` lifts conjugation by the inverse
representative on the covering group. -/
structure UnitaryHeckeSplitLocal (U V K H G : Type) [Group U] [Group V] [Group K]
    [Group H] [Group G] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K]
    [TopologicalSpace U] (cover : G →* H) (q : ℕ) where
  π : U →* K
  t : V →* K
  k : K →* H
  a : H
  twist : V → U ≃* U
  measurable_π : Measurable π
  measurable_t : Measurable t
  continuous_twist : ∀ v, Continuous (twist v)
  conjugate : ∀ v u, t v * π u = π (twist v u) * t v
  factorization : Function.Surjective (fun z : U × V ↦ π z.1 * t z.2)
  commute : ∀ v, k (t v) * a = a * k (t v)
  conj : U →* G
  integralElements : Subgroup G
  lift_conj : ∀ u, cover (conj u) = a⁻¹ * k (π u) * a
  measurable_bad : MeasurableSet (conj ⁻¹' (integralElements : Set G))
  residue : Fin q → U
  separate : ∀ i j, i ≠ j → conj (residue i * (residue j)⁻¹) ∉ integralElements

variable [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [BorelSpace U]
  [μU.IsHaarMeasure] [MeasurableMul V] [μV.IsMulLeftInvariant]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [MeasurableMul₂ K] [μK.IsHaarMeasure]

/-- Insert the normalized Haar identities into the local data for the double average. -/
noncomputable def UnitaryHeckeSplitLocal.toHaar {cover : G →* H} {q : ℕ}
    (c : UnitaryHeckeSplitLocal U V K H G cover q) :
    UnitaryHeckeLocalHaar μU μV μK H G cover q where
  presentation := unitaryHeckeHaarPresentationOfSplit c.π c.t c.k c.a c.twist
    c.measurable_π c.measurable_t c.continuous_twist c.conjugate c.factorization c.commute
  conj := c.conj
  integralElements := c.integralElements
  lift_conj := c.lift_conj
  measurable_bad := c.measurable_bad
  residue := c.residue
  separate := c.separate

variable {X A ρ J F E₀ E : Type} [MeasurableSpace X] [MeasurableSpace J]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Both Hecke estimates with common constants and orders. The active factor is
chosen once for the label, so every summand uses the same projection. The prime,
local data, mixture and evaluation point can vary with the choice of factor. -/
theorem unitary_hecke_uniform_of_haar
    (factors : I → UnitaryHeckeSpectralFactor ι) (D : UnitaryHeckeDerivatives X ρ)
    (smooth : Submodule ℝ (X → ℝ)) (P : I → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (ℓ₀ : ℕ) {a B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ j g, g ∈ smooth → D.D j g ∈ smooth)
    (hsquare : ∀ g ∈ smooth, Integrable (fun y ↦ g y ^ 2) μ)
    (hnest : ∀ n m, n ≤ m → D.indices n ⊆ D.indices m)
    (ν : I → Measure J) (i : I)
    (hP : ∀ g ∈ smooth, P i g ∈ smooth)
    (hproj : ∀ g ∈ smooth, P i (P i g) = P i g)
    (hDP : ∀ j g, g ∈ smooth → D.D j (P i g) = P i (D.D j g))
    (hcontract : ∀ g ∈ smooth, BddAbove (Set.range fun y ↦ |g y|) →
      ∀ y, |P i g y| ≤ sSup (Set.range fun z ↦ |g z|))
    (q : ℕ) (hq : 0 < q) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (s : Finset A) (w : A → ℝ) (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hw : ∀ r ∈ s, 0 ≤ w r) (hs : ∑ r ∈ s, w r = 1)
    (hmix : ∀ g ∈ smooth, ∀ x, T g x = ∑ r ∈ s, w r * op r g x)
    (hint : ∀ g ∈ smooth, ∀ r ∈ s, Integrable (fun x ↦ op r g x ^ 2) μ)
    (hT : ∀ g ∈ smooth, T g ∈ smooth)
    (hDT : ∀ j g, g ∈ smooth → D.D j (T g) = T (D.D j g))
    (R₀ : H →* E₀ ≃ₗᵢ[ℝ] E₀) (R : G →* E ≃ₗᵢ[ℝ] E)
    (cover : G →* H) (L : E₀ →ₗᵢ[ℝ] E) (classVector : (X → ℝ) → E₀)
    (hisometry : ∀ g ∈ smooth, ‖classVector g‖ = unitaryHeckeL2 μ g)
    (c : A → UnitaryHeckeSplitLocal U V K H G cover q)
    (hfix : ∀ g ∈ smooth, ∀ r ∈ s, ∀ k, R₀ ((c r).k k) (classVector g) = classVector g)
    (hmeas : ∀ g ∈ smooth, ∀ r ∈ s,
      Measurable (unitaryHeckeDoubleCoefficient
        ((c r).toHaar (μU := μU) (μV := μV) (μK := μK)).presentation R₀ (classVector g)))
    (hadjoint : ∀ g ∈ smooth, ∀ r ∈ s, unitaryHeckeL2 μ (op r g) ^ 2 =
      ∫ z, unitaryHeckeDoubleCoefficient
        ((c r).toHaar (μU := μU) (μV := μV) (μK := μK)).presentation R₀ (classVector g) z
        ∂(μK.prod μK))
    (hact : ∀ g ∈ smooth, ∀ r ∈ s, ∀ u,
      R ((c r).conj u) (L (classVector g)) = L (R₀ (cover ((c r).conj u)) (classVector g)))
    (pairs : A → (X → ℝ) → U → UnitaryHeckeSlicePair ι J F)
    (hcenter : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
      ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
        UnitaryHeckeCenteredDisintegration (ν i) (pairs r g u)
          ⟪R ((c r).conj u) (L (classVector g)), L (classVector g)⟫_ℝ)
    (hcoeff : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
      ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
        UnitaryHeckeCutoffCoefficient (ν i) (factors i) (pairs r g u) q)
    (hconv : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
      ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
        UnitaryHeckeCutoffConvergence (ν i) (factors i) (pairs r g u))
    (henergy : ∀ g ∈ smooth, P i g = 0 → ∀ r ∈ s,
      ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
        let p := pairs r g u
        let S := ∑ j ∈ D.indices (factors i).order, unitaryHeckeL2 μ (D.D j g)
        UnitaryHeckeAveragedEnergy (ν i) (factors i) p p.left S ∧
          UnitaryHeckeAveragedEnergy (ν i) (factors i) p p.right S) :
    (∀ g ∈ smooth, P i g = 0 → unitaryHeckeL2 μ (T g) ≤
      unitaryHeckeOrbitConstant factors * (q : ℝ) ^ (-(1 : ℝ) / 16) *
        ∑ j ∈ D.indices (unitaryHeckeOrbitOrder factors), unitaryHeckeL2 μ (D.D j g)) ∧
    (∀ (x : X) (f : X → ℝ), f ∈ smooth →
      (∀ j ∈ D.indices (unitaryHeckeOrbitOrder factors + ℓ₀),
        BddAbove (Set.range fun y ↦ |D.D j f y|)) →
      ∀ (η : Measure X) (M : ℝ), 1 ≤ M → η ≤ ENNReal.ofReal (M ^ a) • μ →
      (∀ g ∈ smooth, |g x| ≤ B * ∑ j ∈ D.indices ℓ₀, unitaryHeckeL2 η (D.D j g)) →
      |T f x - T (P i f) x| ≤
        (2 * B * unitaryHeckeOrbitConstant factors * (D.indices ℓ₀).card) * M ^ (a / 2) *
          (q : ℝ) ^ (-(1 : ℝ) / 16) *
          unitaryHeckeCNorm D (unitaryHeckeOrbitOrder factors + ℓ₀) f) := by
  let localHaar := fun r ↦ (c r).toHaar (μU := μU) (μV := μV) (μK := μK)
  have hhaar (g : X → ℝ) (hg : g ∈ smooth) (r : A) (hr : r ∈ s) :=
    unitary_hecke_haar_lift (localHaar r).presentation R₀ R L cover (c r).conj (classVector g)
      (hfix g hg r hr) (hmeas g hg r hr) (c r).lift_conj (hact g hg r hr)
  have horbit := unitary_hecke_centered_orbit factors D smooth (P i) T q hq s w
    (fun _ ↦ i) op hw hs hmix hint hnest R (fun g ↦ L (classVector g))
    (fun r ↦ (c r).conj) (fun r ↦ (c r).integralElements) ν pairs
    (fun g hg ↦ (L.norm_map _).trans (hisometry g hg))
    (fun g hg r hr ↦ (hadjoint g hg r hr).trans (hhaar g hg r hr).1)
    (fun g hg r hr ↦ (hhaar g hg r hr).2)
    (fun r _ ↦ (unitary_hecke_root_index_lifts (μU := μU) (c r).conj (c r).integralElements
      hq (c r).residue (c r).measurable_bad (c r).separate).1)
    hcenter hcoeff hconv henergy
  refine ⟨horbit, fun x f hf hbounded η M hM hchart hsobolev ↦ ?_⟩
  exact unitary_hecke_evaluation D (P i) T smooth (unitaryHeckeOrbitOrder factors) ℓ₀ x f hf
    hbounded hD hP hT hproj hDP hDT hcontract hsquare (by exact_mod_cast hq) hM
    (unitary_hecke_uniform_constants factors hB (D.indices ℓ₀).card).1 hB hchart hsobolev horbit

end Manin
