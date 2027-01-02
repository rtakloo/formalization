import Manin.UnitaryHeckeOrbitLimit
import Mathlib.MeasureTheory.Group.Integral

/-! Provisional A166. arXiv:2612.37749v1, §31, lines 7274–7351.
The normalized double average is downstairs. Only the conjugation of the compact
covering group by the inverse Hecke representative needs a lift. The local
presentation, residue lifts and analytic inputs concern one fixed active factor. -/

namespace Manin

open MeasureTheory
open scoped InnerProductSpace

variable {U V K H G E₀ E : Type} [Group U] [Group K] [Group H] [Group G]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K]
  {μU : Measure U} {μV : Measure V} {μK : Measure K}
  [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] [IsProbabilityMeasure μK]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The compact presentation of the level group by the covering group and torus.
The representative belongs to the ambient group and can lie outside the level. -/
structure UnitaryHeckeHaarPresentation (μU : Measure U) (μV : Measure V)
    (μK : Measure K) (H : Type) [Group H] where
  π : U →* K
  t : V → K
  k : K →* H
  a : H
  twist : V → U → U
  measurable_π : Measurable π
  push : MeasurePreserving (fun z : U × V ↦ π z.1 * t z.2) (μU.prod μV) μK
  preserve : ∀ v, MeasurePreserving (twist v) μU μU
  conjugate : ∀ v u, t v * π u = π (twist v u) * t v
  commute : ∀ v, k (t v) * a = a * k (t v)

/-- The downstairs adjoint product at a pair of level elements. -/
noncomputable def unitaryHeckeDoubleCoefficient
    (c : UnitaryHeckeHaarPresentation μU μV μK H) (R₀ : H →* E₀ ≃ₗᵢ[ℝ] E₀)
    (φ : E₀) (z : K × K) : ℝ :=
  ⟪R₀ (c.k z.1 * c.a⁻¹ * c.k z.2 * c.a) φ, φ⟫_ℝ

/-- Move the torus factors to the right and remove the two outer level actions.
The middle compact variable is conjugated by the first torus factor. -/
theorem unitary_hecke_double_average
    (c : UnitaryHeckeHaarPresentation μU μV μK H) (R₀ : H →* E₀ ≃ₗᵢ[ℝ] E₀)
    (φ : E₀) (hfix : ∀ k, R₀ (c.k k) φ = φ)
    (hmeas : Measurable (unitaryHeckeDoubleCoefficient c R₀ φ)) :
    (∫ z, unitaryHeckeDoubleCoefficient c R₀ φ z ∂(μK.prod μK)) =
      (∫ u, ⟪R₀ (c.a⁻¹ * c.k (c.π u) * c.a) φ, φ⟫_ℝ ∂μU) ∧
    Integrable (fun u ↦ ⟪R₀ (c.a⁻¹ * c.k (c.π u) * c.a) φ, φ⟫_ℝ) μU := by
  let f := unitaryHeckeDoubleCoefficient c R₀ φ
  let g := fun u ↦ ⟪R₀ (c.a⁻¹ * c.k (c.π u) * c.a) φ, φ⟫_ℝ
  let p := fun z : U × V ↦ c.π z.1 * c.t z.2
  have hg : Measurable g := by
    simpa [g, Function.comp_def, unitaryHeckeDoubleCoefficient] using
      hmeas.comp (measurable_const (a := (1 : K)) |>.prodMk c.measurable_π)
  have hrow (x y : U × V) : f (p x, p y) = g (c.twist x.2 y.1) := by
    have hcomm (v : V) : c.k (c.t v) * c.a⁻¹ = c.a⁻¹ * c.k (c.t v) :=
      (show Commute (c.k (c.t v)) c.a from c.commute v).inv_right
    have heq : c.k (p x) * c.a⁻¹ * c.k (p y) * c.a =
        c.k (c.π x.1) * (c.a⁻¹ * c.k (c.π (c.twist x.2 y.1)) * c.a) *
          c.k (c.t x.2 * c.t y.2) := by
      simp only [p, map_mul, mul_assoc, hcomm]
      rw [← mul_assoc (c.k (c.t x.2)) (c.k (c.π y.1)), ← map_mul, c.conjugate, map_mul,
        mul_assoc (c.k (c.π (c.twist x.2 y.1))), c.commute y.2,
        ← mul_assoc (c.k (c.t x.2)) c.a, c.commute x.2, mul_assoc (c.a)]
    unfold f unitaryHeckeDoubleCoefficient g
    rw [heq, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hfix,
      map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    conv_rhs => rw [← (R₀ (c.k (c.π x.1))).inner_map_map, hfix]
  refine ⟨?_, (integrable_const (‖φ‖ * ‖φ‖)).mono' hg.aestronglyMeasurable ?_⟩
  · have hp := c.push.prod c.push
    have hint : Integrable f (μK.prod μK) := by
      refine (integrable_const (‖φ‖ * ‖φ‖)).mono' hmeas.aestronglyMeasurable ?_
      refine ae_of_all _ fun z ↦ ?_
      unfold f unitaryHeckeDoubleCoefficient
      exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    rw [← hp.map_eq, integral_map_of_stronglyMeasurable hp.measurable
      hmeas.stronglyMeasurable, integral_prod (fun z ↦ f (Prod.map p p z)) ((hp.integrable_comp
        hmeas.aestronglyMeasurable).mpr hint)]
    change (∫ x, ∫ y, f (p x, p y) ∂(μU.prod μV) ∂(μU.prod μV)) = ∫ u, g u ∂μU
    simp_rw [hrow]
    have htwist (v : V) : (∫ u, g (c.twist v u) ∂μU) = ∫ u, g u ∂μU := by
      rw [← integral_map_of_stronglyMeasurable (c.preserve v).measurable
        hg.stronglyMeasurable, (c.preserve v).map_eq]
    have hinner (x : U × V) :
        (∫ y, g (c.twist x.2 y.1) ∂(μU.prod μV)) = ∫ u, g u ∂μU := by
      rw [integral_fun_fst (fun u ↦ g (c.twist x.2 u)), htwist, measureReal_univ_eq_one,
        one_smul]
    simp_rw [hinner]
    simp
  · exact ae_of_all _ fun u ↦ (norm_inner_le_norm _ _).trans_eq
      (by rw [LinearIsometryEquiv.norm_map])

/-- Lift the conjugated translate by the covering map. The isometry and its
intertwining identity concern the pulled-back class and the lifted translations. -/
theorem unitary_hecke_haar_lift
    (c : UnitaryHeckeHaarPresentation μU μV μK H) (R₀ : H →* E₀ ≃ₗᵢ[ℝ] E₀)
    (R : G →* E ≃ₗᵢ[ℝ] E) (L : E₀ →ₗᵢ[ℝ] E) (cover : G →* H) (conj : U →* G)
    (φ : E₀) (hfix : ∀ k, R₀ (c.k k) φ = φ)
    (hmeas : Measurable (unitaryHeckeDoubleCoefficient c R₀ φ))
    (hlift : ∀ u, cover (conj u) = c.a⁻¹ * c.k (c.π u) * c.a)
    (hact : ∀ u, R (conj u) (L φ) = L (R₀ (cover (conj u)) φ)) :
    (∫ z, unitaryHeckeDoubleCoefficient c R₀ φ z ∂(μK.prod μK)) =
      (∫ u, ⟪R (conj u) (L φ), L φ⟫_ℝ ∂μU) ∧
    Integrable (fun u ↦ ⟪R (conj u) (L φ), L φ⟫_ℝ) μU := by
  have heq (u : U) : ⟪R (conj u) (L φ), L φ⟫_ℝ =
      ⟪R₀ (c.a⁻¹ * c.k (c.π u) * c.a) φ, φ⟫_ℝ := by
    rw [hact, L.inner_map_map, hlift]
  simp_rw [heq]
  exact unitary_hecke_double_average c R₀ φ hfix hmeas

variable [MeasurableMul U] [Measure.IsMulLeftInvariant μU]

/-- A common point in two translated exceptional sets forces the conjugated
difference of the residue lifts to be integral. -/
theorem unitary_hecke_root_index_lifts (conj : U →* G) (integralElements : Subgroup G)
    {q : ℕ} (hq : 0 < q) (residue : Fin q → U)
    (hbad : MeasurableSet (conj ⁻¹' (integralElements : Set G)))
    (hsep : ∀ i j, i ≠ j → conj (residue i * (residue j)⁻¹) ∉ integralElements) :
    UnitaryHeckeRootIndex q (conj ⁻¹' (integralElements : Set G)) ∧
      μU.real (conj ⁻¹' (integralElements : Set G)) ≤ (q : ℝ)⁻¹ := by
  have hroot : UnitaryHeckeRootIndex q (conj ⁻¹' (integralElements : Set G)) := by
    refine ⟨hbad, residue, fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
    intro u hi hj
    apply hsep i j hij
    have h := integralElements.mul_mem (show conj (residue i * u) ∈ integralElements from hi)
      (integralElements.inv_mem (show conj (residue j * u) ∈ integralElements from hj))
    simpa [← map_inv, ← map_mul, mul_assoc] using h
  exact ⟨hroot, unitary_hecke_haar_exceptional_mass hq hroot⟩

variable {X A ι ρ J F : Type} [MeasurableSpace X] [MeasurableSpace J]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Compact data for a single representative and its chosen active place.
The integral subgroup is the inverse image of the integral points at that place. -/
structure UnitaryHeckeLocalHaar (μU : Measure U) (μV : Measure V) (μK : Measure K)
    (H G : Type) [Group H] [Group G] (cover : G →* H) (q : ℕ) where
  presentation : UnitaryHeckeHaarPresentation μU μV μK H
  conj : U →* G
  integralElements : Subgroup G
  lift_conj : ∀ u, cover (conj u) =
    presentation.a⁻¹ * presentation.k (presentation.π u) * presentation.a
  measurable_bad : MeasurableSet (conj ⁻¹' (integralElements : Set G))
  residue : Fin q → U
  separate : ∀ i j, i ≠ j → conj (residue i * (residue j)⁻¹) ∉ integralElements

/-- The pointwise estimate for a fixed active factor. The spectral data, the
derivative family, the projection and the local Sobolev constants are fixed
before the prime and the finite mixture of double cosets are chosen. -/
theorem unitary_hecke_evaluation_of_haar
    (b : UnitaryHeckeSpectralFactor ι) (D : UnitaryHeckeDerivatives X ρ)
    (smooth : Submodule ℝ (X → ℝ)) (P : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (ℓ₀ : ℕ) {a B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ i g, g ∈ smooth → D.D i g ∈ smooth)
    (hP : ∀ g, g ∈ smooth → P g ∈ smooth)
    (hproj : ∀ g, g ∈ smooth → P (P g) = P g)
    (hDP : ∀ i g, g ∈ smooth → D.D i (P g) = P (D.D i g))
    (hcontract : ∀ g, g ∈ smooth → BddAbove (Set.range fun y ↦ |g y|) →
      ∀ y, |P g y| ≤ sSup (Set.range fun z ↦ |g z|))
    (hsquare : ∀ g, g ∈ smooth → Integrable (fun y ↦ g y ^ 2) μ)
    (hnest : ∀ n m, n ≤ m → D.indices n ⊆ D.indices m)
    (ν : Measure J) (R₀ : H →* E₀ ≃ₗᵢ[ℝ] E₀) (R : G →* E ≃ₗᵢ[ℝ] E)
    (cover : G →* H) (L : E₀ →ₗᵢ[ℝ] E) (classVector : (X → ℝ) → E₀)
    (hisometry : ∀ g ∈ smooth, ‖classVector g‖ = unitaryHeckeL2 μ g)
    (q : ℕ) (hq : 0 < q) (T : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (s : Finset A) (w : A → ℝ) (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (c : A → UnitaryHeckeLocalHaar μU μV μK H G cover q)
    (hw : ∀ r ∈ s, 0 ≤ w r) (hs : ∑ r ∈ s, w r = 1)
    (hmix : ∀ g ∈ smooth, ∀ x, T g x = ∑ r ∈ s, w r * op r g x)
    (hint : ∀ g ∈ smooth, ∀ r ∈ s, Integrable (fun x ↦ op r g x ^ 2) μ)
    (hT : ∀ g, g ∈ smooth → T g ∈ smooth)
    (hDT : ∀ i g, g ∈ smooth → D.D i (T g) = T (D.D i g))
    (hfix : ∀ g ∈ smooth, ∀ r ∈ s, ∀ k, R₀ ((c r).presentation.k k) (classVector g) =
      classVector g)
    (hmeas : ∀ g ∈ smooth, ∀ r ∈ s,
      Measurable (unitaryHeckeDoubleCoefficient (c r).presentation R₀ (classVector g)))
    (hadjoint : ∀ g ∈ smooth, ∀ r ∈ s, unitaryHeckeL2 μ (op r g) ^ 2 =
      ∫ z, unitaryHeckeDoubleCoefficient (c r).presentation R₀ (classVector g) z ∂(μK.prod μK))
    (hact : ∀ g ∈ smooth, ∀ r ∈ s, ∀ u,
      R ((c r).conj u) (L (classVector g)) = L (R₀ (cover ((c r).conj u)) (classVector g)))
    (pairs : A → (X → ℝ) → U → UnitaryHeckeSlicePair ι J F)
    (hcenter : ∀ g ∈ smooth, P g = 0 → ∀ r ∈ s, ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
      UnitaryHeckeCenteredDisintegration ν (pairs r g u)
        ⟪R ((c r).conj u) (L (classVector g)), L (classVector g)⟫_ℝ)
    (hcoeff : ∀ g ∈ smooth, P g = 0 → ∀ r ∈ s, ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
      UnitaryHeckeCutoffCoefficient ν b (pairs r g u) q)
    (hconv : ∀ g ∈ smooth, P g = 0 → ∀ r ∈ s, ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
      UnitaryHeckeCutoffConvergence ν b (pairs r g u))
    (henergy : ∀ g ∈ smooth, P g = 0 → ∀ r ∈ s, ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
      let p := pairs r g u
      let S := ∑ j ∈ D.indices b.order, unitaryHeckeL2 μ (D.D j g)
      UnitaryHeckeAveragedEnergy ν b p p.left S ∧ UnitaryHeckeAveragedEnergy ν b p p.right S)
    (x : X) (f : X → ℝ) (hf : f ∈ smooth)
    (hbounded : ∀ i ∈ D.indices (b.order + ℓ₀), BddAbove (Set.range fun y ↦ |D.D i f y|))
    {η : Measure X} {M : ℝ} (hM : 1 ≤ M) (hchart : η ≤ ENNReal.ofReal (M ^ a) • μ)
    (hsobolev : ∀ g, g ∈ smooth → |g x| ≤ B * ∑ j ∈ D.indices ℓ₀, unitaryHeckeL2 η (D.D j g)) :
    |T f x - T (P f) x| ≤
      (2 * B * Real.sqrt (2 * b.cost) * (D.indices ℓ₀).card) * M ^ (a / 2) *
        (q : ℝ) ^ (-(1 : ℝ) / 16) * unitaryHeckeCNorm D (b.order + ℓ₀) f := by
  have hhaar (g : X → ℝ) (hg : g ∈ smooth) (r : A) (hr : r ∈ s) :=
    unitary_hecke_haar_lift (c r).presentation R₀ R L cover (c r).conj (classVector g)
      (hfix g hg r hr) (hmeas g hg r hr) (c r).lift_conj (hact g hg r hr)
  have horbit := unitary_hecke_centered_orbit (fun _ : Unit ↦ b) D smooth P T q hq s w
    (fun _ ↦ ()) op hw hs hmix hint hnest R (fun g ↦ L (classVector g))
    (fun r ↦ (c r).conj) (fun r ↦ (c r).integralElements) (fun _ ↦ ν) pairs
    (fun g hg ↦ (L.norm_map _).trans (hisometry g hg))
    (fun g hg r hr ↦ (hadjoint g hg r hr).trans (hhaar g hg r hr).1)
    (fun g hg r hr ↦ (hhaar g hg r hr).2)
    (fun r _ ↦ (unitary_hecke_root_index_lifts (μU := μU) (c r).conj (c r).integralElements
      hq (c r).residue (c r).measurable_bad (c r).separate).1)
    hcenter hcoeff hconv henergy
  have horder : unitaryHeckeOrbitOrder (fun _ : Unit ↦ b) = b.order := by
    simp [unitaryHeckeOrbitOrder]
  rw [horder] at horbit
  have horbit' : ∀ g, g ∈ smooth → P g = 0 → unitaryHeckeL2 μ (T g) ≤
      Real.sqrt (2 * b.cost) * (q : ℝ) ^ (-(1 : ℝ) / 16) *
        ∑ i ∈ D.indices b.order, unitaryHeckeL2 μ (D.D i g) := by
    simpa [unitaryHeckeOrbitConstant] using horbit
  exact unitary_hecke_evaluation D P T smooth b.order ℓ₀ x f hf hbounded hD hP hT
    hproj hDP hDT hcontract hsquare (by exact_mod_cast hq) hM (Real.sqrt_nonneg _) hB
    hchart hsobolev horbit'

end Manin
