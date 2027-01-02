import Manin.UnitaryHeckeSlices
import Manin.UnitaryHeckeEvaluation
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Provisional A162. arXiv:2612.37749v1, §31, lines 7251–7269 and 7283–7339.
The compact group carries a left-invariant probability measure. The lifted action
is evaluated only at the images of the conjugation map. The Haar product identity,
root representatives, centered disintegration, Weyl and coefficient estimates,
spectral convergence and comparison with archimedean derivatives are inputs. -/

namespace Manin

open Filter Finset MeasureTheory Real Topology
open scoped InnerProductSpace

/-- Fixed compact-type data for one active factor, independent of the prime. -/
structure UnitaryHeckeSpectralFactor (ι : Type) where
  m : ℕ
  r : ℝ
  K : ℝ
  C : ℝ
  M : ℝ
  dim : ι → ℕ
  eigen : ι → ℝ
  cutoff : ℕ → Finset ι
  hr : 1 ≤ r
  hK : 1 ≤ K
  hC : 0 ≤ C
  hM : 1 ≤ M
  heigen : ∀ i, 1 ≤ eigen i
  weyl : ∀ (D : ℝ) (s : Finset ι), 1 ≤ D → (∀ i ∈ s, eigen i ≤ D) →
    ∑ i ∈ s, (dim i : ℝ) ^ 2 ≤ K * D ^ ((m : ℝ) / 2)

/-- The order of the archimedean derivatives for one factor. -/
noncomputable def UnitaryHeckeSpectralFactor.order {ι : Type}
    (b : UnitaryHeckeSpectralFactor ι) : ℕ :=
  2 * unitaryHeckeOrder b.m b.r

/-- The constant in the squared norm estimate, including the fixed twists. -/
noncomputable def UnitaryHeckeSpectralFactor.cost {ι : Type}
    (b : UnitaryHeckeSpectralFactor ι) : ℝ :=
  (1 + b.C * (2 * (b.K * (2 : ℝ) ^ ((b.m : ℝ) / 2)) ^ (2 * b.r))) * b.M ^ 2

variable {ι J F : Type} [MeasurableSpace J] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The two active slices, their compact projections and the active translation. -/
structure UnitaryHeckeSlicePair (ι J F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] where
  left : J → F
  right : J → F
  constant : F
  project : ι → F → F
  translate : F ≃ₗᵢ[ℝ] F

/-- Disintegration of the lifted coefficient and removal of the constant component. -/
def UnitaryHeckeCenteredDisintegration (ν : Measure J) (p : UnitaryHeckeSlicePair ι J F)
    (value : ℝ) : Prop :=
  value = ∫ j, ⟪p.translate (p.left j), p.right j⟫_ℝ ∂ν ∧
  ∀ᵐ j ∂ν, ⟪p.left j, p.constant⟫_ℝ = 0 ∧ ⟪p.right j, p.constant⟫_ℝ = 0

/-- The local mixing input for a pair of compact types on a centered slice. -/
def UnitaryHeckeCutoffCoefficient (ν : Measure J) (b : UnitaryHeckeSpectralFactor ι)
    (p : UnitaryHeckeSlicePair ι J F) (q : ℝ) : Prop :=
  ∀ n, ∀ᵐ j ∂ν, ⟪p.left j, p.constant⟫_ℝ = 0 → ⟪p.right j, p.constant⟫_ℝ = 0 →
    ∀ i ∈ b.cutoff n, ∀ k ∈ b.cutoff n,
      |⟪p.translate (p.project i (p.left j)), p.project k (p.right j)⟫_ℝ| ≤
        b.C * q ^ (-(1 : ℝ) / 8) *
          ((b.dim i : ℝ) ^ (2 * b.r) * ‖p.project i (p.left j)‖) *
          ((b.dim k : ℝ) ^ (2 * b.r) * ‖p.project k (p.right j)‖)

/-- The finite coefficient expansion at a common spectral cutoff. -/
noncomputable def unitaryHeckeCutoffValue (b : UnitaryHeckeSpectralFactor ι)
    (p : UnitaryHeckeSlicePair ι J F) (n : ℕ) (j : J) : ℝ :=
  ∑ i ∈ b.cutoff n, ∑ k ∈ b.cutoff n,
    ⟪p.translate (p.project i (p.left j)), p.project k (p.right j)⟫_ℝ

/-- Pointwise spectral approximation and an integrable majorant on the remaining variables. -/
def UnitaryHeckeCutoffConvergence (ν : Measure J) (b : UnitaryHeckeSpectralFactor ι)
    (p : UnitaryHeckeSlicePair ι J F) : Prop :=
  (∀ n, AEStronglyMeasurable (unitaryHeckeCutoffValue b p n) ν) ∧
  (∃ bound : J → ℝ, Integrable bound ν ∧
    ∀ n, ∀ᵐ j ∂ν, ‖unitaryHeckeCutoffValue b p n j‖ ≤ bound j) ∧
  ∀ᵐ j ∂ν, Tendsto (fun n ↦ unitaryHeckeCutoffValue b p n j) atTop
    (𝓝 ⟪p.translate (p.left j), p.right j⟫_ℝ)

/-- The integrated Sobolev comparison for one truncated slice family. -/
def UnitaryHeckeAveragedEnergy (ν : Measure J) (b : UnitaryHeckeSpectralFactor ι)
    (p : UnitaryHeckeSlicePair ι J F) (z : J → F) (S : ℝ) : Prop :=
  ∀ n,
    let energy := fun j ↦ unitaryHeckeSliceEnergy (b.cutoff n) b.eigen
      (unitaryHeckeOrder b.m b.r) (fun i ↦ ‖p.project i (z j)‖)
    Integrable energy ν ∧ (∫ j, energy j ∂ν) ≤ (b.M * S) ^ 2

private lemma hecke_sqrt_memLp {ν : Measure J} {f : J → ℝ} (hf : Integrable f ν)
    (hf₀ : ∀ j, 0 ≤ f j) : MemLp (fun j ↦ √(f j)) 2 ν := by
  apply (memLp_two_iff_integrable_sq hf.aemeasurable.sqrt.aestronglyMeasurable).mpr
  simpa only [sq_sqrt (hf₀ _)] using hf

private lemma hecke_integral_cauchy {ν : Measure J} {f g : J → ℝ} {S : ℝ}
    (hS : 0 ≤ S) (hf : Integrable f ν) (hg : Integrable g ν)
    (hf₀ : ∀ j, 0 ≤ f j) (hg₀ : ∀ j, 0 ≤ g j)
    (hfS : (∫ j, f j ∂ν) ≤ S ^ 2) (hgS : (∫ j, g j ∂ν) ≤ S ^ 2) :
    (∫ j, √(f j) * √(g j) ∂ν) ≤ S ^ 2 := by
  have hf₂ := hecke_sqrt_memLp hf hf₀
  have hg₂ := hecke_sqrt_memLp hg hg₀
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (ae_of_all _ fun j ↦ sqrt_nonneg (f j)) (ae_of_all _ fun j ↦ sqrt_nonneg (g j))
    (by simpa using hf₂) (by simpa using hg₂)
  simp_rw [rpow_two, sq_sqrt (hf₀ _), sq_sqrt (hg₀ _), ← sqrt_eq_rpow] at h
  rw [sq]
  exact h.trans (mul_le_mul ((sqrt_le_sqrt hfS).trans_eq (sqrt_sq hS))
    ((sqrt_le_sqrt hgS).trans_eq (sqrt_sq hS)) (sqrt_nonneg _) hS)

/-- Cauchy–Schwarz first over the finite types and then over the remaining variables.
Dominated convergence removes the cutoff in the original lifted coefficient. -/
theorem unitary_hecke_slice_limit (ν : Measure J) (b : UnitaryHeckeSpectralFactor ι)
    (p : UnitaryHeckeSlicePair ι J F) {q S value : ℝ} (hq : 1 ≤ q) (hS : 0 ≤ S)
    (hcenter : UnitaryHeckeCenteredDisintegration ν p value)
    (hcoeff : UnitaryHeckeCutoffCoefficient ν b p q)
    (hconv : UnitaryHeckeCutoffConvergence ν b p)
    (hX : UnitaryHeckeAveragedEnergy ν b p p.left S)
    (hY : UnitaryHeckeAveragedEnergy ν b p p.right S) :
    value ≤ b.cost * q ^ (-(1 : ℝ) / 8) * S ^ 2 := by
  let B := 2 * (b.K * (2 : ℝ) ^ ((b.m : ℝ) / 2)) ^ (2 * b.r)
  let D := b.C * q ^ (-(1 : ℝ) / 8)
  have hK := zero_le_one.trans b.hK
  have hq₀ := zero_le_one.trans hq
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := mul_nonneg b.hC (rpow_nonneg hq₀ _)
  have hM := zero_le_one.trans b.hM
  obtain ⟨hval, hmean⟩ := hcenter
  obtain ⟨hmeas, ⟨bound, hint, hbound⟩, hlim⟩ := hconv
  rw [hval]
  apply le_of_tendsto' (tendsto_integral_of_dominated_convergence bound hmeas hint hbound hlim)
  intro n
  let s := b.cutoff n
  let energy := fun z : F ↦ unitaryHeckeSliceEnergy s b.eigen
    (unitaryHeckeOrder b.m b.r) (fun i ↦ ‖p.project i z‖)
  let size := fun z : F ↦ ∑ i ∈ s, (b.dim i : ℝ) ^ (2 * b.r) * ‖p.project i z‖
  have henergy (z : F) : 0 ≤ energy z := by
    refine sum_nonneg fun i _ ↦ ?_
    have hi := zero_lt_one.trans_le (b.heigen i)
    positivity
  have hsize (z : F) : size z ≤ √B * √(energy z) :=
    (unitary_hecke_type_cauchy s b.dim b.eigen _ _ b.r b.heigen).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (unitary_hecke_type_sum b.dim b.eigen
        b.m b.hr (zero_le_one.trans b.hK) b.heigen b.weyl s)) (sqrt_nonneg _))
  have hnonneg (z : F) : 0 ≤ size z := sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨hx, hxS⟩ := hX n
  obtain ⟨hy, hyS⟩ := hY n
  have havg := hecke_integral_cauchy (mul_nonneg hM hS) hx hy
    (fun j ↦ henergy (p.left j)) (fun j ↦ henergy (p.right j)) hxS hyS
  calc
    _ ≤ ∫ j, D * B * (√(energy (p.left j)) * √(energy (p.right j))) ∂ν := by
      apply integral_mono_ae ((hint.mono' (hmeas n) (hbound n)))
      · have hx₂ := hecke_sqrt_memLp hx (fun j ↦ henergy (p.left j))
        have hy₂ := hecke_sqrt_memLp hy (fun j ↦ henergy (p.right j))
        exact (hx₂.integrable_mul hy₂).const_mul _
      · filter_upwards [hmean, hcoeff n] with j hj hc
        calc
          _ ≤ D * size (p.left j) * size (p.right j) := by
            unfold unitaryHeckeCutoffValue size
            rw [mul_sum s _ D, sum_mul]
            refine sum_le_sum fun i hi ↦ ?_
            rw [mul_sum]
            exact sum_le_sum fun k hk ↦ (le_abs_self _).trans (hc hj.1 hj.2 i hi k hk)
          _ ≤ D * (√B * √(energy (p.left j))) * (√B * √(energy (p.right j))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hsize _) hD) (hsize _) (hnonneg _)
              (by positivity)
          _ = _ := by
            conv_rhs => rw [← sq_sqrt hB]
            ring
    _ ≤ D * B * (b.M * S) ^ 2 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left havg (mul_nonneg hD hB)
    _ ≤ _ := by
      unfold D UnitaryHeckeSpectralFactor.cost
      rw [show b.C * q ^ (-(1 : ℝ) / 8) * B * (b.M * S) ^ 2 =
        b.C * B * b.M ^ 2 * q ^ (-(1 : ℝ) / 8) * S ^ 2 by ring]
      gcongr
      exact le_add_of_nonneg_left zero_le_one

variable {U : Type} [Group U] [MeasurableSpace U] [MeasurableMul U]
  {μU : Measure U} [IsProbabilityMeasure μU] [Measure.IsMulLeftInvariant μU]

/-- Root representatives with distinct cosets of the exceptional subgroup. -/
def UnitaryHeckeRootIndex (q : ℕ) (bad : Set U) : Prop :=
  MeasurableSet bad ∧ ∃ reps : Fin q → U,
    Pairwise (fun i j ↦ Disjoint ((fun u ↦ reps i * u) ⁻¹' bad)
      ((fun u ↦ reps j * u) ⁻¹' bad))

/-- Disjoint translates have equal mass by left invariance of normalized Haar measure. -/
theorem unitary_hecke_haar_exceptional_mass {q : ℕ} (hq : 0 < q) {bad : Set U}
    (hroot : UnitaryHeckeRootIndex q bad) : μU.real bad ≤ (q : ℝ)⁻¹ := by
  obtain ⟨hbad, reps, hsep⟩ := hroot
  let t := fun i ↦ (fun u ↦ reps i * u) ⁻¹' bad
  have hmeas (i : Fin q) : MeasurableSet (t i) :=
    hbad.preimage (MeasurableEquiv.mulLeft (reps i)).measurable
  have hmass (i : Fin q) : μU.real (t i) = μU.real bad := by
    unfold t Measure.real
    rw [measure_preimage_mul]
  have h := measureReal_mono (μ := μU) (Set.subset_univ (⋃ i, t i))
  rw [measureReal_iUnion_fintype hsep hmeas, measureReal_univ_eq_one] at h
  rw [sum_congr rfl (fun i _ ↦ hmass i), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [← one_div, le_div_iff₀ (by exact_mod_cast hq), mul_comm]
  exact h

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

/-- Integrate the trivial coefficient bound on the exceptional set and the
spectral bound on its complement. Only the conjugated elements act upstairs. -/
theorem unitary_hecke_haar_orbit (R : G →* E ≃ₗᵢ[ℝ] E) (conj : U → G)
    (φ : E) (b : UnitaryHeckeSpectralFactor ι) {q : ℕ} (hq : 0 < q)
    {bad : Set U} (hroot : UnitaryHeckeRootIndex q bad) {N S : ℝ} (hS : 0 ≤ S)
    (hlift : ‖φ‖ ≤ S)
    (hhaar : N ^ 2 = ∫ u, ⟪R (conj u) φ, φ⟫_ℝ ∂μU)
    (hint : Integrable (fun u ↦ ⟪R (conj u) φ, φ⟫_ℝ) μU)
    (hmix : ∀ᵐ u ∂μU, u ∉ bad → ⟪R (conj u) φ, φ⟫_ℝ ≤
      b.cost * (q : ℝ) ^ (-(1 : ℝ) / 8) * S ^ 2) :
    N ≤ √(2 * b.cost) * (q : ℝ) ^ (-(1 : ℝ) / 16) * S := by
  have hcost : 1 ≤ b.cost := by
    have hK := zero_le_one.trans b.hK
    have hC := b.hC
    unfold UnitaryHeckeSpectralFactor.cost
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (one_le_pow₀ b.hM)
  have hb := hroot.1
  refine unitary_hecke_orbit_norm (by exact_mod_cast hq) (zero_le_one.trans hcost) hS
    measureReal_nonneg (unitary_hecke_haar_exceptional_mass (μU := μU) hq hroot) ?_
  rw [hhaar, ← integral_add_compl hb hint]
  calc
    _ ≤ (∫ _ in bad, b.cost * S ^ 2 ∂μU) +
        (∫ _ in badᶜ, b.cost * (q : ℝ) ^ (-(1 : ℝ) / 8) * S ^ 2 ∂μU) := by
      apply add_le_add
      · apply setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn hb
        intro u _
        refine (real_inner_le_norm _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map, ← sq]
        exact (pow_le_pow_left₀ (norm_nonneg _) hlift _).trans
          (le_mul_of_one_le_left (sq_nonneg _) hcost)
      · exact setIntegral_mono_on_ae hint.integrableOn (integrable_const _).integrableOn hb.compl hmix
    _ = _ := by
      rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        measureReal_compl hb, measureReal_univ_eq_one]
      ring

variable {X A I ρ : Type} [MeasurableSpace X] {μ : Measure X}

/-- Convexity of the squared norm for a finite mixture of coset operators. -/
theorem unitary_hecke_l2_mixture (s : Finset A) (w : A → ℝ) (v : A → X → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hs : ∑ a ∈ s, w a = 1)
    (hint : ∀ a ∈ s, Integrable (fun x ↦ v a x ^ 2) μ) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ a ∈ s, unitaryHeckeL2 μ (v a) ≤ L) :
    unitaryHeckeL2 μ (fun x ↦ ∑ a ∈ s, w a * v a x) ≤ L := by
  unfold unitaryHeckeL2
  refine sqrt_le_iff.mpr ⟨hL, ?_⟩
  have hi (a : A) (ha : a ∈ s) : Integrable (fun x ↦ w a * v a x ^ 2) μ :=
    (hint a ha).const_mul _
  calc
    _ ≤ ∫ x, ∑ a ∈ s, w a * v a x ^ 2 ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _)
        (integrable_finset_sum s hi) (ae_of_all _ fun x ↦ ?_)
      have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul s (r := fun a ↦ w a * v a x)
        hw (fun a ha ↦ mul_nonneg (hw a ha) (sq_nonneg (v a x))) (fun a _ ↦ by ring)
      rwa [hs, one_mul] at h
    _ ≤ ∑ a ∈ s, w a * L ^ 2 := by
      rw [integral_finset_sum s hi]
      refine sum_le_sum fun a ha ↦ ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mp (hbound a ha)).2 (hw a ha)
    _ = L ^ 2 := by rw [← sum_mul, hs, one_mul]

/-- The derivative order is fixed before the prime and coset are selected. -/
noncomputable def unitaryHeckeOrbitOrder [Fintype I]
    (factors : I → UnitaryHeckeSpectralFactor ι) : ℕ :=
  univ.sup fun i ↦ (factors i).order

/-- A single constant for all active factors, independent of the prime. -/
noncomputable def unitaryHeckeOrbitConstant [Fintype I]
    (factors : I → UnitaryHeckeSpectralFactor ι) : ℝ :=
  √(2 * ∑ i, (factors i).cost)

/-- The centered orbit binder in the evaluation and cusp-tail theorems.
All prime-dependent data refer to one fixed family of active factors. -/
theorem unitary_hecke_centered_orbit [Fintype I]
    (factors : I → UnitaryHeckeSpectralFactor ι) (D : UnitaryHeckeDerivatives X ρ)
    (smooth : Submodule ℝ (X → ℝ)) (P T : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (q : ℕ) (hq : 0 < q) (s : Finset A) (w : A → ℝ) (active : A → I)
    (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (hw : ∀ a ∈ s, 0 ≤ w a) (hs : ∑ a ∈ s, w a = 1)
    (hmix : ∀ g ∈ smooth, ∀ x, T g x = ∑ a ∈ s, w a * op a g x)
    (hint : ∀ g ∈ smooth, ∀ a ∈ s, Integrable (fun x ↦ op a g x ^ 2) μ)
    (hnest : ∀ n m, n ≤ m → D.indices n ⊆ D.indices m)
    (R : G →* E ≃ₗᵢ[ℝ] E) (lift : (X → ℝ) → E) (conj : A → U → G)
    (integralElements : A → Set G) (ν : I → Measure J)
    (pairs : A → (X → ℝ) → U → UnitaryHeckeSlicePair ι J F)
    (hisometry : ∀ g ∈ smooth, ‖lift g‖ = unitaryHeckeL2 μ g)
    (hhaar : ∀ g ∈ smooth, ∀ a ∈ s, unitaryHeckeL2 μ (op a g) ^ 2 =
      ∫ u, ⟪R (conj a u) (lift g), lift g⟫_ℝ ∂μU)
    (hhaarInt : ∀ g ∈ smooth, ∀ a ∈ s,
      Integrable (fun u ↦ ⟪R (conj a u) (lift g), lift g⟫_ℝ) μU)
    (hroot : ∀ a ∈ s, UnitaryHeckeRootIndex q (conj a ⁻¹' integralElements a))
    (hcenter : ∀ g ∈ smooth, P g = 0 → ∀ a ∈ s, ∀ᵐ u ∂μU, conj a u ∉ integralElements a →
      UnitaryHeckeCenteredDisintegration (ν (active a)) (pairs a g u)
        ⟪R (conj a u) (lift g), lift g⟫_ℝ)
    (hcoeff : ∀ g ∈ smooth, P g = 0 → ∀ a ∈ s, ∀ᵐ u ∂μU, conj a u ∉ integralElements a →
      UnitaryHeckeCutoffCoefficient (ν (active a)) (factors (active a)) (pairs a g u) q)
    (hconv : ∀ g ∈ smooth, P g = 0 → ∀ a ∈ s, ∀ᵐ u ∂μU, conj a u ∉ integralElements a →
      UnitaryHeckeCutoffConvergence (ν (active a)) (factors (active a)) (pairs a g u))
    (henergy : ∀ g ∈ smooth, P g = 0 → ∀ a ∈ s, ∀ᵐ u ∂μU, conj a u ∉ integralElements a →
      let b := factors (active a)
      let p := pairs a g u
      let S := ∑ j ∈ D.indices b.order, unitaryHeckeL2 μ (D.D j g)
      UnitaryHeckeAveragedEnergy (ν (active a)) b p p.left S ∧
        UnitaryHeckeAveragedEnergy (ν (active a)) b p p.right S) :
    ∀ g, g ∈ smooth → P g = 0 → unitaryHeckeL2 μ (T g) ≤
      unitaryHeckeOrbitConstant factors * (q : ℝ) ^ (-(1 : ℝ) / 16) *
        ∑ j ∈ D.indices (unitaryHeckeOrbitOrder factors), unitaryHeckeL2 μ (D.D j g) := by
  intro g hg hzero
  let size := fun n ↦ ∑ j ∈ D.indices n, unitaryHeckeL2 μ (D.D j g)
  have hnn (j : ρ) : 0 ≤ unitaryHeckeL2 μ (D.D j g) := sqrt_nonneg _
  have hsize (n : ℕ) : 0 ≤ size n := sum_nonneg fun j _ ↦ hnn j
  have hcost (i : I) : 0 ≤ (factors i).cost := by
    have hK := zero_le_one.trans (factors i).hK
    have hC := (factors i).hC
    unfold UnitaryHeckeSpectralFactor.cost
    positivity
  have hT : T g = fun x ↦ ∑ a ∈ s, w a * op a g x := funext (hmix g hg)
  rw [hT]
  refine unitary_hecke_l2_mixture s w _ hw hs (hint g hg)
    (mul_nonneg (mul_nonneg (sqrt_nonneg _) (by positivity)) (hsize _)) ?_
  intro a ha
  let b := factors (active a)
  have hlift : ‖lift g‖ ≤ size b.order := by
    rw [hisometry g hg, ← D.apply_identity g]
    exact single_le_sum (fun j _ ↦ hnn j) (D.mem_identity _)
  have horbit := unitary_hecke_haar_orbit R (conj a) (lift g) b hq (hroot a ha)
    (hsize b.order) hlift (hhaar g hg a ha) (hhaarInt g hg a ha)
  refine (horbit ?_).trans ?_
  · filter_upwards [hcenter g hg hzero a ha, hcoeff g hg hzero a ha,
        hconv g hg hzero a ha, henergy g hg hzero a ha] with u hc hf hv he hu
    exact unitary_hecke_slice_limit _ b _ (by exact_mod_cast hq) (hsize b.order)
      (hc hu) (hf hu) (hv hu) (he hu).1 (he hu).2
  · have hd : b.order ≤ unitaryHeckeOrbitOrder factors :=
      le_sup (f := fun i ↦ (factors i).order) (mem_univ (active a))
    have hcost' : b.cost ≤ ∑ i, (factors i).cost :=
      single_le_sum (fun i _ ↦ hcost i) (mem_univ (active a))
    have hsize' : size b.order ≤ size (unitaryHeckeOrbitOrder factors) :=
      sum_le_sum_of_subset_of_nonneg (hnest _ _ hd) (fun j _ _ ↦ hnn j)
    unfold unitaryHeckeOrbitConstant
    exact mul_le_mul (mul_le_mul_of_nonneg_right (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hcost' (by norm_num))) (by positivity))
      hsize' (hsize _) (by positivity)

end Manin
