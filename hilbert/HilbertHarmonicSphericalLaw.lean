import HilbertHarmonicSphericalMoments
import HilbertHarmonicModelMoments
import HilbertHarmonicPolynomialTest
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! §30, lines 7008–7014. The Chebyshev recurrence propagates equality of
integrals through polynomial multiplication. Weierstrass then identifies
the finite laws. The first shell moment supplies measurability of the
coordinate on the spherical part of the actual Plancherel space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Polynomial QuadraticTwists.Arithmetic.Transfer
open QuadraticTwists.Typical
open scoped Classical
local notation "I" => Set.Icc (-2:ℝ) 2
set_option maxHeartbeats 1300000

theorem harmonic_chebyshev_unique (μ ν : Measure I) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ k, (∫ x, U k x.val ∂μ) = ∫ x, U k x.val ∂ν) : μ = ν := by
  have hi (ρ : Measure I) [IsProbabilityMeasure ρ] (p : ℝ[X]) (k : ℕ) :
      Integrable (fun x : I => p.eval x.val * U k x.val) ρ :=
    ((p.continuous.comp continuous_subtype_val).mul (U_continuous k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have poly (p : ℝ[X]) (k : ℕ) :
      (∫ x, p.eval x.val * U k x.val ∂μ) = ∫ x, p.eval x.val * U k x.val ∂ν := by
    induction p using Polynomial.induction_on generalizing k with
    | C c => simp only [eval_C,integral_const_mul,h]
    | add p q hp hq =>
      simp only [eval_add,add_mul]
      rw [integral_add (hi μ p k) (hi μ q k),integral_add (hi ν p k) (hi ν q k),hp,hq]
    | monomial n c ih =>
      let p := C c * X ^ n
      rw [pow_succ,← mul_assoc]
      cases k with
      | zero => simpa only [eval_mul,eval_X,U,mul_one] using ih 1
      | succ k =>
        have he (x : I) : (p*X).eval x.val * U (k+1) x.val =
            p.eval x.val * U (k+2) x.val + p.eval x.val * U k x.val := by
          rw [cheb_rec,eval_mul,eval_X]
          ring
        change (∫ x, (p*X).eval x.val * U (k+1) x.val ∂μ) = ∫ x, (p*X).eval x.val * U (k+1) x.val ∂ν
        simp_rw [he]
        rw [integral_add (hi μ p _) (hi μ p _),integral_add (hi ν p _) (hi ν p _)]
        exact congrArg₂ (· + ·) (ih _) (ih _)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_dist_eq_zero
  refine le_antisymm ?_ dist_nonneg
  apply le_of_not_gt
  intro hd
  let ε := dist (∫ x, f x ∂μ) (∫ x, f x ∂ν) / 3
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap _ _ f.toContinuousMap ε he
  rw [ContinuousMap.norm_lt_iff _ he] at hp
  have err (ρ : Measure I) [IsProbabilityMeasure ρ] :
      dist (∫ x, p.eval x.val ∂ρ) (∫ x, f x ∂ρ) ≤ ε := by
    have hpi : Integrable (fun x : I => p.eval x.val) ρ := by simpa [U] using hi ρ p 0
    rw [dist_eq_norm,← integral_sub hpi (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    have hb := norm_integral_le_of_norm_le (integrable_const (μ:=ρ) ε)
      (f:=fun x => p.eval x.val - f x) (Filter.Eventually.of_forall fun x => (hp x).le)
    simpa [integral_const,Measure.real] using hb
  have ep : (∫ x, p.eval x.val ∂μ) = ∫ x, p.eval x.val ∂ν := by simpa [U] using poly p 0
  have e := err μ
  rw [ep,dist_comm] at e
  have r := (dist_triangle _ _ _).trans (add_le_add e (err ν))
  unfold ε at r
  linarith

attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "q" => Ideal.absNorm w.maximalIdeal.asIdeal

theorem harmonic_spherical_law (mass : L.D.μ (D.family.levels 0) = 1) :
    let x := fun σ => (Real.sqrt q + (Real.sqrt q)⁻¹) * D.x σ
    let S := {σ | (D.label σ).1 = 0}
    let y := fun σ => Set.projIcc (-2:ℝ) 2 (by norm_num) (x σ)
    (∀ r σ, ∀ v ∈ invariantSpace L.D (D.family.levels 0) σ,
      (∫ g, harmonicShell w L r g • L.D.ρ σ g v ∂L.D.μ) = (U r (x σ):ℂ) • v) →
    (∀ σ ∈ S, (y σ).val = x σ) ∧ AEMeasurable y (L.pl.restrict S) ∧
    (L.pl.restrict S).map y = harmonicModel q ∧
    ∀ (χ : ℝ) (hχ : |χ| = 1),
      (L.pl.restrict S).map (harmonicSignedCoord χ hχ ∘ y) = harmonicModel q := by
  intro x S y kl
  have hq : 2 ≤ q := NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hy (σ) (hs : σ ∈ S) : (y σ).val = x σ := by
    have h : x σ ∈ I := abs_le.mp (harmonic_satake_coordinate w L D σ hs).1
    unfold y
    rw [Set.projIcc_of_mem _ h]
  have hS := harmonic_spherical_mass w L D mass
  have ht (r) := harmonic_spherical_moments w L D mass x r (kl r)
  have hx : Integrable x (L.pl.restrict S) := by simpa only [U] using (ht 1).1
  have hm : AEMeasurable y (L.pl.restrict S) :=
    continuous_projIcc.measurable.comp_aemeasurable hx.aemeasurable
  letI : IsProbabilityMeasure (L.pl.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hS.2.2.1⟩
  letI := isProbabilityMeasure_map hm
  letI := harmonic_model_probability hq
  have eq : (L.pl.restrict S).map y = harmonicModel q := by
    apply harmonic_chebyshev_unique
    intro k
    rw [integral_map hm (U_continuous k).aestronglyMeasurable,harmonic_model_moment hq]
    refine Eq.trans ?_ (ht k).2
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem₀ hS.2.1] with σ hs
    exact congrArg (U k) (hy σ hs)
  refine ⟨hy,hm,eq,?_⟩
  intro χ hχ
  have he := harmonic_model_sign hq χ hχ
  rw [← AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hm,eq,he.map_eq]

end QuadraticTwists.Hilbert.Hecke
