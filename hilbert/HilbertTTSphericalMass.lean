import HilbertTTCompactSupport
import HilbertEulerTest
import HilbertUnitTransform
import Mathlib.Topology.Algebra.IsOpenUnits

/-! §§26–27, v1 lines 5796–5808 and 6098–6111. Evaluate the actual
spherical matrix function on regular torus orbits with multiplicative
Haar measure normalized on local units. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain WithZeroMulInt MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 900000

theorem tt_norm_val (x : K) (r : ℕ) :
    ‖x‖ = q^(-(r:ℝ)) ↔ Valued.v x = ttVal (r:ℤ) := by
  obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
  have hv : Valued.v (algebraMap O K (p^r)) = ttVal (r:ℤ) := by
    rw [map_pow,map_pow,show algebraMap O K p = (p:K) from rfl,hp,← WithZero.coe_pow,
      show Multiplicative.ofAdd (-1:ℤ)^r = Multiplicative.ofAdd (-(r:ℤ)) by
        apply Multiplicative.toAdd.injective; simp]
    rfl
  rw [← hv, ← completion_power w.maximalIdeal p hp r]
  constructor
  · intro h
    apply (toNNReal_strictMono (one_lt_absNorm_nnreal w.maximalIdeal)).injective
    exact NNReal.coe_injective h
  · intro h
    exact congrArg (fun u => ((toNNReal (absNorm_ne_zero w.maximalIdeal) u):ℝ)) h

theorem tt_matrix_support (M : M₂) (r : ℕ) :
    integralMatrix w M r ↔ ∃ z : Kˣ, ttLocalTest Valued.v r ((z:K) • M) := by
  have hs (z : K) : ttLocalTest Valued.v r (z • M) ↔
      ‖z‖^2 * ‖M.det‖ = q^(-(r:ℝ)) ∧ ∀ i j, ‖z * M i j‖ ≤ 1 := by
    rw [ttLocalTest, ← tt_norm_val w, Matrix.det_smul, norm_mul, norm_pow,
      Fintype.card_fin]
    exact and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j =>
      (completion_le w.maximalIdeal (z*M i j)).symm)
  constructor
  · rintro ⟨z,hz,he⟩
    have hn : z ≠ 0 := by
      have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
      intro h
      rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at hz
      exact (Real.rpow_pos_of_pos hq _).ne hz
    exact ⟨Units.mk0 z hn,(hs z).mpr ⟨hz,he⟩⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,(hs z).mp hz⟩

theorem tt_spherical_indicator (t : K) (r : ℕ) :
    (fun p => sphericalMatrix w r (ttRegularMatrix t p)) =
      (ttSupport Valued.v t r).indicator (fun _ => (shellWeight w r : ℂ)) := by
  classical
  funext p
  simp only [sphericalMatrix,Set.indicator,ttSupport,Set.mem_setOf_eq,tt_matrix_support]

theorem tt_spherical_mass (ν : Measure Kˣ) [ν.IsHaarMeasure]
    (mass : ν (Units.val ⁻¹' unitShell w) = 1)
    (t : K) (ht : t ≠ 1) (A B : ℤ)
    (hu : Valued.v (t/(1-t)) = ttVal A) (hw : Valued.v (1+t/(1-t)) = ttVal B)
    (r : ℕ) :
    (∫ p, sphericalMatrix w r (ttRegularMatrix t p) ∂ν.prod ν) =
      (((r:ℤ)+A+1).toNat * ((r:ℤ)+B+1).toNat : ℂ) * (shellWeight w r : ℂ) := by
  -- As in HilbertMixedIdeleBorel and HilbertMixedUnitSigma, use the open embedding.
  letI : BorelSpace Kˣ := by
    constructor
    change MeasurableSpace.comap Units.val (localMeas _) = borel Kˣ
    rw [BorelSpace.measurable_eq (α := K), ← borel_comap,
      ← (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced]
  letI : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  letI : LocallyCompactSpace Kˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).locallyCompactSpace
  letI : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).IsDiscrete := by
    obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
    exact ⟨⟨p,hp⟩⟩
  have he : ttLayer (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) 0 = Units.val ⁻¹' unitShell w := by
    ext a
    change Valued.v (a:K) = ttVal 0 ↔ ‖(a:K)‖ = 1
    simpa using (tt_norm_val w a 0).symm
  have hm : MeasurableSet (ttLayer (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) 0) := by
    rw [he]
    exact (isClosed_eq continuous_norm continuous_const).measurableSet.preimage
      Units.continuous_val.measurable
  rw [tt_spherical_indicator]
  exact tt_support_integral Valued.v ht hu hw ν hm (he.symm ▸ mass) r _

end QuadraticTwists.Hilbert.Hecke
