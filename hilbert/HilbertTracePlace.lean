import HilbertTraceModel
import HilbertConjugateHomeo

/-! §§23–25. Convert a simultaneous local test on the normalized
Kirillov model into the conjugated projective matrix function. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar

structure TracePlace (τ : K → ℂ) (d : ℕ) where
  D : TestDual
  ψ : K → ℂ
  P : KirillovAction w D ψ
  h : ∀ σ, D.X σ
  H : AmbientModel w D ψ P h
  homeo : IsHomeomorph H.e
  [mo : MeasurableSpace D.Ω]
  pl : Measure D.Ω
  hp : PlancherelLaw D pl
  B : SpectralTest D h
  Δ : K
  hd : ‖Δ‖ = q^d
  hψ : ∀ x, ψ x = τ (Δ*x)
  dilate : ∀ σ (y : K) (hy : y ≠ 0) z,
    P.W σ (D.ρ σ (H.e (projAt w ⟨diagAt w y,by simp [diagAt,Matrix.det_fin_two,hy]⟩))⁻¹ (h σ)) z =
      P.W σ (h σ) (z/y)

attribute [instance] TracePlace.mo
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)

def placeModel := traceModel w L.D L.ψ L.P L.h L.H L.pl L.hp L.B τ L.Δ L.hd L.hψ

def placeHomeo : ProjectiveAt w ≃ₜ L.D.G :=
  (conjugateHomeo w L.Δ (delta_ne w (placeModel w L))).trans
    (IsHomeomorph.homeomorph L.H.e L.homeo)

def placeTest := L.B.f ∘ placeHomeo w L

theorem place_regular : Continuous (placeTest w L) ∧ HasCompactSupport (placeTest w L) :=
  ⟨L.B.smooth.1.continuous.comp (placeHomeo w L).continuous,
    L.B.smooth.2.comp_homeomorph (placeHomeo w L)⟩

def placeRealization (t : LocalTests F) (ht : t.test w = placeTest w L) :
    TestRealization w (placeModel w L) t where
  e := L.H.e
  mul := L.H.mul
  unip := L.H.unip
  test := fun g => congrFun ht g

theorem place_dilation (t : LocalTests F) (ht : t.test w = placeTest w L) :
    dilationLaw w (placeModel w L) (placeRealization w L t ht) := by
  intro σ y hy z
  let c := Real.sqrt (q^d)
  change normalizedKirillov c⁻¹ L.Δ⁻¹ (L.P.W σ (L.D.ρ σ
    (L.H.e (projAt w ⟨diagAt w y,by simp [diagAt,Matrix.det_fin_two,hy]⟩))⁻¹ (L.h σ))) z =
      normalizedKirillov c⁻¹ L.Δ⁻¹ (L.P.W σ (L.h σ)) (z/y)
  rw [normalizedKirillov,normalizedKirillov,L.dilate σ y hy,← mul_div_assoc]

theorem place_normalized_character (hc : BallConductor (F:=F) w τ d) :
    BallConductor (F:=F) w L.ψ 0 := by
  rw [funext L.hψ]
  exact normalized_conductor w hc L.Δ L.hd

/-- Returning to the normalized multiplicative measure cancels both
different factors, even at d = 0. -/
theorem place_torus_measure : torusMeasure w (placeModel w L) = L.P.ν := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  let c := Real.sqrt (q^d)
  have hc : 0 < c := Real.sqrt_pos.mpr (pow_pos hq d)
  change ENNReal.ofReal c • (ENNReal.ofReal c⁻¹ • L.P.ν) = _
  rw [smul_smul,← ENNReal.ofReal_mul hc.le,mul_inv_cancel₀ hc.ne',ENNReal.ofReal_one,one_smul]

/-- The torus integrand uses zero extension at the origin. Its
integral uses the measure of the original normalized model and
the corresponding spectral integral uses the supplied Plancherel law. -/
theorem place_integral (t : LocalTests F) (ht : t.test w = placeTest w L) :
    let f := torusValue w (placeModel w L) (placeRealization w L t ht)
    Integrable f L.P.ν ∧ Integrable L.B.A L.pl ∧
      (∫ y, f y ∂L.P.ν) = L.B.f 1 ∧ L.B.f 1 = ((∫ σ, L.B.A σ ∂L.pl : ℝ):ℂ) := by
  let M := placeModel w L
  let R := placeRealization w L t ht
  have ha := place_dilation w L t ht
  have hi := spectral_real L.D L.h L.pl L.H.unit L.hp L.B
  have he := (torus_scalar w M R ha).1
  rw [torusMass,place_torus_measure] at he
  refine ⟨?_,hi.1,he,hi.2⟩
  have hm : L.P.ν (unitShell w) < ⊤ := by
    rw [← Measure.restrict_apply_univ,L.H.density,Measure.smul_apply,
      Measure.restrict_apply_univ,smul_eq_mul]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact measure_lt_top_mono (by rw [shell_diff]; exact Set.diff_subset)
      (isCompact_closedBall (0:K) 1).measure_lt_top
  have hv : Integrable ((unitShell w).indicator (fun _ => (1:ℂ))) L.P.ν :=
    (integrableOn_const.mpr (Or.inr hm)).integrable_indicator (shell_meas w)
  exact (hv.mul_const _).congr
    (Filter.Eventually.of_forall fun y => (torus_profile w M R ha y).symm)

end QuadraticTwists.Hilbert.Hecke
