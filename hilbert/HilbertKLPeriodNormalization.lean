import HilbertKLPacketPeriods
import HilbertMellinPeriod

/-! §24 and §25 (coeff, divisions). The height bands can be taken
from the absolute logarithm of the idele norm. Their bounded masses
and decay on both ends are explicit inputs. The Whittaker and Mellin
identifications use the Eulerian and unfolding inputs of coefficient_pair. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal

theorem kl_band_integrable {Y : Type} [MeasurableSpace Y]
    (dm : Measure Y) (f : Y → ℂ) (hf : AEStronglyMeasurable f dm)
    (bands : ℕ → Set Y) (cover : (⋃ k, bands k) = Set.univ)
    (meas : ∀ k, MeasurableSet (bands k))
    (M D : ℝ) (hd : 0 ≤ D)
    (vol : ∀ k, dm (bands k) ≤ ENNReal.ofReal M)
    (decay : ∀ k, ∀ y ∈ bands k, ‖f y‖ ≤ D * (1/2 : ℝ)^k) :
    Integrable f dm := by
  have fin (k) : dm (bands k) < ⊤ := (vol k).trans_lt ENNReal.ofReal_lt_top
  rw [← integrableOn_univ,← cover]
  refine integrableOn_iUnion_of_summable_integral_norm (fun k => ?_) ?_
  · haveI : IsFiniteMeasure (dm.restrict (bands k)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]; exact fin k⟩
    refine (integrable_const (D * (1/2 : ℝ)^k)).mono' hf.restrict ?_
    filter_upwards [ae_restrict_mem (meas k)] with y hy
    exact decay k y hy
  · have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).mul_left (D * (ENNReal.ofReal M).toReal)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_) h
    rw [← Real.norm_of_nonneg (integral_nonneg (μ:=dm.restrict (bands k)) (f:=fun y => ‖f y‖)
      fun _ => norm_nonneg _)]
    refine (norm_setIntegral_le_of_norm_le_const (fin k)
      (fun y hy => (norm_norm (f y)).trans_le (decay k y hy))).trans ?_
    rw [mul_right_comm D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (vol k)) hd) (by positivity)

attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar finiteGroupTop
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [MeasurableSpace (mellinClass F)]
    (dm : Measure (mellinClass F)) (φ : TraceQuotient F → ℂ)

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (h : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
    (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
    (shell : ∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y)
variable (R : InfinitePlace F → RealPGL → ℂ) (l : InfinitePlace F → ℕ)
    (hl : ∀ v, 0 < l v)
    (profile : ∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker (l v) y)
    (ν : ∀ w : {w : FinitePlace F // w ∉ E}, Measure (fieldAt w.val)) (α β : {w : FinitePlace F // w ∉ E} → ℂ) (B : ℝ)
    (hlocal : ∀ w : {w : FinitePlace F // w ∉ E}, ∀ u : ℂ, B < u.re →
      goodMellin w.val (W w.val) (ν w) (u - 1/2) = goodEuler w.val (α w) (β w) u)
    (det : ∀ w, α w * β w = 1)
    (Lfin : ℂ → ℂ)
    (hprod : ∀ u : ℂ, B < u.re →
      HasProd (fun w : {w : FinitePlace F // w ∉ E} => goodEuler w.val (α w) (α w)⁻¹ u) (Lfin u))
    (ψ : AdeleRing (𝓞 F) F → ℂ) (μ : Measure (AdeleRing (𝓞 F) F))
    (A : Set (AdeleRing (𝓞 F) F))
    (good : ∀ w ∉ E, ∀ k ∈ unitAt w, W w k = 1)
    (hp : Differentiable ℂ (mellinPeriod dm φ))
    (hf : Differentiable ℂ Lfin)
    (C : ℝ)
    (unfoldingLaw : ∀ r : ℂ, (∀ g : TraceGroup F, whittakerAxis ψ μ A φ g =
        r * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) →
      ∀ u : ℂ, C < u.re →
        mellinPeriod dm φ (u - 1/2) = r * mellinProduct E τ L W R ν (u - 1/2))

include h hD shell hl profile hlocal det hprod hp hf unfoldingLaw good in
theorem kl_line_normalization
    (eulerian : ∃ ρ : ℂ, ∀ g : TraceGroup F, whittakerAxis ψ μ A φ g =
        ρ * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v)))
    (n : InfinitePlace F → ℕ) (hn : ∀ v, 3 ≤ n v)
    (hm : AEStronglyMeasurable (fun y => φ (mellinPoint (F:=F) y)) dm)
    (bands : ℕ → Set (mellinClass F)) (cover : (⋃ k, bands k) = Set.univ)
    (meas : ∀ k, MeasurableSet (bands k))
    (M D : ℝ) (hd : 0 ≤ D) (vol : ∀ k, dm (bands k) ≤ ENNReal.ofReal M)
    (decay : ∀ k, ∀ y ∈ bands k, ‖φ (mellinPoint (F:=F) y)‖ ≤ D * (1/2 : ℝ)^k) :
    let T := fun y => φ (mellinPoint (F:=F) y)
    let W₀ := ∫ x in A, conj (ψ x) * φ (traceAxis E τ L x) ∂μ
    let coeff := W₀ / (spectralExp F : ℂ)
    Integrable T dm ∧
    (∫ y, T y ∂dm) = coeff * (spectralGamma l : ℂ) * Lfin (1/2) ∧
    (∫ y, T y ∂dm) * conj W₀ / (↑(spectralDen E n * spectralGamma l * spectralExp F) : ℂ) =
      (spectralMass E n coeff : ℂ) * Lfin (1/2) := by
  intro T W₀ coeff
  obtain ⟨r,⟨hw,ht⟩,_⟩ := coefficient_pair dm φ E τ L σ h hD W shell R l hl profile ν
    α β B hlocal det Lfin hprod ψ μ A good hp hf C unfoldingLaw eulerian
  have eq : coeff = r := (div_eq_iff (Complex.ofReal_ne_zero.mpr (spectralExp_pos F).ne')).mpr hw
  rw [eq]
  exact ⟨kl_band_integrable dm T hm bands cover meas M D hd vol decay, ht,
    spectralDivision_TW E n hn l hl r W₀ _ _ hw ht⟩

theorem kl_active_period_sum {ι : Type} (active : Finset ι)
    (A lam T W H : ι → ℂ) (d J : ℂ)
    (hj : J = ∑ i ∈ active, A i * lam i * (T i * conj (W i)))
    (hp : ∀ i ∈ active, T i * conj (W i) / d = H i) :
    J / d = ∑ i ∈ active, A i * lam i * H i := by
  rw [hj,sum_div]
  exact sum_congr rfl fun i hi => by rw [mul_div_assoc,hp i hi]

end QuadraticTwists.Hilbert.Hecke
