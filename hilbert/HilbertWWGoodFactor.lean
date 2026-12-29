import HilbertLocalWW
import HilbertOrbitProjection

/-! §25. Normalize a good-place test including a scalar phase. The determinant
relation |d|² |b| = q^(−r) is applied before taking the square root. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable {K O R : Type} [Field K] [CommRing O] [CommRing R] [Fintype R]
  [MeasurableSpace K] [MeasurableAdd (K × K)] {μ : Measure (K × K)} [μ.IsAddLeftInvariant]

theorem good_ww_factor (ι : O →+* K) (hi : Function.Injective ι)
    (π : O →+* R) (lift : R → O) (hl : ∀ a, π (lift a) = a)
    (d c : O) (hd : ι d ≠ 0) (ker : ∀ a, π a = 0 ↔ d ∣ a)
    (b : K) (hc : ι c = ι d ^ 2 * b)
    (u : R) (r j q : ℕ) (hq : 1 < q) (card : Fintype.card R = q^j)
    (ord : R → ℕ) (val : ∀ x, x ∣ π c → ord x ≤ min r j)
    (gen : ∀ x, Associated x (u ^ ord x))
    (hm : MeasurableSet (plane ι)) (hv : μ (plane ι) ≤ 1)
    (f : K × K → ℂ) (hf : AEStronglyMeasurable f μ) (hb : ∀ z, ‖f z‖ ≤ 1)
    (hs : ∀ z, f z ≠ 0 → ∀ i l, ∃ a, ι a = ι d * cell z.1 z.2 b i l)
    (absK : K → ℝ) (hdv : absK (ι d) = (q:ℝ)^(-(j:ℝ)))
    (hdet : absK (ι d)^2 * absK b = (q:ℝ)^(-(r:ℝ)))
    (α : ℂ) (hα : ‖α‖ = (q:ℝ)^(-(r:ℝ)/2))
    (a : K × K → ℂ) (ha : a =ᵐ[μ] fun z => α * f z) :
    Integrable a μ ∧ massIntegral μ a ≤ ((r:ℝ)+1)*Real.sqrt (absK b) := by
  obtain ⟨hi',h⟩ := local_ww_integral ι hi π lift hl d c hd ker b hc u r j q hq card
    ord val gen hm hv f hf hb hs
  have hp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he : absK b = (q:ℝ)^(2*(j:ℝ)-r) := by
    rw [hdv] at hdet
    apply mul_left_cancel₀ (show ((q:ℝ)^(-(j:ℝ)))^2 ≠ 0 by positivity)
    rw [hdet,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have hn : (fun z => ‖a z‖) =ᵐ[μ] fun z => ‖α‖ * ‖f z‖ := by
    filter_upwards [ha] with z hz
    rw [hz,norm_mul]
  refine ⟨(hi'.const_mul α).congr ha.symm,?_⟩
  rw [massIntegral,integral_congr_ae hn,integral_const_mul,hα,he,Real.sqrt_eq_rpow,
    ← Real.rpow_mul hp.le,show (2*(j:ℝ)-r)*(1/2) = j-(r:ℝ)/2 by ring]
  exact h

end QuadraticTwists.Hilbert.Hecke
