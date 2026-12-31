import Manin.BigPlace

/-! Theorem 10.1. Deduce tightness of the image on the restricted
product from tightness at each place and summable weighted local tails. -/
namespace Manin
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {G ι : Type*} [MeasurableSpace G] [Countable ι]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
    (U : ∀ i, Set (Y i)) (μ : Measure G)
    (π : G → RestrictedProduct Y U cofinite) (V : ℝ → Set G)

theorem big_adelic_tight {a L m : ℝ} {b : ℕ}
    (ha : 0 ≤ a) (hL : 0 < L) (hm : 0 < m)
    (hmono : Monotone V) (hz : ∀ R, R < m → V R = ∅)
    (hf : ∀ R, μ (V R) ≠ ∞)
    (hV : Tendsto (fun B => μ.real (V B) / bigScale a b B) atTop (𝓝 L))
    (hl : ∀ i, BigProjectedTight μ (fun g => π g i) V)
    (s₀ : Finset ι) (hu : ∀ i ∉ s₀, IsCompact (U i))
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (d : ∀ i, i ∉ s₀ → BigPlace μ V ((fun g => π g i) ⁻¹' (U i)ᶜ) a (w i)) :
    BigProjectedTight μ π V := by
  have hv : Monotone (fun B => μ.real (V B)) :=
    fun _ _ h => measureReal_mono (hmono h) (hf _)
  obtain ⟨C,hC,h⟩ := big_volume_ratio ha hL hm hv
    (fun R hR => by rw [hz R hR,measureReal_empty]) hV
  apply big_projected_tight U μ π V s₀ hu (Eventually.of_forall hf) hl
    (fun i => mul_nonneg hC.le (hw i)) (hs.mul_left C)
  filter_upwards [h] with B hB i hi
  exact big_place_bound (d i hi) hC (hw i) hf hB

end Manin
