import Manin.BigAdelic
import Manin.BigAsymptotic
import Manin.BigLocalTight
import Manin.BigCritical

/-! Theorem 10.1. Count points on a specified open set by the fibers
that meet it. Apply both steps of truncation with the height itself,
the critical exponent and the number of critical components. -/
namespace Manin
open MeasureTheory Set Filter Topology Asymptotics
open scoped ENNReal

variable {ι : Type*} [Countable ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, OpensMeasurableSpace (Y i)]
    (U : ∀ i, Set (Y i))
    {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)
    {G X T : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
    [DecidableEq T] [Nonempty T]
    (μ : Measure G) [μ.IsMulLeftInvariant] (i : X → G) (q : X → T)
    (j : T → RestrictedProduct Y U cofinite) (π : G → RestrictedProduct Y U cofinite)
    (r : RestrictedProduct Y U cofinite → G → RestrictedProduct Y U cofinite)
    (Ω : Set G) (H : G → ℝ) (A : ℝ → Finset X) (c : T → ℝ) (W : T → ℝ → ℝ)

def bigBall (H : G → ℝ) (B : ℝ) : Set G := {x | H x ≤ B}

theorem big_application {m K L : ℝ}
    (hℓ : ∀ z, 0 < ℓ z) (hκ : ∀ z, 0 < κ z)
    (hm : 0 < m) (hmin : ∀ g, m ≤ H g)
    (hA : ∀ B x, x ∈ A B ↔ H (i x) ≤ B)
    (hr : Continuous (Function.uncurry r))
    (he : ∀ x k, r (π (i x * k)) k = j (q x))
    (hj : ∀ C, IsCompact C → (j ⁻¹' C).Finite)
    (hk : IsCompact (closure Ω)) (ho : MeasurableSet Ω) (hf : μ Ω ≠ ∞) (hp : 0 < μ.real Ω)
    (hd : Pairwise fun x y => Disjoint (bigPackingTranslate i Ω x) (bigPackingTranslate i Ω y))
    (hK : 0 < K) (hdist : ∀ x, ∀ k ∈ Ω, H (i x * k) ≤ K * H (i x))
    (hfin : ∀ R, μ (bigBall H R) ≠ ∞)
    (hL : 0 < L)
    (hV : Tendsto (fun B => μ.real (bigBall H B) / bigScale (bigA ℓ κ) (bigB ℓ κ) B)
      atTop (𝓝 L))
    (P : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (P v)]
    [∀ v, Measure.InnerRegularCompactLTTop (P v)]
    (hπ : ∀ v, Measurable (fun g => π g v))
    (hl : ∀ v, ∀ f : Y v → ℝ, Continuous f → HasCompactSupport f → (∀ z, 0 ≤ f z) →
      Tendsto (fun B => (∫ g in bigBall H B, f (π g v) ∂μ) / μ.real (bigBall H B)) atTop
        (𝓝 (∫ z, f z ∂P v)))
    (s₀ : Finset ι) (hu : ∀ v ∉ s₀, IsCompact (U v))
    {w : ι → ℝ} (hw : ∀ v, 0 ≤ w v) (hs : Summable w)
    (d : ∀ v, v ∉ s₀ →
      BigPlace μ (bigBall H) ((fun g => π g v) ⁻¹' (U v)ᶜ) (bigA ℓ κ) (w v))
    (hc : ∀ y, 0 < c y)
    (hW : ∀ y, Tendsto (fun B => W y B / bigScale (bigA ℓ κ) (bigB ℓ κ) B) atTop (𝓝 (c y)))
    (hN : ∀ y, Tendsto (fun B => ((A B).filter fun x => q x = y).card / W y B)
      atTop (𝓝 1)) :
    Summable c ∧ 0 < ∑' y, c y ∧
      (fun B => ((A B).card : ℝ)) ~[atTop]
        (fun B => (∑' y, c y) * bigScale (bigA ℓ κ) (bigB ℓ κ) B) := by
  have ht := big_adelic_tight U μ π (bigBall H) (bigA_pos hℓ hκ).le hL hm
    (fun _ _ h _ hx => le_trans hx h)
    (fun _ h => eq_empty_of_forall_not_mem fun x hx => (not_le.mpr h) ((hmin x).trans hx))
    hfin hV (fun v => big_local_tight_of_integrals μ (hπ v) (bigBall H)
      (Eventually.of_forall hfin) (P v) (hl v)) s₀ hu hw hs d
  apply big_count_asymptotic i q j π r Ω μ A (bigBall H) c W hr he hj hk ho hf hp hd
    hK _ (Eventually.of_forall hfin) hL hV ht hc hW hN
  exact Eventually.of_forall fun B x hx k hy =>
    (hdist x k hy).trans (mul_le_mul_of_nonneg_left ((hA B x).mp hx) hK.le)

end Manin
