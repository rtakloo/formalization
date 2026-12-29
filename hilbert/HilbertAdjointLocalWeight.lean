import HilbertAdjointExceptionalMass
import HilbertAdjointGoodMean
import HilbertAdjointSharpCutoff

/-! §29, lines 6905–6919 and 6960–6982. Split the weighted discrepancy
before taking the maximum over events. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)

theorem adjoint_exceptional_abs (S : Finset P) (R K c H D : ℝ)
    (hk : 3 ≤ K) (hc : 0 ≤ c) (hd : 0 ≤ D)
    (k : V → ℕ) (hmin : ∀ v, 4 ≤ k v) (hK : ∏ v, (k v:ℝ) = K)
    (X : Finset ι) (hX : (X.card:ℝ) ≤ H * K^(1/16:ℝ))
    (d W : ι → ℝ) (x : ι → P → ℝ)
    (hp : ∀ i ∈ X, 0 ≤ d i)
    (hw : ∀ i ∈ X, d i * W i = c / (∏ v, ((k v:ℝ)-1)))
    (hi : ∀ i ∈ X, d i ≤ D * log K / K^(1/8:ℝ))
    (ht : ∀ i ∈ X, ∀ w ∈ adjointCutoff S R \ S, |x i w| ≤ 2) :
    ∑ i ∈ X, d i * |W i - adjointCorrection S R (x i)| ≤
      (H * c * 2^Fintype.card V) / K^(15/16:ℝ) +
      (H * D * adjointCutoffCap S R) * (log K / K^(1/16:ℝ)) := by
  obtain ⟨_,h1,_,h2⟩ := adjoint_exceptional_mass S R K c H D hk hc hd k hmin hK X hX
    d W x hp hw hi ht
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i h => ?_
  have hw' : 0 ≤ d i * W i := by
    rw [hw i h]
    exact div_nonneg hc (prod_nonneg fun v _ => sub_nonneg.mpr (by
      exact_mod_cast (show 1 ≤ k v from le_trans (by decide) (hmin v))))
  have hP : 0 ≤ d i * adjointCorrection S R (x i) := by
    refine mul_nonneg (hp i h) (prod_nonneg fun w u => ?_)
    exact (adjoint_weight_bound _ _
      (by unfold adjointQ; exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
      (ht i h w u)).1.le
  conv => lhs; lhs; rw [← abs_of_nonneg (hp i h)]
  rw [← abs_mul,mul_sub]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hw',abs_of_nonneg hP])

/- The smooth approximation is required only off X. No approximation
hypothesis is imposed on the sharp product at fixed R. -/
set_option maxHeartbeats 1100000 in
theorem adjoint_local_weight (E : Finset P) (c H D M C B : ℝ)
    (hc : 0 ≤ c) (hD : 0 ≤ D)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ B * Y)
    (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ K : ℝ in atTop,
    ∀ (k : V → ℕ), (∀ v, 4 ≤ k v) → (∏ v, (k v:ℝ)) = K →
    ∀ (ι : Type) (Ω X : Finset ι), X ⊆ Ω → (X.card:ℝ) ≤ H * K^(1/16:ℝ) →
    ∀ (a : ι → P → ℂˣ), (∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1) →
    ∀ (b : ι → Finset P → ℝ) (Z : ℝ) (W : ι → ℝ), Z ≠ 0 →
    let d := fun i => adjointMass (b i) Z E
    let l := fun i => wwEulerCoeff E (fun w => (a i w:ℂ))
    let r := c / (∏ v, ((k v:ℝ)-1))
    (∀ i ∈ Ω, 0 ≤ d i) → (∑ i ∈ Ω, d i) ≤ M → (∀ i ∈ Ω, d i * W i = r) →
    (∀ i ∈ X, d i ≤ D * log K / K^(1/8:ℝ)) →
    (∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
      ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * l i m‖^2 ≤
        C * ∑ m ∈ U, ‖y m‖^2) →
    (∀ i ∈ Ω \ X, ‖(W i:ℂ) - ∑ m ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)),
      adjointSmoothCoeff K m * l i (m^2)‖ ≤ e K) →
    ∀ (g : ∀ i ∈ Ω, ∀ w ∈ adjointCutoff E R \ E, AdjointGoodData w),
    (∀ i hi w hw, a i w = (g i hi w hw).α) →
    ∀ A : ι → P → ℝ,
    (∀ i ∈ Ω, ∀ w ∈ adjointCutoff E R \ E, let t := (↑(adjointQ w) : ℂ)⁻¹
                                           let z := (a i w:ℂ)
                                           (A i w : ℂ) = ((1-z^2*t)*(1-t)*(1-(z⁻¹)^2*t))⁻¹) →
    (∀ i (hi : i ∈ Ω), ∀ T, E ⊆ T → T ⊆ adjointCutoff E R →
      ∀ w (h : w ∈ adjointCutoff E R \ E), w ∉ T →
      ∃ (U : ℝ) (τ : fieldAt w → ℂ) (n : ℕ) (L : TracePlace w τ n) (σ : L.D.Ω),
      (1 = U * b i T * (∫ y, ‖adjointNewvector w (g i hi w h).T (g i hi w h).u y‖^2
        ∂(g i hi w h).ν)) ∧
      (1 = U * b i (insert w T) * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν))) →
    adjointEventError Ω r (fun i => adjointMass (b i) Z (adjointCutoff E R)) < ε := by
  have hgood := adjoint_good_mean (mixedPrimeSet E) id tendsto_id M C B count
    (adjoint_base_primes E) (fun _ => e) (adjointSharpError E)
    (Eventually.of_forall fun _ => he) (Eventually.of_forall (adjoint_sharp_error_limit E))
    (half_pos hε)
  filter_upwards [hgood] with R hR
  have h1 := (tendsto_const_nhds (x:=H*c*2^Fintype.card V)).div_atTop
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 15/16))
  have h2 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).tendsto_div_nhds_zero.const_mul
    (H*D*adjointCutoffCap E R)
  have h3 := h1.add h2
  rw [mul_zero,add_zero] at h3
  filter_upwards [hR,h3.eventually_lt_const (half_pos hε),eventually_ge_atTop (3:ℝ)] with K hg hx hk
  intro k hmin hK ι Ω X sub hX a ha b Z W hZ d l r hd hm hw hi sieve smooth g hga A hA hn
  let x := fun i w => 2*(a i w:ℂ).re
  let p := fun i => adjointCorrection E R (x i)
  have ht (i) (h : i ∈ X) (w) (u : w ∈ adjointCutoff E R \ E) : |x i w| ≤ 2 := by
    unfold x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by norm_num)
      ((Complex.abs_re_le_norm _).trans_eq (ha i (sub h) w (mem_sdiff.mp u).2))
  have ex := (adjoint_exceptional_abs E R K c H D hk hc hD k hmin hK X hX d W x
    (fun i h => hd i (sub h)) (fun i h => hw i (sub h)) hi ht).trans_lt hx
  have good := hg ι Ω (Ω \ X) sdiff_subset d hd hm l sieve
    (fun i => (W i:ℂ)) (fun i => (p i:ℂ)) smooth
    (fun i h => adjoint_sharp_error_bound E R K (by linarith) (a i) (ha i (mem_sdiff.mp h).1))
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at good
  refine lt_of_le_of_lt (adjoint_event_error Ω E R g x A
    (fun i h w u => by unfold x; rw [hga i h w u])
    (fun i h w u => by simpa only [hga i h w u] using hA i h w u)
    b Z r W hZ hd hw hn) ?_
  rw [← sum_sdiff sub]
  exact (add_lt_add good ex).trans_eq (add_halves ε)

end QuadraticTwists.Hilbert.Hecke
