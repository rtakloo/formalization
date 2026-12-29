import HilbertAdjointLocalWeight
import HilbertLimits

/-! §29, lines 6975–6987. Keep the event fixed as R varies. A single
local-weight estimate controls both counts on each row. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology MeasureTheory QuadraticTwists.Moments
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 1400000

theorem adjoint_event_quarter (Ω T : ℕ → Finset ι) (sub : ∀ n, T n ⊆ Ω n)
    (m : ℝ → ℕ → ι → ℝ) (r : ℕ → ℝ) {b : ℝ} (hb : 0 < b)
    (err : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointEventError (Ω n) (r n) (m R n) < ε)
    (mass : ∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 b))
    (hit : ∀ᶠ R in atTop, Lower (fun n => ∑ i ∈ T n, m R n i) (b/4)) :
    Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 b) ∧
    Lower (fun n => r n * (T n).card) (b/4) ∧
    1/4 ≤ liminf (fun n => ((T n).card : ℝ) / (Ω n).card) atTop := by
  have tot : Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 b) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨R,hR,hM⟩ := ((err _ (half_pos he)).and mass).exists
    filter_upwards [hR,Metric.tendsto_nhds.mp hM _ (half_pos he)] with n h1 h2
    rw [Real.dist_eq] at h2 ⊢
    exact (abs_sub_le _ (∑ i ∈ Ω n, m R n i) _).trans_lt
      ((add_lt_add ((adjoint_event_le _ _ _ _ (Subset.refl _)).trans_lt h1) h2).trans_eq
        (add_halves ε))
  have low : Lower (fun n => r n * (T n).card) (b/4) := by
    intro p hp
    obtain ⟨q,hpq,hq⟩ := exists_between hp
    obtain ⟨R,hR,hT⟩ := ((err _ (sub_pos.mpr hpq)).and hit).exists
    filter_upwards [hR,hT q hq] with n h1 h2
    have h := (abs_lt.mp ((adjoint_event_le _ _ _ _ (sub n)).trans_lt h1)).1
    linarith only [h,h2]
  refine ⟨tot,low,?_⟩
  rw [show b/4 = b*(1/4) by ring] at low
  have ratio := lower_ratio low tot hb
  have hu (n : ℕ) : ((T n).card:ℝ) / (Ω n).card ≤ 1 := by
    by_cases h : (Ω n).card = 0
    · simp [h]
    rw [div_le_iff₀ (by positivity : 0 < ((Ω n).card:ℝ)),one_mul]
    exact_mod_cast card_le_card (sub n)
  apply (le_liminf_iff (isBoundedUnder_of_eventually_le
    (Eventually.of_forall hu)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall
      (fun n => by positivity : ∀ n, 0 ≤ ((T n).card:ℝ) / (Ω n).card)))).mpr
  intro p hp
  filter_upwards [ratio p hp,tot.eventually_const_lt hb] with n hn ht
  have hr : r n ≠ 0 := left_ne_zero_of_mul ht.ne'
  simpa only [mul_div_mul_left _ _ hr] using hn

def adjointQuarterRow (E : Finset P) (c H D M C R K : ℝ) (e : ℝ → ℝ)
    (k : V → ℕ) (Ω : Finset ι) (b : ι → Finset P → ℝ) (Z : ℝ) : Prop :=
    (∀ v, 4 ≤ k v) ∧ (∏ v, (k v:ℝ)) = K ∧ Z ≠ 0 ∧
    ∃ (X : Finset ι) (a : ι → P → ℂˣ) (W : ι → ℝ),
    X ⊆ Ω ∧ (X.card:ℝ) ≤ H * K^(1/16:ℝ) ∧
    (∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1) ∧
    let d := fun i => adjointMass (b i) Z E
    let l := fun i => wwEulerCoeff E (fun w => (a i w:ℂ))
    let r := c / (∏ v, ((k v:ℝ)-1))
    (∀ i ∈ Ω, 0 ≤ d i) ∧ (∑ i ∈ Ω, d i) ≤ M ∧ (∀ i ∈ Ω, d i * W i = r) ∧
    (∀ i ∈ X, d i ≤ D * log K / K^(1/8:ℝ)) ∧
    (∀ U : Finset I, U ⊆ awayIdeals (mixedPrimeSet E) (K^(1/4:ℝ)) →
      ∀ y : I → ℂ, ∑ i ∈ Ω, d i * ‖∑ m ∈ U, y m * l i m‖^2 ≤
        C * ∑ m ∈ U, ‖y m‖^2) ∧
    (∀ i ∈ Ω \ X, ‖(W i:ℂ) - ∑ m ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)),
      adjointSmoothCoeff K m * l i (m^2)‖ ≤ e K) ∧
    ∃ (g : ∀ i ∈ Ω, ∀ w ∈ adjointCutoff E R \ E, AdjointGoodData w) (A : ι → P → ℝ),
    (∀ i hi w hw, a i w = (g i hi w hw).α) ∧
    (∀ i ∈ Ω, ∀ w ∈ adjointCutoff E R \ E, let t := (↑(adjointQ w) : ℂ)⁻¹
                                           let z := (a i w:ℂ)
                                           (A i w : ℂ) = ((1-z^2*t)*(1-t)*(1-(z⁻¹)^2*t))⁻¹) ∧
    (∀ i (hi : i ∈ Ω), ∀ T, E ⊆ T → T ⊆ adjointCutoff E R →
      ∀ w (h : w ∈ adjointCutoff E R \ E), w ∉ T →
      ∃ (U : ℝ) (τ : fieldAt w → ℂ) (n : ℕ) (L : TracePlace w τ n) (σ : L.D.Ω),
      (1 = U * b i T * (∫ y, ‖adjointNewvector w (g i hi w h).T (g i hi w h).u y‖^2
        ∂(g i hi w h).ν)) ∧
      (1 = U * b i (insert w T) * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν)))

theorem adjoint_quarter_transfer (E : Finset P) (c H D M C B : ℝ)
    (hc : 0 ≤ c) (hD : 0 ≤ D)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ B * Y)
    (e : ℝ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop) (k : ℕ → V → ℕ)
    (Ω T : ℕ → Finset ι) (sub : ∀ n, T n ⊆ Ω n)
    (b : ℕ → ι → Finset P → ℝ) (Z : ℕ → ℝ) {bΩ : ℝ} (hb : 0 < bΩ)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointQuarterRow E c H D M C R (K n) e (k n) (Ω n) (b n) (Z n)) :
    let m := fun R n i => adjointMass (b n i) (Z n) (adjointCutoff E R)
    let r := fun n => c / (∏ v, ((k n v:ℝ)-1))
    (∀ᶠ R in atTop, Tendsto (fun n => ∑ i ∈ Ω n, m R n i) atTop (𝓝 bΩ)) →
    (∀ᶠ R in atTop, Lower (fun n => ∑ i ∈ T n, m R n i) (bΩ/4)) →
    Tendsto (fun n => r n * (Ω n).card) atTop (𝓝 bΩ) ∧
    Lower (fun n => r n * (T n).card) (bΩ/4) ∧
    1/4 ≤ liminf (fun n => ((T n).card : ℝ) / (Ω n).card) atTop := by
  intro m r mass hit
  refine adjoint_event_quarter Ω T sub m r hb ?_ mass hit
  intro ε hε
  filter_upwards [rows,adjoint_local_weight E c H D M C B hc hD count e he hε] with R hr hR
  filter_upwards [hr,hK.eventually hR] with n hn ht
  obtain ⟨hmin,hprod,hZ,X,a,W,hsub,hX,ha,hd,hm,hw,hi,sieve,smooth,g,A,hg,hA,hlocal⟩ := hn
  exact ht (k n) hmin hprod ι (Ω n) X hsub hX a ha (b n) (Z n) W hZ hd hm hw hi
    sieve smooth g hg A hA hlocal

end QuadraticTwists.Hilbert.Hecke
