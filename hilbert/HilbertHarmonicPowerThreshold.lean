import HilbertHarmonicLocalQuarter

/-! §22, lines 5059–5071, and §29, lines 6978–6986.
The last sentence of the main theorem. With h(K) = e √(log log K) the
threshold b_h(K) is exactly (log K)^(−1/2−e) once log K ≥ 1, and
h(K) → ∞. The event of nonvanishing contains this threshold event.
Both quarter bounds are stated on the original family ρ. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 200000

theorem central_threshold_power {K e : ℝ} (hK : 1 ≤ Real.log K) :
    centralThreshold K (e * √(Real.log (Real.log K))) = Real.log K ^ (-1/2-e : ℝ) := by
  have hpos : 0 < Real.log K := zero_lt_one.trans_le hK
  have hx : 0 ≤ Real.log (Real.log K) := Real.log_nonneg hK
  unfold centralThreshold
  rw [show -(e * √(Real.log (Real.log K))) * √(Real.log (Real.log K)) =
      Real.log (Real.log K) * (-e) by
    rw [neg_mul,mul_assoc,Real.mul_self_sqrt hx]; ring,
    ← Real.rpow_def_of_pos hpos,Real.sqrt_eq_rpow,← Real.rpow_sub hpos]
  congr 1
  ring

theorem central_threshold_power_tendsto {K : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => e * √(Real.log (Real.log (K n)))) atTop atTop := by
  have hz : Tendsto (fun n => √(Real.log (Real.log (K n)))) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hK))
  exact hz.const_mul_atTop he

theorem liminf_ratio_mono {ι : Type} (T U ρ : ℕ → Finset ι)
    (hT : ∀ᶠ n in atTop, T n ⊆ U n) (hU : ∀ n, U n ⊆ ρ n) {q : ℝ}
    (h : q ≤ liminf (fun n => ((T n).card : ℝ) / (ρ n).card) atTop) :
    q ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop := by
  refine h.trans (liminf_le_liminf ?_ ?_ ?_)
  · filter_upwards [hT] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hn) (Nat.cast_nonneg _)
  · exact isBoundedUnder_of ⟨0,fun n => by positivity⟩
  · refine (isBoundedUnder_of ⟨1,fun n => ?_⟩ :
      IsBoundedUnder (· ≤ ·) atTop fun n => ((U n).card : ℝ) / (ρ n).card).isCoboundedUnder_ge
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_card (hU n)) (Nat.cast_nonneg _)

variable {F ι : Type} [Field F] [NumberField F]
variable {τ : ∀ v : FinitePlace F, fieldAt v → ℂ} {d : FinitePlace F → ℕ}
    (L : ∀ v, TracePlace v (τ v) (d v)) (D : ∀ v, MixedFamily v (L v))
    (component : ∀ v, ℕ → ι → (L v).D.Ω)
    (E : Finset (FinitePlace F)) (twist : ∀ v, (L v).D.Ω → (L v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c₀ : FinitePlace F → ℕ) (η : ℕ → ℝ)
    (ε : ℝ) (σ : FinitePlace F → ℝ) (adm : ℕ → ι → Prop)
    (hc₀ : ∀ v, BallConductor (F:=F) v (τ v) (d v))
    (he : ∀ n, 0 ≤ η n) (ht : Tendsto η atTop (𝓝 0))
    (tests : ∀ v n, localTestConclusion (L v).D (D v).label (L v).h
      (twist v) (r v) (c₀ v) (Q v) (η n))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sph : ∀ v ∉ E, ∀ x, Q v (twistPair (D v).label (twist v) x) ↔ ((D v).label x).1 = 0)
    (hs : ∀ v ∈ E, ∀ x, Q v (twistPair (D v).label (twist v) x) →
      labelSign ((D v).label x).2 = σ v)
    (sign : ε * (∏ v ∈ E, σ v) = 1)
include hc₀ he ht tests norm sph hs sign

theorem harmonic_power_threshold_quarter (c H J C A₀ M B₀ G : ℝ) (d₀ : ℕ)
    (hA : 0 ≤ A₀) (hm : 0 ≤ M) (hB : 0 ≤ B₀) (hG : 0 < G)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    {κ A δ : ℝ} (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 0 ≤ A)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ A * Y ^ (1 - δ))
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (k : ℕ → InfinitePlace F → ℕ) (Ω ρ : ℕ → Finset ι)
    (b : ℕ → ι → Finset (FinitePlace F) → ℝ) (D₀ : ℕ → ℝ)
    (pos : ∀ v ∈ E, 0 < (L v).pl.real {x | Q v (twistPair (D v).label (twist v) x)})
    (localPacket : ∀ n i, i ∈ Ω n ↔ adm n i ∧ ∀ v,
      Q v (twistPair (D v).label (twist v) (component v n i)))
    (Z W : ℕ → ι → ℂ) (tw : ℕ → ι → ι)
    (htw : ∀ n, Function.Involutive (tw n))
    (packet : ∀ n i, i ∈ ρ n ↔ tw n i ∈ Ω n)
    (central : ∀ n, ∀ i ∈ ρ n, Z n (tw n i) = W n i)
    (rows : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      adjointAnalyticRow E c C H J A₀ M B₀ G R (K n) d₀ (k n) (Ω n) (b n) (D₀ n))
    (traces : ∀ᶠ R in atTop, ∃ s : ℕ → Finset ι,
      (∀ n i, i ∈ s n ↔ adm n i ∧ ∀ v ∉ adjointCutoff E R, ((D v).label (component v n i)).1 = 0) ∧
      harmonicLocalRows L D component (adjointCutoff E R) κ ε K s Ω
        (fun n i => adjointMass (b n i) (D₀ n) (adjointCutoff E R)) Z) :
    (∀ e : ℝ, 0 < e → 1/4 ≤ liminf (fun n =>
      (((ρ n).filter fun i => Real.log (K n) ^ (-1/2-e : ℝ) < ‖W n i‖).card : ℝ) /
        (ρ n).card) atTop) ∧
    1/4 ≤ liminf (fun n =>
      (((ρ n).filter fun i => W n i ≠ 0).card : ℝ) / (ρ n).card) atTop := by
  have power : ∀ e : ℝ, 0 < e → 1/4 ≤ liminf (fun n =>
      (((ρ n).filter fun i => Real.log (K n) ^ (-1/2-e : ℝ) < ‖W n i‖).card : ℝ) /
        (ρ n).card) atTop := by
    intro e he'
    have q := (harmonic_local_ordinary_quarter L D component E twist Q r c₀ η ε σ adm
      hc₀ he ht tests norm sph hs sign c H J C A₀ M B₀ G d₀ hA hm hB hG hc hC hκ hd hd' ha
      count K (fun n => e * √(Real.log (Real.log (K n)))) hK
      (central_threshold_power_tendsto hK he') k Ω ρ b D₀ pos localPacket Z W tw htw
      packet central rows traces).2.2.2.2.2.2.2
    refine q.trans_eq (liminf_congr ?_)
    filter_upwards [hK.eventually (eventually_ge_atTop (Real.exp 1))] with n hn
    have h1 : 1 ≤ Real.log (K n) :=
      (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hn)).mpr hn
    simp only [harmonicFullEvent,central_threshold_power h1]
  refine ⟨power,?_⟩
  refine liminf_ratio_mono _ _ ρ ?_ (fun n => filter_subset _ _) (power 1 one_pos)
  filter_upwards [hK.eventually (eventually_ge_atTop (Real.exp 1))] with n hn i hi
  have h1 : 1 ≤ Real.log (K n) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hn)).mpr hn
  rw [mem_filter] at hi ⊢
  refine ⟨hi.1,fun h0 => ?_⟩
  have hp : 0 ≤ Real.log (K n) ^ (-1/2-1 : ℝ) := Real.rpow_nonneg (zero_le_one.trans h1) _
  rw [h0,norm_zero] at hi
  linarith [hi.2]

end QuadraticTwists.Hilbert.Hecke
