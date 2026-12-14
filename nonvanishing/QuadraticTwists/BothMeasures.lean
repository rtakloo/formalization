import QuadraticTwists.Residuals
import QuadraticTwists.FirstMoment

/-! # One event in the two measures
Derive the fixed square-index limit directly from the Petersson estimate.
The test with truncation one realizes normalized harmonic measure.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Sieve Real Filter Topology Finset

theorem fixed_trace (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (r n : ℕ) (hr : 0 < r) (hn : 0 < n) :
    Tendsto (fun k => trace (J k) r n) atTop (𝓝 (if n = r then 1 else 0)) := by
  obtain ⟨C,K₀,_,ht⟩ := Petersson.estimates 2 1 (by norm_num) (by norm_num) H
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hu := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 5 by norm_num)).comp hw).const_mul C
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),
    hw.eventually (eventually_ge_atTop ((r:ℝ)*n))] with k hk hkn
  rw [Real.norm_eq_abs]
  have hg := (ht (J k) hk).2 r n (by exact_mod_cast hr) hn
  norm_num at hg
  exact hg hkn

theorem fixed_gram (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (m l : ℕ) :
    Tendsto (fun k => mean (J k).F (fun i => index (J k).F m i * index (J k).F l i))
      atTop (𝓝 (if m = l then 1 else 0)) := by
  have e : (l+1)^2 = (m+1)^2 ↔ m = l := by
    constructor
    · intro h
      nlinarith
    · rintro rfl; rfl
  have h := fixed_trace J H hw ((m+1)^2) ((l+1)^2) (by positivity) (by positivity)
  rw [if_congr e rfl rfl] at h
  exact h

theorem from_formulas (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    {L : ∀ k, Fin (J k).F.d → ℝ} {D : ℤ → ℝ}
    (hp : ∀ k i, 0 < weight (J k).F i)
    (e : EichlerSelberg (fun k => (J k).F) D)
    (s : SymmetricSquare (fun k => (J k).F) L) :
    Inputs (fun k => (J k).F) := by
  apply inputs _ hp (fixed_gram J H hw) e s
  rw [tendsto_atTop]
  intro b
  filter_upwards [hw.eventually (eventually_ge_atTop (b+1))] with k hk
  change b ≤ K (J k) - 1
  linarith

theorem raw_one (F : Population) (i : Fin F.d) : raw F 1 i = weight F i := by
  simp [raw,observable,index_zero,u]

theorem harmonic_event {X : ℕ → Population} (H : Inputs X) (k : ℕ)
    (s : Finset (Fin (X k).d)) :
    (∑ i, weight (X k) i) * (tilted (X k) 1 (H.pos k)).mass s =
      ∑ i ∈ s, weight (X k) i := by
  rw [show ∑ i, weight (X k) i = total (X k) 1 from
    sum_congr rfl (fun i _ => (raw_one _ _).symm),Law.mass,mul_sum]
  simp_rw [scaled,raw_one]

theorem both {X : ℕ → Population} (H : Inputs X)
    (s : ∀ k, Finset (Fin (X k).d)) (b : ℝ)
    (ht : ∀ N : ℕ, 0 < N → b ≤ liminf (fun k =>
      (tilted (X k) N (H.pos k)).mass (s k)) atTop) :
    Moments.Lower (fun k => min (((s k).card:ℝ)/(X k).d)
      (∑ i ∈ s k, weight (X k) i)) b := by
  have ho := transfer_event H s b ht
  have hn (k : ℕ) : (0:ℝ) ≤ ((s k).card:ℝ)/(X k).d := by positivity
  have hu (k : ℕ) : ((s k).card:ℝ)/(X k).d ≤ 1 := by
    rw [← uniform_mass]
    exact Law.mass_le_one _ _
  let ν := fun k => tilted (X k) 1 (H.pos k)
  have hν : b ≤ liminf (fun k => (ν k).mass (s k)) atTop := ht 1 one_pos
  intro p hp
  obtain ⟨x,hpx,hxb⟩ := exists_between hp
  have h₁ := (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _ (Eventually.of_forall hu))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall hn))).mp ho p hp
  have h₂ := (le_liminf_iff (isCoboundedUnder_ge_of_eventually_le _
    (Eventually.of_forall fun k => (ν k).mass_le_one (s k)))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => (ν k).mass_nonneg (s k)))).mp
    hν x hxb
  have h₃ := (harmonic_mass H).eventually_const_lt (by linarith : 1+p-x < 1)
  filter_upwards [h₁,h₂,h₃] with k ha hb hc
  refine lt_min ha ?_
  rw [← harmonic_event H k]
  change p < (∑ i, weight (X k) i) * (ν k).mass (s k)
  nlinarith [(ν k).mass_le_one (s k),(ν k).mass_nonneg (s k)]

end QuadraticTwists.Arithmetic.Transfer

namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Sieve Real Filter Topology Finset

def thresholdSet (J : Instance) (b : ℝ) := univ.filter fun i => b ≤ ‖J.X.central i‖

/-- Both measures in Theorem 1.4, equation (1.2), subject to the two arithmetic discrepancies
and the smoothing estimates for each fixed test. -/
theorem density (J : ℕ → Instance) (E : PrimeEstimates) (H : Inputs (fun k => (J k).F))
    {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ)
    {ε : ℝ} (_he : 0 < ε)
    (h : ∀ N : ℕ, 0 < N → ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧
      ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 →
        Remainder J (fun k => tilted (J k).F N (H.pos k)) P a ∧
        Smoothing J (fun k => tilted (J k).F N (H.pos k)) P a
          (fun k => log (K (J k)) ^ (-(1/2:ℝ)-ε))) :
    Moments.Lower (fun k =>
      let s := thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε))
      min ((s.card:ℝ)/(J k).F.d) (∑ i ∈ s, weight (J k).F i)) ((1-2*δ)/(4+δ)) := by
  let b := fun k => log (K (J k)) ^ (-(1/2:ℝ)-ε)
  apply both H (fun k => thresholdSet (J k) (b k))
  intro N hN
  obtain ⟨P,hP,ht⟩ := h N hN
  have hl := weighted_threshold J (fun k => tilted (J k).F N (H.pos k)) P E hP b hd hd' hm hw hq ht
  unfold Moments.Family.mass Moments.Family.mean at hl
  simpa [Law.mass,Finset.sum_filter,Sieve.event,thresholdSet,Instance.family,mul_ite] using hl

/-- The nonzero event of Theorem 1.1 with the two measures together. -/
theorem pair_density (R : ℕ → Pair) (E : PrimeEstimates) (T : Inputs (fun k => (R k).F))
    (hw : Tendsto (fun k => K (Joint.left R k)) atTop atTop)
    (hl : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (Joint.left R k))) atTop (𝓝 0))
    (hr : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (Joint.right R k))) atTop (𝓝 0))
    (h : ∀ j : ℕ, 0 < j → ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) ∧
      Joint.PairRemainder R (fun k => tilted (R k).F j (T.pos k)) P) :
    Moments.Lower (fun k => min (((R k).simultaneous.card:ℝ)/(R k).F.d)
      (∑ i ∈ (R k).simultaneous, weight (R k).F i)) (1 / 10^16) := by
  apply both T (fun k => (R k).simultaneous)
  intro j hj
  obtain ⟨P,hP,he⟩ := h j hj
  exact Joint.weighted_pair R _ P E hw hl hr hP he

end QuadraticTwists.Arithmetic.Transfer
