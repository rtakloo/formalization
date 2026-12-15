import QuadraticTwists.VaryProjectionGram
import QuadraticTwists.UnitProfile

/-! Uniform projection coefficient and energy with moving exclusions. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset
open DetectorIndex
variable [dl : DetectorLength]

theorem trace_profile (J : ℕ → Instance) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    {s : ℕ} (hs : LocalIndex P s) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ a ∈ active (K (J k) ^ dl.a),
      |mean (J k).F (fun i => eigen (J k).F i s * (V (J k) P i * eigen (J k).F i (idx a))) -
        coefficient (J k) P s (idx a)| ≤ ε / √(idx a:ℝ) := by
  have ht : 0 < dl.a := by linarith only [dl.pos,dl.lt]
  obtain ⟨δ,hδ,ha,hq⟩ := subpower_range J dl.lt hd
  obtain ⟨C,K₀,hC,h⟩ := moving_uniform H hh P hp hs (by norm_num : (0:ℝ)<1) ht
    (by linarith : δ+3*dl.a<1) (by norm_num : (0:ℝ)<2)
  have hl := (tendsto_rpow_atTop (show (0:ℝ)<1/100 by norm_num)).comp
    ((tendsto_rpow_atTop ht).comp hw)
  filter_upwards [hq,hw.eventually (eventually_ge_atTop K₀),
    hw.eventually (eventually_ge_atTop (C/ε)),hl.eventually (eventually_gt_atTop (s:ℝ))]
    with k hq' hk hε hsmall
  intro a ha
  have hx := weight_gt (J k)
  have hk' := zero_lt_one.trans hx
  have hX := one_lt_rpow hx ht
  obtain ⟨hn,hn'⟩ := range_bound hX ha
  have hc := DetectorIndex.coprime hX hs.1 hsmall ha
  refine (h _ hk (hsig k) hq' _ hn hn' hc).trans ?_
  have hb : √(idx a:ℝ) ≤ K (J k) := (sqrt_le_iff.mpr
    ⟨(by linarith : 0 ≤ K (J k)^dl.a),hn'⟩).trans (rpow_le_self_of_one_le hx.le (by linarith only [dl.pos,dl.lt]))
  rw [rpow_neg hk'.le,rpow_two,← div_eq_mul_inv]
  refine (div_le_div_iff₀ (by positivity) (sqrt_pos_of_pos (Nat.cast_pos.mpr hn))).mpr ?_
  rw [sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb hC.le).trans
    (mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact (div_le_iff₀ he).mp hε) hk'.le)

theorem finite_profile (J : ℕ → Instance) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q)
    (E : PrimeEstimates) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    FiniteProfile J P := by
  intro ε he
  have ht := dl.pos
  obtain ⟨δ,hδ,_,hq⟩ := subpower_range J dl.lt hd
  obtain ⟨T,hT,hb⟩ := budget_growth J P hδ one_pos hw hq
  obtain ⟨A,hA,hP⟩ := E
  let C := HarmonicBox.budget A * exp 4
  let D := Harmonic.K (HarmonicBox.budget A)
  let u := fun k => budget (J k) P
  let B := fun k => box (J k) P dl.a
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (HarmonicBox.budget_ge hA)) (exp_pos _)
  have hm (k) := HarmonicBox.estimate (B k) hp
    (HarmonicBox.mertens_of_standard _ hp hA hP (budget_one _ _)) (budget_bound _ _)
  have hc (k) := Growth.compare (J k) P (budget_one (J k) P) hC ht (hm k).2
  have hL := Growth.moving_log (u := u) hT (Real.tendsto_log_atTop.comp hw)
    (hb.mono fun k h => ⟨budget_one _ _,h⟩)
  have hv : Tendsto (fun k => (1+log (u k))^2 / (B k).normalizer) atTop (𝓝 0) := by
    apply Growth.switch_denominator (D := D) (Eventually.of_forall fun k => valid _ _ ht)
      (Eventually.of_forall fun k => (hm k).1) (Eventually.of_forall fun k => (hc k).1)
    have e := hL.const_mul (C/dl.a)
    rw [mul_zero] at e
    exact squeeze_zero (fun k => div_nonneg (sq_nonneg _) (hc k).1.le) (fun k => (hc k).2) e
  have hl := (tendsto_rpow_atTop (show (0:ℝ)<1/100 by norm_num)).comp
    ((tendsto_rpow_atTop ht).comp hw)
  have hf : ∀ᶠ k in atTop, ∀ q ∈ P, (q:ℝ) < (K (J k)^dl.a)^(1/100:ℝ) := by
    apply (eventually_all_finset P).mpr
    exact fun q _ => hl.eventually (eventually_gt_atTop (q:ℝ))
  have hlim := hv.const_mul (2*D)
  rw [mul_zero] at hlim
  filter_upwards [hf,hl.eventually (eventually_ge_atTop (1+8/ε)),
    hlim.eventually_lt_const (by positivity : 0 < ε/8),
    hd.eventually_lt_const (mul_pos ht (show (0:ℝ)<1/100 by norm_num))] with k hf' hs hc' hd'
  have hx := weight_gt (J k)
  have hx' := zero_lt_one.trans hx
  refine profile_at (B k) (one_lt_rpow hx ht) hp rfl he (hm k).1 ?_ ?_ hs
  · rw [← mul_div_assoc,div_lt_iff₀ ((B k).normalizer_pos (valid _ _ ht)),mul_assoc] at hc'
    exact hc'.le
  · intro q h
    change q ∈ forbidden (J k) P at h
    rw [forbidden_eq] at h
    rcases mem_union.mp h with h|h
    · exact hf' _ h
    have hq' := Nat.le_of_dvd (J k).D.positive (Nat.mem_primeFactors.mp h).2.1
    apply lt_of_le_of_lt (Nat.cast_le.mpr hq')
    change ((J k).D.q:ℝ) < (K (J k)^dl.a)^(1/100:ℝ)
    rw [← Real.rpow_mul hx'.le,← log_lt_log_iff (Nat.cast_pos.mpr (J k).D.positive)
      (by positivity),Real.log_rpow hx']
    exact (div_lt_iff₀ (log_pos hx)).mp hd'

theorem finite_to_energy (J : ℕ → Instance) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (E : PrimeEstimates)
    (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    : SmallEnergy J P := by
  have h := finite_profile J P hp E hw hd
  apply energy_of_uniform J P E hw
  intro s hs ε he
  have he' : 0 < ε/2 := by positivity
  filter_upwards [trace_profile J P hp H hh hw hd hsig hs _ he',h _ he'] with k ht hf
  intro a ha
  unfold gap
  by_cases h1 : s = 1
  · subst s
    rw [if_pos rfl]
    exact (abs_sub_le _ _ _).trans ((add_le_add (ht a ha) (hf a ha)).trans_eq (by ring))
  · have hh' := ht a ha
    rw [coefficient_zero _ _ hs h1] at hh'
    rw [if_neg h1]
    exact hh'.trans (div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _))

end QuadraticTwists.Arithmetic.Joint.VaryProjection
