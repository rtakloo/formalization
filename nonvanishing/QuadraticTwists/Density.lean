import QuadraticTwists.Mollifier

/-! # From explicit trace discrepancies to nonvanishing -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Filter Topology Real Finset Instance Moments
abbrev Weights (J : ℕ → Instance) := ∀ k, Law (J k).F.d
variable (J : ℕ → Instance) (μ : Weights J) (P : Finset ℕ)
def stat (a : ℝ) : (family J μ).Stat := fun k => (box (J k) P a).value

structure RawEstimates (a : ℝ) : Prop where
  harmonic : Tendsto (fun k => (box (J k) P a).sizeRatio) atTop (𝓝 (1/a))
  primeSum : Tendsto (fun k => (box (J k) P a).logRatio) atTop (𝓝 1)
  linear : Tendsto (fun k => (box (J k) P a).errorOne (μ k)) atTop (𝓝 0)
  quadratic : Tendsto (fun k => (box (J k) P a).errorTwo (μ k)) atTop (𝓝 0)

theorem mean_limit {a : ℝ} (ha : 0 < a) (h : RawEstimates J μ P a) :
    Tendsto ((family J μ).mean (stat J μ P a)) atTop (𝓝 1) := by
  have g := h.linear.const_add 1
  rw [add_zero] at g
  exact g.congr' (Eventually.of_forall fun k =>
    ((box (J k) P a).first_identity (μ k) (valid _ _ ha)).symm)

theorem fixed_square {a : ℝ} (ha : 0 < a) (h : RawEstimates J μ P a)
    (hc : Tendsto (fun k => log ((J k).D.q : ℝ) / log (K (J k))) atTop (𝓝 0)) :
    Tendsto ((family J μ).second (stat J μ P a)) atTop (𝓝 (1 + 1/a)) := by
  have g := ((h.harmonic.mul (hc.const_add 1)).add h.primeSum).add h.quadratic
  simp only [add_zero,mul_one,add_comm (1/a) 1] at g
  apply g.congr
  intro k
  change _ = (μ k).avg (fun i => (box (J k) P a).value i ^ 2)
  erw [(box (J k) P a).second_identity (μ k) (valid _ _ ha)]
  have hp : 0 < K (J k) := lt_trans zero_lt_one (weight_gt _)
  have hq : 0 < ((J k).D.q : ℝ) := by exact_mod_cast (J k).D.positive
  simp only [Box.C,box,Real.log_mul hp.ne' hq.ne',add_div,
    div_self (Real.log_pos (weight_gt _)).ne']

theorem conductor {δ M : ℝ} (hM : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ) :
    ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 (1+δ)) ∧
      ∀ᶠ k in atTop, log (K (J k) * (J k).D.q) / log (K (J k)) ≤ U k := by
  have hu := (Real.tendsto_log_atTop.comp hw).inv_tendsto_atTop.const_mul (log M)
  refine ⟨fun k => 1 + δ + log M * (log (K (J k)))⁻¹,?_,?_⟩
  · simpa [Function.comp_def] using hu.const_add (1+δ)
  filter_upwards [hq] with k hk
  have hp := weight_gt (J k)
  have h0 := lt_trans zero_lt_one hp
  have hh := Real.log_pos hp
  have hq' : 0 < ((J k).D.q : ℝ) := by exact_mod_cast (J k).D.positive
  have e := Real.log_le_log hq' hk
  rw [Real.log_mul hM.ne' (Real.rpow_pos_of_pos h0 δ).ne',Real.log_rpow h0] at e
  rw [Real.log_mul h0.ne' hq'.ne',div_le_iff₀ hh,add_mul,mul_assoc (log M),
    inv_mul_cancel₀ hh.ne']
  linarith

theorem upper_square {a δ : ℝ} (ha : 0 < a) (h : RawEstimates J μ P a)
    {U : ℕ → ℝ} (hu : Tendsto U atTop (𝓝 (1+δ)))
    (hc : ∀ᶠ k in atTop, log (K (J k) * (J k).D.q) / log (K (J k)) ≤ U k) :
    ∃ Q : ℕ → ℝ, Tendsto Q atTop (𝓝 (1 + (1+δ)/a)) ∧
      ∀ᶠ k in atTop, (family J μ).second (stat J μ P a) k ≤ Q k := by
  have g := ((h.harmonic.mul hu).add h.primeSum).add h.quadratic
  rw [show 1/a * (1+δ) + 1 + 0 = 1+(1+δ)/a by ring] at g
  refine ⟨_,g,?_⟩
  filter_upwards [hc,h.harmonic.eventually_const_lt (by positivity : (0:ℝ) < 1/a)]
    with k hk hk'
  change (μ k).avg (fun i => (box (J k) P a).value i ^ 2) ≤ _
  erw [(box (J k) P a).second_identity (μ k) (valid _ _ ha)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hk hk'.le) le_rfl) le_rfl

def nonzero : (family J μ).Event := fun k => {i | (J k).X.central i ≠ 0}

theorem nonvanishing {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ)
    (data : ∀ a : ℝ, 0 < a → a < (1-2*δ)/3 → RawEstimates J μ P a) :
    (1-2*δ)/(4+δ) ≤ liminf ((family J μ).mass (nonzero J μ)) atTop := by
  obtain ⟨U,hu,hc⟩ := conductor J hm hw hq
  have hp : (family J μ).Profile (nonzero J μ) 1 1 (1+δ) ((1-2*δ)/3) := by
    intro a ha ha'
    obtain ⟨Q,hQ,hb⟩ := upper_square J μ P ha (data a ha ha') hu hc
    rw [one_mul]
    refine ⟨stat J μ P a,Q,mean_limit J μ P ha (data a ha ha'),?_,hQ,hb⟩
    apply tendsto_const_nhds.congr
    intro k
    symm
    unfold Family.leakage Family.mean
    apply sum_eq_zero
    intro i _
    by_cases hz : (J k).X.central i = 0
    · have he : stat J μ P a k i = 0 := (box (J k) P a).zero i hz
      simp [he]
    · have hmem : i ∈ nonzero J μ k := hz
      simp [hmem]
  have hh := (family J μ).single_twist (nonzero J μ) hd hd' hp
  rw [one_mul] at hh
  exact (family J μ).liminf_of_lower _ hh (Eventually.of_forall fun k => (total_one J μ k).le)

end QuadraticTwists.Arithmetic.Sieve
