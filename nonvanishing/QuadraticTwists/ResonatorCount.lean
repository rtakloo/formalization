import QuadraticTwists.ResonatorSurplus

/-! # Simultaneous large central values under a product conductor bound -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError

def hits (R : Pair) := Law.hits (central (left R)) (central (Joint.second R))

/-- Theorem 20.4. All constants are absorbed by the strict exponent margin. -/
theorem theorem20_4 (H : FirstMoment.External) (A : DoublePoisson.Formula)
    (hh : SecondStart.Hecke) (F : Active.Fourier) (hs : Siegel) (ho : OrderedAtOne)
    (hc : Cubic) (hw : Weight)
    {η κ ε : ℝ} (hη : 0 < η) (hκ : 0 < κ) (_hκ' : κ < 2) (he : 0 < ε) :
    ∃ N : ℝ, ∀ R : Pair, N ≤ K (left R) →
      (R.D₁.q:ℝ) * R.D₂.q ≤ K (left R)^(1-η) →
      ∀ u v : ℝ, 0 < u → 0 < v → u+v ≤ (2-κ)*Lproduct R →
        K (left R)^(1-ε) / ((R.D₁.q:ℝ)*R.D₂.q) ≤ ((hits R u v).card:ℝ) := by
  have ht : 0 < ε/6 := by positivity
  obtain ⟨N,hN⟩ := surplus H A hh F hs ho hη hκ ht
  obtain ⟨L,hL⟩ := cubic_uniform hc hw ht
  obtain ⟨M,hM⟩ := weight_uniform hw ht
  refine ⟨max N (max L M),fun R hk hq u v hu hv huv => ?_⟩
  let k := K (left R)
  have hk' : 1 < k := weight_gt _
  have hk0 : 0 < k := zero_lt_one.trans hk'
  have h₁ : 1 ≤ (R.D₁.q:ℝ) := by exact_mod_cast R.D₁.positive
  have h₂ : 1 ≤ (R.D₂.q:ℝ) := by exact_mod_cast R.D₂.positive
  have hx0 : 0 < (R.D₁.q:ℝ) := zero_lt_one.trans_le h₁
  have hy0 : 0 < (R.D₂.q:ℝ) := zero_lt_one.trans_le h₂
  obtain ⟨hn,hm⟩ := max_le_iff.mp hk
  obtain ⟨hl,hm'⟩ := max_le_iff.mp hm
  have hqk := hq.trans (range_le hk'.le hη)
  obtain ⟨hx,hX⟩ := hL (left R) hl
    ((le_mul_of_one_le_right hx0.le h₂).trans hqk) R.admissible₁
  obtain ⟨hy,hY⟩ := hL (Joint.second R) hl
    ((le_mul_of_one_le_left hy0.le h₁).trans hqk) R.admissible₂
  have hω (i) := hM (left R) hm' i
  have low := count (F := R.F) (fun i => (hω i).1) hx hy hu.le hv.le
    (show 0 ≤ 1 / k^(ε/6) by positivity) (fun i => (hω i).2)
    (hN R hn hq u v hu.le hv.le huv)
  have hnn : 0 ≤ mean R.F (fun i => central (Joint.second R) i ^ 3) :=
    sum_nonneg fun i _ => mul_nonneg (hω i).1.le (pow_nonneg (hy i) _)
  let U := k^(ε/6)
  have hU : 0 < U := by unfold U; positivity
  let Z := ((hits R u v).card:ℝ)
  have hZ : 0 ≤ Z := Nat.cast_nonneg _
  have up : (1/U)^3 ≤ (R.D₁.q*U) * (R.D₂.q*U) * (Z * (U/k)) :=
    low.trans (mul_le_mul_of_nonneg_right (mul_le_mul hX hY hnn
      (show 0 ≤ (R.D₁.q:ℝ)*U by positivity)) (show 0 ≤ Z * (U/k) by positivity))
  have e : k^ε = U^6 := by
    unfold U
    rw [← Real.rpow_mul_natCast hk0.le]
    push_cast
    ring_nf
  change k^(1-ε) / ((R.D₁.q:ℝ)*R.D₂.q) ≤ Z
  rw [Real.rpow_sub hk0,Real.rpow_one,e]
  field_simp at up ⊢
  rw [div_le_div_iff₀ (by positivity) hk0] at up
  rw [div_le_iff₀ (by positivity)]
  linarith only [up]

/-- Both thresholds can move with the pair, at half its ordered L-value. -/
theorem half_product (H : FirstMoment.External) (A : DoublePoisson.Formula)
    (hh : SecondStart.Hecke) (F : Active.Fourier) (hs : Siegel) (ho : OrderedAtOne)
    (hc : Cubic) (hw : Weight) {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∃ N : ℝ, ∀ R : Pair, N ≤ K (left R) →
      (R.D₁.q:ℝ) * R.D₂.q ≤ K (left R)^(1-η) →
        K (left R)^(1-ε) / ((R.D₁.q:ℝ)*R.D₂.q) ≤
          ((hits R (Lproduct R/2) (Lproduct R/2)).card:ℝ) := by
  obtain ⟨N,hN⟩ := theorem20_4 H A hh F hs ho hc hw hη zero_lt_one (by norm_num) he
  obtain ⟨d,hd,hl⟩ := lower hs ho zero_lt_one
  refine ⟨N,fun R hk hq => ?_⟩
  have hk' := weight_gt (left R)
  have hk0 := zero_lt_one.trans hk'
  have hp : 0 < Lproduct R := lt_of_lt_of_le (by positivity)
    (hl R (hq.trans (range_le hk'.le hη)))
  exact hN R hk hq _ _ (by positivity) (by positivity) (by linarith)

/-- The strict fixed-pair assertion. Absorbing even the constant q₁q₂ into
half the exponent slack yields leading constant one. -/
theorem fixed_pair (H : FirstMoment.External) (A : DoublePoisson.Formula)
    (hh : SecondStart.Hecke) (F : Active.Fourier) (hs : Siegel) (ho : OrderedAtOne)
    (hc : Cubic) (hw : Weight) (P : Pair) {u v ε : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u + v < 2*Lproduct P) (he : 0 < ε) :
    ∃ N : ℝ, ∀ R : Pair, N ≤ K (left R) → R.D₁ = P.D₁ → R.D₂ = P.D₂ →
        K (left R)^(1-ε) ≤ ((hits R u v).card:ℝ) := by
  have hp : 0 < Lproduct P := by linarith
  let κ := 2 - (u+v)/Lproduct P
  have hκ : 0 < κ := sub_pos.mpr ((div_lt_iff₀ hp).mpr huv)
  have hκ' : κ < 2 := sub_lt_self _ (by positivity)
  have hη : 0 < (1:ℝ)/2 := by norm_num
  obtain ⟨N,hN⟩ := theorem20_4 H A hh F hs ho hc hw hη hκ hκ' (half_pos he)
  let Q := (P.D₁.q:ℝ) * P.D₂.q
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop (show (0:ℝ) < 1-1/2 by norm_num)).eventually
      (eventually_ge_atTop Q)).and
    ((tendsto_rpow_atTop (half_pos he)).eventually (eventually_ge_atTop Q)))
  refine ⟨max N M,fun R hk h₁ h₂ => ?_⟩
  obtain ⟨hn,hm⟩ := max_le_iff.mp hk
  obtain ⟨hq,hq'⟩ := hM _ hm
  have hl : Lproduct R = Lproduct P := congrArg (limUnder atTop)
    (show partialL R = partialL P by funext n; rw [partialL,partialL,h₁,h₂])
  have hz := hN R hn (by rw [h₁,h₂]; exact hq) u v hu hv (by
    rw [hl]; unfold κ; rw [sub_sub_cancel,div_mul_cancel₀ _ hp.ne'])
  rw [h₁,h₂] at hz
  have hq₁ := P.D₁.positive
  have hq₂ := P.D₂.positive
  have hk0 := zero_lt_one.trans (weight_gt (left R))
  apply le_trans _ hz
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hq' (Real.rpow_nonneg hk0.le (1-ε))).trans
  rw [← Real.rpow_add hk0,show 1-ε+ε/2=1-ε/2 by ring]

end QuadraticTwists.Arithmetic.Large
