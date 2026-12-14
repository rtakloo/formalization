import QuadraticTwists.PairMoments
import QuadraticTwists.Projected

/-! # Normalizing the fixed pair of twists in §12 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Filter Topology Real Finset

theorem fixed_subpower (J : ℕ → Instance)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (hq : ∀ k, (J k).D = (J 0).D) :
    Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0) := by
  apply ((tendsto_const_nhds (x := log ((J 0).D.q:ℝ))).div_atTop
    (Real.tendsto_log_atTop.comp hw)).congr
  intro k
  simp only [Function.comp_apply,hq k]

/-- The conductor may move in a power range provided that the same
finite prime set contains all its prime divisors. -/
theorem fixed_factor_normalizer (J : ℕ → Instance) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hP : ∀ k, forbidden (J k) P = P) (E : PrimeEstimates) {a M δ : ℝ}
    (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : 0 ≤ δ) (hM : 0 < M)
    (hq : ∀ᶠ k in atTop, ((J k).D.q : ℝ) ≤ M * K (J k) ^ δ) :
    Tendsto (fun k => let B := box (J k) P a; B.normalizer / log B.X)
      atTop (𝓝 (∏ p ∈ P, (1 - 1/(p:ℝ)))) := by
  let c := ∏ p ∈ P, (1 - 1/(p:ℝ))
  have hc : 0 < c := by
    refine prod_pos fun p h => sub_pos.mpr ?_
    have hp' : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact (div_lt_one (by positivity)).mpr hp'
  have h := (normalizers J P E hp hd hM ha hw hq).1.const_mul a
  rw [mul_one_div,div_self ha.ne'] at h
  have ht := (tendsto_const_nhds (x := c)).div h one_ne_zero
  rw [div_one] at ht
  apply ht.congr
  intro k
  let B := box (J k) P a
  have he : B.c = c := by simp only [B,Box.c,box,factor,hP,c]
  have hx : log B.X = a * log (K (J k)) :=
    Real.log_rpow (zero_lt_one.trans (weight_gt (J k))) _
  have hl := Real.log_pos (weight_gt (J k))
  have hn := B.normalizer_pos (valid (J k) P ha)
  change c / (a * (B.c * log (K (J k)) / B.normalizer)) = B.normalizer / log B.X
  rw [he,hx]
  field_simp
  ring

theorem common_normalizer (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (h₁ : ∀ k, forbidden (Joint.first (R k)) P = P) (E : PrimeEstimates)
    {a : ℝ} (ha : 0 < a) (hw : Tendsto (fun k => K (Joint.first (R k))) atTop atTop)
    (hq : ∀ k, (R k).D₁ = (R 0).D₁) :
    Tendsto (fun k => let B := box (Joint.first (R k)) P a; B.normalizer / Real.log B.X)
      atTop (𝓝 (∏ p ∈ P, (1 - 1/(p:ℝ)))) := by
  have hM : 0 < ((R 0).D₁.q:ℝ) := Nat.cast_pos.mpr (R 0).D₁.positive
  refine fixed_factor_normalizer (fun k => Joint.first (R k)) P hp h₁ E ha hw
    (le_refl 0) hM (Eventually.of_forall fun k => ?_)
  simp [Joint.first,hq k]

end QuadraticTwists.Arithmetic.Sieve
