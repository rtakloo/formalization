import QuadraticTwists.MixedCenter

/-! # Transfer of detector moments from individual Hecke indices

For a signed statistic with bounded harmonic absolute first moments, it
suffices to compute the limiting harmonic averages against each Hecke
basis function. Neither the statistic nor its powers need be uniformly
bounded pointwise. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Real Finset Filter Topology TraceError Sieve Transfer MeasureTheory

private theorem test_center_bound (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (hω : ∀ k i, 0 < weight (J k).F i)
    (Y : ∀ k, Fin (J k).F.d → ℝ) (z : ℝ)
    (hb : ∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i|) ≤ A) :
    ∃ B : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i - z|) ≤ B := by
  obtain ⟨A, hA⟩ := hb
  have hm := center_trace J H hw (show 0 < (1:ℕ) by decide)
  simp only [eigen_one, if_pos rfl] at hm
  refine ⟨A + 2*|z|, ?_⟩
  filter_upwards [hA, hm.eventually_lt_const (show (1:ℝ) < 2 by norm_num)] with k hk h
  refine le_trans ?_ (add_le_add hk (mul_le_mul_of_nonneg_right h.le (abs_nonneg z)))
  unfold mean
  rw [Finset.sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left (abs_sub (Y k i) z) (hω k i).le

private theorem test_center_polynomial (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (P : Finset ℕ)
    (Y : ∀ k, Fin (J k).F.d → ℝ) (z : ℝ)
    (hy : ∀ r : ℕ, LocalIndex P r →
      Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i r * Y k i))
        atTop (𝓝 (if r = 1 then z else 0))) :
    ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) →
      Tendsto (fun k => mean (J k).F (fun i =>
        (∑ s ∈ S, c s * eigen (J k).F i s) * (Y k i - z))) atTop (𝓝 0) := by
  intro S c hs
  have ht (s : ℕ) (h : s ∈ S) :
      Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s * (Y k i - z)))
        atTop (𝓝 0) := by
    have hdiff := (hy s (hs s h)).sub ((center_trace J H hw (hs s h).1).mul_const z)
    simp only [ite_mul, one_mul, zero_mul, sub_self] at hdiff
    apply hdiff.congr
    intro k
    simp only [mean, mul_sub, Finset.sum_mul, sum_sub_distrib, mul_assoc]
  have hsum := tendsto_finset_sum S (fun s h => (ht s h).const_mul (c s))
  simp only [mul_zero, sum_const_zero] at hsum
  apply hsum.congr
  intro k
  unfold mean
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Pass a scalar limiting mean to a fixed normalized clipped law. -/
theorem test_limit (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (T : Transfer.Inputs (fun k => (J k).F)) (hh : SecondStart.Hecke)
    (D : Transfer.Ramanujan) {j : ℕ} (hj : 0 < j) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hsub : Transfer.places j ⊆ P)
    (Y : ∀ k, Fin (J k).F.d → ℝ) (z : ℝ)
    (hb : ∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i|) ≤ A)
    (hy : ∀ r : ℕ, LocalIndex P r →
      Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i r * Y k i))
        atTop (𝓝 (if r = 1 then z else 0))) :
    Tendsto (fun k => (Transfer.tilted (J k).F j (T.pos k)).avg (Y k)) atTop (𝓝 z) := by
  have ht := (clip_center_on J hj P hp hsub T hh D (fun k i => Y k i - z)
    (test_center_bound J H hw T.pos Y z hb) (test_center_polynomial J H hw P Y z hy)).add_const z
  rw [zero_add] at ht
  refine ht.congr fun k => ?_
  rw [centered_avg, sub_add_cancel]

/-- Harmonic version for an arbitrary continuous real test on the local
cube. The limiting integral uses the product Sato–Tate probability law. -/
theorem test_continuous (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hh : SecondStart.Hecke)
    (D : Transfer.Ramanujan) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (Y : ∀ k, Fin (J k).F.d → ℝ) (z : ℝ)
    (hb : ∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i|) ≤ A)
    (hy : ∀ r : ℕ, LocalIndex P r →
      Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i r * Y k i))
        atTop (𝓝 (if r = 1 then z else 0)))
    (G : Cube P → ℝ) (hg : Continuous G) :
    Tendsto (fun k => mean (J k).F (fun i => G (coords P hp D (J k).F i) * Y k i))
      atTop (𝓝 (z * (∫ x, G x ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  letI := satoTate_probability
  have hv := harmonic_vertical J P hp D hh H hw hω satoTate satoTate_ortho G hg
  simp only [mul_one] at hv
  have ht := (approx_centered J P hω _ (approximate_cube P hp D hh G hg)
    (fun k i => Y k i - z) (test_center_bound J H hw hω Y z hb)
    (test_center_polynomial J H hw P Y z hy)).add (hv.const_mul z)
  rw [zero_add] at ht
  refine ht.congr fun k => ?_
  dsimp only [mean]
  rw [Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end QuadraticTwists.Arithmetic.Joint
