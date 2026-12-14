import QuadraticTwists.WalkRegroup
import QuadraticTwists.SignedWindow

/-! # Separating the scalar main term in the quadratic insertions of §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.WalkTrace
open Finset Real Filter Topology Sieve TraceError ShortGaussian Gaussian
open Sieve.MixedTransport

variable (J J' : ℕ → Instance) (P : Finset ℕ) (D₁ D₂ : Twist)
    (i j : ℕ) {a : ℝ} (S : Finset ℕ) (γ : ℕ → ℕ → ℝ)

theorem cover (S : Finset ℕ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ s ∈ S, (s:ℝ) ≤ L := by
  exact ⟨1+∑ s ∈ S, (s:ℝ), le_add_of_nonneg_right (by positivity), fun s hs =>
    (single_le_sum (f := fun n : ℕ => (n:ℝ)) (fun _ _ => by positivity) hs).trans
      (le_add_of_nonneg_left zero_le_one)⟩

theorem square_remainder (ha : 0 < a) (ha' : a < 1/3)
    (H : SquareTrace.External) (F : Active.Fourier)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hsig : ∀ k, sign (J k).F (J k).D = 1) (hd : ∀ k, (J k).D = (J 0).D)
    (r : ℕ) (hs : ∀ s ∈ S, LocalIndex P s)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ k, ∀ s ∈ S, |γ k s| ≤ G)
    (he : ∀ k t, eigen (J k).F t r * Sieve.test (J k) P t ^ 2 =
      ∑ s ∈ S, γ k s * eigen (J k).F t s) :
    Tendsto (fun k => let A := box (J k) P a
      mean (J k).F (fun t => eigen (J k).F t r *
        (A.value t ^ 2 * monI (J k) P D₁ D₂ i j t)) -
      mainTerm A A S (γ k) D₁ D₂ i j (squareMain (J k))) atTop (𝓝 0) := by
  obtain ⟨L,hL,hl⟩ := cover S
  have ht := vanish_form J J P (θ := a) hw (fun _ => rfl) ha ha' S γ hL
    (fun s h => ⟨(hs s h).1,hl s h⟩) hg
    (fun k => applied (J k) P D₁ D₂ i j (squareError (J k)))
    (fun t ht hat => applied_square J P D₁ D₂ i j H F hw hsig hd ha ht hat hL)
  have hn (k : ℕ) := h_one (box (J k) P a) (valid _ _ ha)
  exact (normalize_error ht hn hn).congr fun k =>
    (square_identity (J k) P a D₁ D₂ i j r S (γ k) H.hecke hs (he k)).symm

variable (U : ℕ → Pair)

theorem mixed_remainder (ha : 0 < a) (ha' : a < 1/3)
    (H : SquareTrace.External) (F : Active.Fourier)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (r : ℕ) (hs : ∀ s ∈ S, LocalIndex P s)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ k, ∀ s ∈ S, |γ k s| ≤ G)
    (he : ∀ k t, eigen (U k).F t r * Sieve.test (first (U k)) P t *
      Sieve.test (second (U k)) P t = ∑ s ∈ S, γ k s * eigen (U k).F t s) :
    Tendsto (fun k => let A := box (first (U k)) P a
      let B := box (second (U k)) P a
      mean (U k).F (fun t => eigen (U k).F t r *
        (A.value t * B.value t * monI (first (U k)) P D₁ D₂ i j t)) -
      mainTerm A B S (γ k) D₁ D₂ i j (mixedMain (U k))) atTop (𝓝 0) := by
  obtain ⟨L,hL,hl⟩ := cover S
  have ht := vanish_form (fun k => first (U k)) (fun k => second (U k)) P hw
    (fun _ => rfl) ha ha' S γ hL (fun s h => ⟨(hs s h).1,hl s h⟩) hg
    (fun k => applied (first (U k)) P D₁ D₂ i j (mixedError (U k)))
    (fun t ht hat => applied_mixed P D₁ D₂ i j U ⟨H.first,H.hecke,H.poisson⟩ F hw h₁ h₂ ha ht hat hL)
  have hn (k : ℕ) := h_one (box (first (U k)) P a) (valid _ _ ha)
  have hm (k : ℕ) := h_one (box (second (U k)) P a) (valid _ _ ha)
  exact (normalize_error ht hn hm).congr fun k =>
    (mixed_identity (U k) P a D₁ D₂ i j r S (γ k) H.hecke hs (he k)).symm

/-- This comparison involves only the explicit trace main function and
the two sharp divisor sums. No harmonic averages enter its definition. -/
def Stable (J J' : ℕ → Instance) (P : Finset ℕ) (a : ℝ)
    (D₁ D₂ : Twist) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j s : ℕ, LocalIndex P s →
    Tendsto (fun k => let A := box (J k) P a
      let B := box (J' k) P a
      mainTerm A B {s} (fun _ => 1) D₁ D₂ i j (f k) -
        wick i * wick j * mainTerm A B {s} (fun _ => 1) D₁ D₂ 0 0 (f k)) atTop (𝓝 0)

theorem stable_sum {f : ℕ → ℕ → ℝ} (h : Stable J J' P a D₁ D₂ f)
    (hs : ∀ s ∈ S, LocalIndex P s)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ k, ∀ s ∈ S, |γ k s| ≤ G) :
    Tendsto (fun k => let A := box (J k) P a
      let B := box (J' k) P a
      mainTerm A B S (γ k) D₁ D₂ i j (f k) -
        wick i * wick j * mainTerm A B S (γ k) D₁ D₂ 0 0 (f k)) atTop (𝓝 0) := by
  obtain ⟨G,hG,hg⟩ := hg
  let u := fun k s => mainTerm (box (J k) P a) (box (J' k) P a) {s}
    (fun _ => 1) D₁ D₂ i j (f k) - wick i * wick j *
      mainTerm (box (J k) P a) (box (J' k) P a) {s} (fun _ => 1) D₁ D₂ 0 0 (f k)
  have hu (s : ℕ) (h' : s ∈ S) :
      Tendsto (fun k => γ k s * u k s) atTop (𝓝 0) := by
    have hv := (h i j s (hs s h')).norm.const_mul G
    rw [norm_zero,mul_zero] at hv
    apply squeeze_zero_norm' _ hv
    filter_upwards with k
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hg k s h') (norm_nonneg (u k s))
  have ht := tendsto_finset_sum S hu
  rw [sum_const_zero] at ht
  apply ht.congr
  intro k
  simp only [u,mainTerm,form,sum_singleton,one_mul,sum_div,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring


theorem assemble_limit {A B X Y : ℕ → ℝ} {c v : ℝ}
    (ha : Tendsto (fun k => A k - X k) atTop (𝓝 0))
    (hb : Tendsto (fun k => B k - Y k) atTop (𝓝 0))
    (hc : Tendsto (fun k => X k - c * Y k) atTop (𝓝 0))
    (hv : Tendsto B atTop (𝓝 v)) : Tendsto A atTop (𝓝 (c*v)) := by
  have ht := (ha.add hc).add ((hv.sub hb).const_mul c)
  rw [zero_add,zero_add,sub_zero] at ht
  exact ht.congr fun k => by ring

theorem square_zero (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hsig : ∀ k, sign (J k).F (J k).D = 1) (hd : ∀ k, (J k).D = (J 0).D)
    (r : ℕ) (hr : LocalIndex P r) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t r *
      (box (J k) P a).value t ^ 2)) atTop (𝓝 (if r = 1 then 1+1/a else 0)) := by
  have hq := fixed_subpower J hw hd
  obtain ⟨δ,hδ,hb,hc⟩ := subpower_range J ha' hq
  have h2 := local_second J P E H F hp hδ zero_lt_one ha hb hw (Eventually.of_forall hsig) hc r hr
  obtain ⟨hsize,hlog⟩ := normalizers J P E hp hδ zero_lt_one ha hw hc
  have hmain : Tendsto (fun k => expectationTwo (box (J k) P a)) atTop (𝓝 (1+1/a)) := by
    have ht := (hsize.mul (hq.const_add 1)).add hlog
    rw [add_zero,mul_one,add_comm] at ht
    apply ht.congr
    intro k
    have hk := zero_lt_one.trans (weight_gt (J k))
    have hq' := zero_lt_one.trans_le (conductor_ge (J k).D)
    simp only [expectationTwo,Sieve.Box.C,box,Real.log_mul hk.ne' hq'.ne',add_div,
      div_self (Real.log_pos (weight_gt _)).ne']
  by_cases he : r = 1
  · simp only [if_pos he] at h2 ⊢
    simpa only [expectationTwo,box,sub_add_cancel,zero_add] using h2.add hmain
  · simpa only [if_neg he,sub_zero] using h2

/-- Sufficient scalar comparison for the square premise in SignedWindow. -/
theorem square_tests (R : Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hsig : ∀ k, sign (J k).F (J k).D = 1) (hd : ∀ k, (J k).D = (J 0).D)
    (hc : Stable J J P a R.D₁ R.D₂ (fun k => squareMain (J k))) :
    LinearGaussian.SquareTests J P R a := by
  intro i j r hr
  obtain ⟨S,γ,G,hG,hs,hg,he,_⟩ := local_expansion P hp hr H.hecke
  let u := fun k => γ (J k)
  have hg' : ∃ G : ℝ, 0 < G ∧ ∀ k, ∀ s ∈ S, |u k s| ≤ G :=
    ⟨G,hG,fun k s _ => hg (J k) s⟩
  have ht (l m : ℕ) := square_remainder J P R.D₁ R.D₂ l m S u ha ha' H F hw hsig hd
    r hs hg' (fun k => he (J k))
  have hzero := ht 0 0
  simp only [monI,pow_zero,mul_one] at hzero
  have hz := square_zero J P E H F hp ha ha' hw hsig hd r hr
  have hmain := stable_sum J J P R.D₁ R.D₂ i j S u hc hs hg'
  have hv := assemble_limit (ht i j) hzero hmain hz
  rw [mul_ite,mul_zero,mul_comm (wick i * wick j)] at hv
  exact hv

theorem mixed_tests (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)
    (hc : Stable (Joint.left U) (Joint.right U) P a D₁ D₂ (fun k => mixedMain (U k)))
    (r : ℕ) (hr : LocalIndex P r) :
    Tendsto (fun k => let A := box (first (U k)) P a
      let B := box (second (U k)) P a
      mean (U k).F (fun t => eigen (U k).F t r *
        (A.value t * B.value t * monI (first (U k)) P D₁ D₂ i j t))) atTop
        (𝓝 (if r = 1 then wick i * wick j else 0)) := by
  obtain ⟨S,γ,hs,he,_⟩ := mixed_local_expansion (U 0).D₁ (U 0).D₂ P hp hr H.hecke
  have hg' : ∃ G : ℝ, 0 < G ∧ ∀ _k : ℕ, ∀ s ∈ S, |γ s| ≤ G := by
    refine ⟨1+∑ s ∈ S, |γ s|,by positivity,fun _ s h => ?_⟩
    exact (single_le_sum (f := fun n => |γ n|) (fun _ _ => abs_nonneg _) h).trans
      (le_add_of_nonneg_left zero_le_one)
  have ht (l m : ℕ) := mixed_remainder P D₁ D₂ l m S (fun _ => γ) U ha ha' H F hw h₁ h₂
    r hs hg' (fun k => he (U k) (h₁ k) (h₂ k))
  have hzero := ht 0 0
  simp only [monI,pow_zero,mul_one] at hzero
  have hz := mixed_means U E H F d hw h₁ h₂ P hp hf hg ha ha' r hr
  have hmain := stable_sum (Joint.left U) (Joint.right U) P D₁ D₂ i j S (fun _ => γ) hc hs hg'
  have hv := assemble_limit (ht i j) hzero hmain hz
  rw [mul_ite,mul_zero,mul_one] at hv
  exact hv

end QuadraticTwists.Arithmetic.Joint.WalkTrace

