import QuadraticTwists.SingleDensity
import QuadraticTwists.TestTangent
import QuadraticTwists.LocalNatural
import QuadraticTwists.TestApprox
import QuadraticTwists.AbsoluteLeakage

/-! # Local tests at the single-twist threshold

Uniform approximation of the test is valid because the absolute
centered moments are bounded independently of the approximation.
The chosen test need not have positive limiting mass. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Real Finset Filter Topology TraceError Instance

variable (J : ℕ → Instance) {δ M ε : ℝ}

theorem approx_centered (P : Finset ℕ) (hω : ∀ k i, 0 < weight (J k).F i)
    (f : ∀ F : Population, Fin F.d → ℝ) (hf : Transfer.Approximable P f)
    (Y : ∀ k, Fin (J k).F.d → ℝ)
    (hY : ∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i|) ≤ A)
    (hy : ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) →
      Tendsto (fun k => mean (J k).F (fun i => (∑ s ∈ S, c s * eigen (J k).F i s) * Y k i))
        atTop (𝓝 0)) :
    Tendsto (fun k => mean (J k).F (fun i => f (J k).F i * Y k i)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := hY
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2 / (|A|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδA : δ * A ≤ ε / 2 := by
    apply (mul_le_mul_of_nonneg_left
      ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)) hδ.le).trans_eq
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨S,c,hS,hc⟩ := hf δ hδ
  filter_upwards [hA,Metric.tendsto_nhds.mp (hy S c hS) (ε/2) (by positivity)] with k hk hp
  rw [Real.dist_eq] at hp ⊢
  refine lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add_of_le_of_lt ?_ hp).trans_eq
    (add_halves ε))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hk hδ.le).trans hδA)
  rw [mean,mean,mean,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos (hω k i)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hc _ i) (abs_nonneg _)) (hω k i).le).trans_eq (by ring)

/-- The lower bound relative to the full family for a bounded
nonnegative test approximable by fixed local Hecke polynomials. -/
theorem approximable_at (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F))
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (b : ℕ → ℝ)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hsm : ∀ a, 0 < a → a < (1-2*δ)/3 →
      Smoothing J (fun k => Transfer.tilted (J k).F 1 (T.pos k)) P a b)
    (f : ∀ F : Population, Fin F.d → ℝ) (hf : Transfer.Approximable P f)
    {C : ℝ} (hb : ∀ k i, 0 ≤ f (J k).F i ∧ f (J k).F i ≤ C) :
    Moments.Lower (fun k =>
      (∑ i ∈ Transfer.thresholdSet (J k) (b k),
        weight (J k).F i * f (J k).F i) - ((1-2*δ)/(4+δ)) * mean (J k).F (f (J k).F)) 0 := by
  refine test_tangent J P (fun k => f (J k).F) b
    E H.first.petersson hp T.pos hd hd' hm hw hq hb ?_ ?_ ?_
  · intro a ha ha'
    have h2 : LocalSquareMeans J P a := local_second J P E H F hp hd hm ha ha' hw hs hq
    refine missed_absolute J P _ T.pos H.first.petersson ha hm hw hq ?_
      (hsm a ha ha')
    refine assemble J _ P E hp hd hm ha hw hq
      ⟨linear J P H.first H.hecke hp T.pos hm ha (by linarith) hw hs hq,
       quadratic_limit J P ha hd hm H.first.petersson E hp hw hq T.pos ?_⟩
    simpa only [eigen_one,one_mul,if_pos rfl,expectationTwo] using
      h2 1 ⟨one_pos,fun p h h' => (h.not_dvd_one h').elim⟩
  · intro a ha ha'
    have h2 : LocalSquareMeans J P a := local_second J P E H F hp hd hm ha ha' hw hs hq
    exact approx_centered J P T.pos f hf _
      (center_bounds J P ha hd hm H.first.petersson E hp hw hq T.pos h2).1
      (center_linear J P H.first H.hecke hp hm ha (by linarith) hw hs hq)
  · intro a ha ha'
    have h2 : LocalSquareMeans J P a := local_second J P E H F hp hd hm ha ha' hw hs hq
    exact approx_centered J P T.pos f hf _
      (center_bounds J P ha hd hm H.first.petersson E hp hw hq T.pos h2).2
      (center_square J P ha hd hm H.first.petersson E hp hw hq h2)

theorem approximable_event (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (f : ∀ F : Population, Fin F.d → ℝ) (hf : Transfer.Approximable P f)
    {C : ℝ} (hb : ∀ k i, 0 ≤ f (J k).F i ∧ f (J k).F i ≤ C) :
    Moments.Lower (fun k =>
      (∑ i ∈ Transfer.thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε)),
        weight (J k).F i * f (J k).F i) - ((1-2*δ)/(4+δ)) * mean (J k).F (f (J k).F)) 0  :=
  approximable_at J P hp E H F T hd hd' hm (fun k => log (K (J k)) ^ (-(1/2:ℝ)-ε))
    hw hs hq (fun _ ha ha' => harmonic_smoothing J P E H F D hp T.pos hd hm ha ha' he hw hs hq)
    f hf hb

open Transfer

/-- Local lower bounds before identifying either limiting measure.
The second sum uses the same event with weight 1/d per form. -/
theorem surplus_at (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (b : ℕ → ℝ)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hsm : ∀ Q : Finset ℕ, (∀ p ∈ Q, Nat.Prime p) → ∀ a, 0 < a → a < (1-2*δ)/3 →
      Smoothing J (fun k => Transfer.tilted (J k).F 1 (T.pos k)) Q a b)
    (G : Cube P → ℝ) (hg : Continuous G) (hn : ∀ z, 0 ≤ G z) :
    let x := fun k => coords P hp D (J k).F
    let s := fun k => thresholdSet (J k) (b k)
    let ρ := (1-2*δ)/(4+δ)
    Moments.Lower (fun k => (∑ i ∈ s k, weight (J k).F i * G (x k i)) -
      ρ * (∑ i, weight (J k).F i * G (x k i))) 0 ∧
    Moments.Lower (fun k => (∑ i ∈ s k, (1 / ((J k).F.d:ℝ)) * G (x k i)) -
      ρ * (∑ i, (1 / ((J k).F.d:ℝ)) * G (x k i))) 0 := by
  intro x s ρ
  obtain ⟨C,hC⟩ := (isCompact_range hg).bddAbove
  have hb (z : Cube P) : G z ≤ |C| := (hC (Set.mem_range_self z)).trans (le_abs_self C)
  constructor
  · exact approximable_at J P hp E H F T hd hd' hm b hw hs hq (hsm P hp) _
      (approximate_cube P hp D H.hecke G hg) (C := |C|) (fun k i => ⟨hn _,hb _⟩)
  · suffices hh : Moments.Lower (fun k => (∑ i ∈ s k, G (x k i)) / (J k).F.d -
        ρ * ((∑ i, G (x k i)) / (J k).F.d)) 0 by
      simpa only [← mul_sum,mul_one,div_eq_inv_mul] using hh
    refine natural_test T s (fun k i => G (x k i)) (abs_nonneg C)
      (fun k i => by rw [abs_of_nonneg (hn _)]; exact hb _) ?_
    intro N
    obtain ⟨A,hA,ha⟩ := observable_bound H.hecke D N
    have hpr : ∀ p ∈ P ∪ places N, Nat.Prime p :=
      fun p h => (mem_union.mp h).elim (hp p) (places_prime N p)
    have ht := approximable_at J _ hpr E H F T hd hd' hm b hw hs hq (hsm _ hpr) _
      (approximate_clip P hp D H.hecke G hg N) (C := |C| * A)
      (fun k i => ⟨mul_nonneg (hn _) (le_max_right _ _),
        mul_le_mul (hb _) (max_le ((le_abs_self _).trans (ha _ _)) hA.le)
          (le_max_right _ _) (abs_nonneg _)⟩)
    have eq (w f g : ℝ) : w * (f * max g 0) = w * max g 0 * f := by ring
    simpa only [mean,eq,raw] using ht

theorem continuous_surplus (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (T : Transfer.Inputs (fun k => (J k).F)) (D : Transfer.Ramanujan)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M) (he : 0 < ε)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (G : Cube P → ℝ) (hg : Continuous G) (hn : ∀ z, 0 ≤ G z) :
    let x := fun k => coords P hp D (J k).F
    let s := fun k => thresholdSet (J k) (log (K (J k)) ^ (-(1/2:ℝ)-ε))
    let ρ := (1-2*δ)/(4+δ)
    Moments.Lower (fun k => (∑ i ∈ s k, weight (J k).F i * G (x k i)) -
      ρ * (∑ i, weight (J k).F i * G (x k i))) 0 ∧
    Moments.Lower (fun k => (∑ i ∈ s k, (1 / ((J k).F.d:ℝ)) * G (x k i)) -
      ρ * (∑ i, (1 / ((J k).F.d:ℝ)) * G (x k i))) 0  :=
  surplus_at J P hp E H F T D hd hd' hm (fun k => log (K (J k)) ^ (-(1/2:ℝ)-ε))
    hw hs hq (fun Q hQ _ ha ha' => harmonic_smoothing J Q E H F D hQ T.pos hd hm ha ha' he hw hs hq)
    G hg hn

end QuadraticTwists.Arithmetic.Sieve
