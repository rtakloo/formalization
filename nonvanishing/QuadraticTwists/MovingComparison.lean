import QuadraticTwists.MovingLower
import QuadraticTwists.LocalNatural

/-! # Exceptional sets under both normalized measures for Theorem 18.1 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError Transfer Filter Topology Finset Gaussian
open scoped Classical

variable {n : ℕ → ℕ}

/-- The test may even vary with the population, subject to a common bound. -/
def TestRare (μ : Laws n) (A : Event n) : Prop :=
  ∀ (g : Vector n) (C : ℝ), (∀ k i, |g k i| ≤ C) →
    Tendsto (fun k => ∑ i ∈ A k, (μ k).w i * g k i) atTop (𝓝 0)

theorem test_rare {μ : Laws n} {A : Event n} (h : Rare μ A) : TestRare μ A := by
  intro g C hg
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht := Tendsto.mul_const C h
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ ht
  intro k
  simp only [Function.comp_apply,Law.mass,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg ((μ k).nonneg i)]
  exact mul_le_mul_of_nonneg_left (hg k i) ((μ k).nonneg i)

variable (J : ℕ → Instance) (T : Inputs (fun k => (J k).F))
    (hh : SecondStart.Hecke) (D : Ramanujan)

include T hh D in
theorem rare_both (A : Event (fun k => (J k).F.d))
    (h : Tendsto (fun k => ∑ i ∈ A k, weight (J k).F i) atTop (𝓝 0)) :
    Rare (law J T.pos) A ∧ Rare (fun k => uniform (J k).F) A := by
  constructor
  · have ht := h.div (harmonic_mass T) one_ne_zero
    rw [zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [(harmonic_mass T).eventually_const_lt zero_lt_one] with k hk
    exact (div_eq_iff (ne_of_gt hk)).mpr (by rw [mul_comm]; exact (harmonic_event T k (A k)).symm)
  · refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun k =>
      hx.trans_le (Law.mass_nonneg _ _),?_⟩
    intro ε he
    obtain ⟨N,hN⟩ := (error_limit.eventually_lt_const (half_pos he)).exists
    obtain ⟨C,hC,hb⟩ := observable_bound hh D N
    have ht := h.mul_const C
    rw [zero_mul] at ht
    filter_upwards [eventual_error T N,ht.eventually_lt_const (half_pos he)] with k hk hl
    let X := (J k).F
    have hu : ∑ i ∈ A k, raw X N i ≤ (∑ i ∈ A k, weight X i) * C := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (max_le ((le_abs_self _).trans (hb X i)) hC.le) (T.pos k i).le
    have hv := raw_test X N (T.pos k) (A k) (fun _ => 1) zero_le_one
      (fun _ => (abs_one : |(1:ℝ)| = 1).le)
    simp only [mul_one,sum_const,nsmul_eq_mul] at hv
    rw [uniform_mass]
    change 2*(delta X N + |Transfer.c X * X.d - 1|) ≤ error N at hk
    linarith only [hu,hl,(abs_le.mp hv).1,hk,hN,he]

variable (P : Finset ℕ) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (hp : ∀ p ∈ P, Nat.Prime p) {δ M a : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hn : CentralNonnegative J)

include E H F hp hd hm ha ha' hw hq hs hn T D in
theorem moving_comparison {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 < b) :
    let A := fun k => movingHigh J P a ξ k ∪ movingLow J P a ξ b k
    TestRare (law J T.pos) A ∧ TestRare (fun k => uniform (J k).F) A := by
  intro A
  have hu := moving_loghi J P E hp hd (by linarith : δ < 1/2) hm hw hq H.first H.hecke
    hs T.pos D hn ha (by linarith) hξ
  have hl := moving_loglo J P E hp hd hm hw hq ha ha' T.pos D H F hs hξ hb
  obtain ⟨u,v⟩ := rare_both J T H.hecke D _ hu
  obtain ⟨x,y⟩ := rare_both J T H.hecke D _ hl
  exact ⟨test_rare (u.union x),test_rare (v.union y)⟩

end QuadraticTwists.Arithmetic.Joint.LogTilt
