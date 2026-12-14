import QuadraticTwists.LocalMoments

/-! # Absolute harmonic bounds for the projected moment argument -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve TraceError Transfer Filter Topology Finset Real

variable (J : ℕ → Instance)

/-- The bound is eventually uniform in the weight. -/
def BoundedRow (Y : ∀ k, Fin (J k).F.d → ℝ) : Prop :=
  ∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i|) ≤ A

theorem square_bounded (Y : ∀ k, Fin (J k).F.d → ℝ) {c : ℝ}
    (hc : Tendsto (fun k => mean (J k).F fun i => Y k i ^ 2) atTop (𝓝 c)) :
    BoundedRow J (fun k i => (Y k i)^2) := by
  refine ⟨c+1,?_⟩
  simpa only [abs_pow,sq_abs] using hc.eventually (ge_mem_nhds (lt_add_one _))

theorem product_bounded (U V : ∀ k, Fin (J k).F.d → ℝ)
    (hω : ∀ k i, 0 < weight (J k).F i)
    (hU : BoundedRow J (fun k i => (U k i)^2))
    (hV : BoundedRow J (fun k i => (V k i)^2)) :
    BoundedRow J (fun k i => U k i * V k i) := by
  obtain ⟨A,hA⟩ := hU
  obtain ⟨B,hB⟩ := hV
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with k hu hv
  refine le_trans ?_ (add_le_add hu hv)
  unfold mean
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  dsimp only
  rw [← mul_add,abs_mul,abs_of_nonneg (sq_nonneg (U k i)),abs_of_nonneg (sq_nonneg (V k i))]
  apply mul_le_mul_of_nonneg_left _ (hω k i).le
  nlinarith [sq_nonneg (|U k i| - |V k i|),sq_abs (U k i),sq_abs (V k i)]

/-- Petersson at the two unit indices gives the bound for the constant row. -/
theorem first_bounded (U : ∀ k, Fin (J k).F.d → ℝ)
    (hω : ∀ k i, 0 < weight (J k).F i) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hU : BoundedRow J (fun k i => (U k i)^2)) :
    BoundedRow J U := by
  have h₁ : BoundedRow J (fun _ _ => (1:ℝ)^2) := by
    apply square_bounded J (fun _ _ => 1) (c := 1)
    simpa only [trace,eigen_one,one_mul,one_pow,if_pos rfl] using
      fixed_trace J H hw 1 1 one_pos one_pos
  simpa only [mul_one] using product_bounded J U (fun _ _ => 1) hω hU h₁

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- At the projection length, the constant test in the single-twist
second moment gives a uniform harmonic square bound. -/
theorem v_bounded (P : Finset ℕ) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (D : Ramanujan) (hω : ∀ k i, 0 < weight (J k).F i)
    (hp : ∀ p ∈ P, Nat.Prime p) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    BoundedRow J (fun k i => (V (J k) P i)^2) := by
  have ht := (continuous_moments J (a := dl.a) P hp D hω E H F
    (by linarith only [dl.pos,dl.lt]) (by norm_num; linarith only [dl.pos,dl.lt]) hw hs hq
    (fun _ => 1) continuous_const).2
  simp only [one_mul] at ht
  exact square_bounded J (fun k => V (J k) P) ht

end QuadraticTwists.Arithmetic.Joint
