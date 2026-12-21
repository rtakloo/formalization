import QuadraticTwists.RankOffSeries
import QuadraticTwists.RankMixedAFE

/-!
# From the two differentiated functional equations to the window of §21.1

The §5 reduction of `SecondStart`, with the two differentiated weights in
place of the single smooth one.  The common rectangular truncation is
taken before the divisor substitution, so the cutoff is `u*m < N` and
`n < N` as in §5, and Hecke multiplication reduces the eigenvalue at the
trace index against the first weight's index.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankSecondStart
open Finset Filter Topology Real Sieve Functional TraceError
open SecondStart (Hecke alpha_mul multiples support)
open Arithmetic.Joint.LogTilt.RankProfile

variable (J : Instance) (j l : ℕ)

/-- The partial sums of the differentiated functional equation. -/
def partialValue (i : Fin J.F.d) (N : ℕ) :=
  ∑ m ∈ range N, coeffV J (fun n => RankKernel.V J j n) m * eigen J.F i m

/-- **Hecke insertion.**  The eigenvalue at the trace index against the
partial sums of the first weight. -/
theorem insert (H : Hecke) (i : Fin J.F.d) (N r : ℕ) (hr : 0 < r) :
    eigen J.F i r * partialValue J j i N =
      ∑ u ∈ r.divisors, 2*alpha J.D u *
        ∑ m ∈ support u N, RankOffSeries.piece J j u m * eigen J.F i (r/u*m) := by
  let v := coeffV J (fun n => RankKernel.V J j n)
  let Z := fun u t => v t * eigen J.F i (r/u*(t/u))
  have e (t : ℕ) :
      eigen J.F i r * (v t * eigen J.F i t) =
        ∑ u ∈ r.divisors, if u ∣ t then Z u t else 0 := by
    by_cases ht : t = 0
    · simp [ht,Z,v,coeffV,alpha]
    rw [mul_left_comm,H _ i r t hr (Nat.pos_of_ne_zero ht),mul_sum]
    exact sum_congr rfl fun u _ => by simp [Z,mul_ite]
  change eigen J.F i r * (∑ t ∈ range N, v t * eigen J.F i t) = _
  rw [mul_sum]
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  have hu' := Nat.pos_of_mem_divisors hu
  rw [multiples N u hu' (Z u),mul_sum]
  refine sum_congr rfl fun m _ => ?_
  dsimp [Z,v,coeffV,RankOffSeries.piece]
  rw [alpha_mul,Nat.mul_div_cancel_left _ hu']
  ring

/-- The window of the differentiated pair trace. -/
def block (r N : ℕ) :=
  4 * ∑ u ∈ r.divisors, alpha J.D u * ∑ m ∈ support u N, ∑ n ∈ range N,
      RankOffSeries.piece J j u m * (alpha J.D n * RankKernel.V J l n) *
        trace J (r/u*m) n

/-- **The finite window of the pair trace.** -/
theorem finite (H : Hecke) (r N : ℕ) (hr : 0 < r) :
    mean J.F (fun i => eigen J.F i r * (partialValue J j i N * partialValue J l i N))
      = block J j l r N := by
  unfold block trace mean
  have e (i : Fin J.F.d) :
      eigen J.F i r * (partialValue J j i N * partialValue J l i N) =
        (eigen J.F i r * partialValue J j i N) * partialValue J l i N := by ring
  simp_rw [e, insert J j H _ N r hr,partialValue]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  simp_rw [sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold coeffV; ring

open scoped Classical

/-- The diagonal of the window pairs the two weights at the same index. -/
theorem pairing (u v m : ℕ) :
    alpha J.D u * (RankOffSeries.piece J j u m *
        (alpha J.D (v*m) * RankKernel.V J l ((v*m : ℕ):ℝ)))
      = alpha J.D (u*v) * (if IsUnit (m : ZMod J.D.q)
        then RankKernel.V J j ((u*m : ℕ):ℝ) * RankKernel.V J l ((v*m : ℕ):ℝ) / m else 0) := by
  have e := SecondStart.square_character J.D m
  rw [RankOffSeries.piece,alpha_mul J.D v m,alpha_mul J.D u v]
  calc
    _ = alpha J.D u * alpha J.D v * RankKernel.V J j ((u*m : ℕ):ℝ) *
        RankKernel.V J l ((v*m : ℕ):ℝ) * alpha J.D m ^ 2 := by ring
    _ = _ := by rw [e]; split <;> ring

def diag (r N : ℕ) :=
  4 * alpha J.D r * ∑ u ∈ r.divisors, ∑ m ∈ support u N,
    if r/u*m < N ∧ IsUnit (m : ZMod J.D.q)
      then RankKernel.V J j ((u*m : ℕ):ℝ) * RankKernel.V J l ((r/u*m : ℕ):ℝ) / m else 0

def offSum (r N : ℕ) :=
  4 * ∑ u ∈ r.divisors, alpha J.D u * ∑ m ∈ support u N, ∑ n ∈ range N,
      RankOffSeries.piece J j u m * (alpha J.D n * RankKernel.V J l n) * off J (r/u*m) n

/-- **The window splits into its diagonal and its off-diagonal.** -/
theorem split_trace (r N : ℕ) : block J j l r N = diag J j l r N + offSum J j l r N := by
  unfold block diag offSum off
  rw [mul_assoc (4:ℝ) (alpha J.D r),← mul_add]
  conv_rhs => rhs; lhs; rw [mul_sum]
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  conv_rhs => lhs; rw [mul_sum]
  conv_rhs => rhs; rw [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]
  simp only [sum_ite_eq',mem_range,mul_sub]
  have hd := pairing J j l u (r/u) m
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1,mul_ite,mul_zero] at hd
  by_cases hh : r/u*m < N
  · simp only [hh,true_and,if_true]
    linarith only [hd]
  · simp [hh]

/-- **The window exhausts the pair trace.**  The two differentiated
functional equations converge, so the window of the pair trace tends to
the pair trace itself. -/
theorem window {η A M C : ℝ} {V W : ℕ → ℝ} (H : Hecke)
    (H₁ : RankFirst.Data J j V η A M C)
    (H₂ : RankFirst.Data J l W η A M C)
    (hV : ∀ n : ℕ, V n = RankKernel.V J j n) (hW : ∀ n : ℕ, W n = RankKernel.V J l n)
    (r : ℕ) (hr : 0 < r) :
    Tendsto (block J j l r) atTop
      (𝓝 (tracePair J (RankFirst.value J j)
        (RankFirst.value J l) r)) := by
  have hp : ∀ (m : ℕ) (U : ℕ → ℝ), (∀ n : ℕ, U n = RankKernel.V J m n) →
      ∀ i : Fin J.F.d, HasSum (fun n => coeffV J U n * eigen J.F i n)
        (RankFirst.value J m i) →
      Tendsto (partialValue J m i) atTop (𝓝 (RankFirst.value J m i)) := by
    intro m U hU i h
    refine h.tendsto_sum_nat.congr fun N => Finset.sum_congr rfl fun n _ => ?_
    rw [coeffV,coeffV,hU]
  have h := tendsto_finset_sum (univ : Finset (Fin J.F.d)) (fun i _ =>
    (((hp j V hV i (H₁.afe i)).mul (hp l W hW i (H₂.afe i))).const_mul
      (eigen J.F i r)).const_mul (weight J.F i))
  exact h.congr fun N => finite J j l H r N hr

end QuadraticTwists.Arithmetic.RankSecondStart
