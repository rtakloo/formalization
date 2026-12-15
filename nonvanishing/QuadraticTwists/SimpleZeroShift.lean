import QuadraticTwists.SimpleZeroFirst
import QuadraticTwists.DiffTraceFirst

/-! §21.1, (21.4). A fixed local index acts by a translation of the
moment tests by log(s)/T. The translated tests have the same limits. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox DiffTrace

def transMoment (z : ℝ) (w : JetSeq) (n : ℕ) :=
  ∑ i ∈ range (n+1), w i * z^(n-i) * n.choose i

theorem trans_zero (w : JetSeq) (n : ℕ) : transMoment 0 w n = w n := by
  unfold transMoment
  rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self n))]
  · simp
  intro i hi hn
  have hh := mem_range.mp hi
  simp [zero_pow (show n-i ≠ 0 by omega)]

theorem trans_limit {z : ℕ → ℝ} {W : ℕ → JetSeq} {w : JetSeq}
    (hz : Tendsto z atTop (𝓝 0)) (hw : converges W w) :
    converges (fun k => transMoment (z k) (W k)) w := by
  intro n
  rw [← trans_zero w n]
  exact tendsto_finset_sum _ fun i _ => ((hw i).mul (hz.pow (n-i))).mul_const _

def coordLog (I : Instance) (r : ℕ) := log r / T I

theorem coordLog_limit (J : ℕ → Instance) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (s : ℕ) : Tendsto (fun k => coordLog (J k) s) atTop (𝓝 0) := by
  have hT : Tendsto (fun k => T (J k)) atTop atTop := by
    apply tendsto_log_atTop.comp
    exact tendsto_atTop_mono (fun k => le_mul_of_one_le_right
      (zero_lt_one.trans (weight_gt (J k))).le (conductor_ge (J k).D)) hw
  exact tendsto_const_nhds.div_atTop hT

def firstWeight (B : Box) (w : ℝ → ℝ) (m : Divisor B.Place) :=
  Squarefree.coeff B.p (profileOf B w) m * (alpha B.J.D (ix B m))^2 /
    (factor B.J B.P * T B.J)

def singleMoment (B : Box) (w : ℝ → ℝ) (n : ℕ) :=
  ∑ m, firstWeight B w m * coordLog B.J (ix B m)^n

theorem single_translate (B : Box) (w : ℝ → ℝ) {s : ℕ} (hs : 0 < s) (n : ℕ) :
    transMoment (coordLog B.J s) (singleMoment B w) n =
      ∑ m, firstWeight B w m * coordLog B.J (s*ix B m)^n := by
  simp only [transMoment,singleMoment,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have h : coordLog B.J (s*ix B m) = coordLog B.J (ix B m) + coordLog B.J s := by
    rw [coordLog,coordLog,coordLog,Nat.cast_mul,
      log_mul (by exact_mod_cast hs.ne') (by exact_mod_cast (ix_pos B m).ne'),add_div,add_comm]
  rw [h,add_pow,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def firstDiagonal (I : Instance) (j r : ℕ) :=
  2*alpha I.D r * residue j (jet (arch (K I) I.D.q (T I))) (coordLog I r)

theorem diagonal_first (I : Instance) (P : Finset ℕ) (a : ℝ) (w : ℝ → ℝ)
    {s : ℕ} (hs : 0 < s) (j : ℕ) :
    firstPiece I P a w s (firstDiagonal I j) =
      alpha I.D s * single j (jet (arch (K I) I.D.q (T I)))
        (transMoment (coordLog I s) (singleMoment (boxAt I P a) w)) := by
  let B := boxAt I P a
  have he (n : ℕ) := single_translate B w hs n
  change firstPiece I P a w s (firstDiagonal I j) =
    alpha I.D s * single j (jet (arch (K I) I.D.q (T I)))
        (transMoment (coordLog B.J s) (singleMoment B w))
  conv_rhs => simp only [single,he,mul_sum]
  conv_rhs => rw [sum_comm]
  simp only [firstPiece,oneTerm,firstDiagonal,sum_div,← single_eq,SecondStart.alpha_mul]
  refine sum_congr rfl fun m _ => ?_
  simp only [single,mul_sum,sum_mul,firstWeight,denom,mul_inv_rev,div_eq_mul_inv]
  exact sum_congr rfl fun _ _ => by ring!

def derivativeStat (J : ℕ → Instance) (j : ℕ) : Stat J :=
  fun k i => (Rank.Twists.normalized J k i j).re

theorem first_from_coefficients (J : ℕ → Instance) (P : Finset ℕ)
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ m a : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (ha : 0 < a) (ha' : a < Residue.length δ)
    (H : SecondStart.Hecke) (st : StirlingRatio)
    (j : ℕ) {g : ℝ → ℝ} (hg : Rank.Test a g)
    (hE : FirstBound J (fun k r => traceSingle (J k) (derivativeStat J j k) r -
      firstDiagonal (J k) j r))
    (hW : converges (fun k => singleMoment (boxAt (J k) P a) (extension a g)) (sourceTest a g)) :
    Modes J P (Y J P a j g) (∫ x in (0:ℝ)..a, g x + j * Rank.J a g x) := by
  let c := ∫ x in (0:ℝ)..a, g x + j * Rank.J a g x
  apply first_modes J P E hp hd hm hw hq ha ha' H (derivativeStat J j) (extension a g)
    (extension_test ha hg).1.continuous.continuousOn (fun k => firstDiagonal (J k) j)
    hE (tendsto_const_nhds (x := c))
  intro s hs
  have hlim := first_limit (T := fun k => T (J k)) (q := fun k => (J k).D.q) st hw
    (Eventually.of_forall fun k => ⟨(J k).D.positive,rfl⟩) j a hg.1
    (trans_limit (coordLog_limit J hw s) hW)
  have hx := hlim.sub_const c
  change Tendsto _ _ (𝓝 (c-c)) at hx
  rw [sub_self] at hx
  apply (bounded_mul_zero (Eventually.of_forall fun k => FirstMoment.character (J k).D s) hx).congr
  intro k
  rw [diagonal_first _ _ _ _ hs.1,mul_sub]

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
